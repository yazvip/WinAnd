#pragma once

// Prepared-plan site consumption rules (portable, no Windows headers).
//
// Every prepared-plan site table -- TLS GS/FS, standalone syscall, fused
// syscall, and control-flow -- is only safe when the site lies inside a
// registered guest code range, because static execution reaches guest code
// exclusively through the shadow translation of a registered range. A site
// outside every registered range would execute its original bytes: GS/FS
// would read the host TEB and a syscall instruction would issue a Linux
// syscall number to the Windows kernel. Admission therefore fails closed
// for any uncovered site, in every table.
//
// Control-flow sites carrying an FS/GS override (for example libart.so
// `call gs:[0x1d8]`) additionally require their owning range's shadow --
// with its UD2 gate routed to DispatchGuestControlFlow -- to be published
// before the image becomes usable, so dispatch registration is proven at
// load time instead of assumed from the plan's coverage attestation. The
// trap lives in the shadow, where the translator already installs UD2
// gates; the mapped guest image stays byte-identical to the admitted
// executable because it is the translator's authoritative source.

#include <algorithm>
#include <array>
#include <cstdint>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace winand::elf {

// One WATLS007 control-flow record, as validated against the source ELF by
// the ART bridge. `address` is a guest virtual-address offset within the
// image; `kind` matches PreparedControlFlowKind in prepared_tls_plan.h.
struct PreparedControlFlowSite final {
    static constexpr std::uint8_t kFsOverrideFlag = 0x01;
    static constexpr std::uint8_t kGsOverrideFlag = 0x02;
    static constexpr std::uint8_t kAllowedFlagsMask =
        kFsOverrideFlag | kGsOverrideFlag;

    std::uint64_t address = 0;
    std::uint8_t kind = 0;
    std::uint8_t instruction_size = 0;
    std::uint8_t flags = 0;
    std::array<std::uint8_t, 15> original{};

    [[nodiscard]] constexpr bool has_segment_override() const noexcept {
        return (flags & kAllowedFlagsMask) != 0;
    }
};

// A registered guest code range (exported function or local .eh_frame/PLT
// range), as guest virtual-address offsets within the image.
struct PreparedCodeRange final {
    std::uint64_t begin = 0;
    std::uint64_t size = 0;

    [[nodiscard]] constexpr bool Contains(std::uint64_t address,
                                          std::uint64_t length) const noexcept {
        return size != 0 && address >= begin && address - begin <= size &&
               length <= size - (address - begin);
    }
};

// One prepared-plan site reduced to the span the coverage fence checks.
struct PreparedSiteSpan final {
    std::uint64_t address = 0;
    std::uint64_t size = 0;
};

// Fail-closed coverage fence shared by every prepared-plan site table.
// Returns false with a diagnostic naming the table and the exact uncovered
// site address when any site is not fully inside a registered range.
[[nodiscard]] inline bool ValidatePreparedSiteCoverage(
    const char* table, std::span<const PreparedSiteSpan> sites,
    std::span<const PreparedCodeRange> ranges, std::string& error) {
    for (const auto& site : sites) {
        if (!site.size) {
            error = std::format(
                "prepared {} site at guest address {:#x} has zero size; "
                "refusing admission", table, site.address);
            return false;
        }
        const bool covered = std::ranges::any_of(
            ranges, [&](const PreparedCodeRange& range) {
                return range.Contains(site.address, site.size);
            });
        if (!covered) {
            error = std::format(
                "prepared {} site at guest address {:#x} is outside every "
                "registered guest code range; its original bytes would "
                "execute without WUGE dispatch, refusing admission",
                table, site.address);
            return false;
        }
    }
    return true;
}

// A registered range whose shadow must be published at load time because it
// owns at least one FS/GS-override control-flow site.
struct PreparedDispatchRange final {
    std::uint64_t range_begin = 0;
    std::uint64_t range_size = 0;
    std::size_t segment_site_count = 0;
};

// Validate the control-flow table and plan eager dispatch publication.
// Non-segment sites need no eager dispatch (they are correct as native
// shadow instructions once their range is translated); segment sites must
// be covered by a registered range, and each such range appears once in
// the returned plan. Malformed tables (unknown kind, bad size, both
// segment overrides, overlap, out of order) are rejected.
[[nodiscard]] inline std::optional<std::vector<PreparedDispatchRange>>
PlanPreparedControlFlowDispatch(
    std::span<const PreparedControlFlowSite> sites,
    std::span<const PreparedCodeRange> ranges, std::string& error) {
    std::vector<PreparedDispatchRange> plan;
    std::uint64_t previous_end = 0;
    bool first = true;
    for (const auto& site : sites) {
        if (site.kind < 1 || site.kind > 6 ||
            !site.instruction_size || site.instruction_size > 15 ||
            (site.flags & ~PreparedControlFlowSite::kAllowedFlagsMask) != 0 ||
            site.flags == PreparedControlFlowSite::kAllowedFlagsMask) {
            error = std::format(
                "prepared control-flow site at guest address {:#x} is "
                "malformed (kind {}, size {}, flags {:#x}); refusing "
                "admission", site.address, site.kind, site.instruction_size,
                site.flags);
            return std::nullopt;
        }
        if (!first && site.address < previous_end) {
            error = std::format(
                "prepared control-flow sites overlap or are out of order at "
                "guest address {:#x}; refusing admission", site.address);
            return std::nullopt;
        }
        first = false;
        previous_end = site.address + site.instruction_size;
        if (!site.has_segment_override()) continue;
        const auto owner = std::ranges::find_if(
            ranges, [&](const PreparedCodeRange& range) {
                return range.Contains(site.address, site.instruction_size);
            });
        if (owner == ranges.end()) {
            error = std::format(
                "prepared control-flow site at guest address {:#x} is "
                "outside every registered guest code range; its original "
                "bytes would execute against the host segment base, "
                "refusing admission", site.address);
            return std::nullopt;
        }
        const auto planned = std::ranges::find_if(
            plan, [&](const PreparedDispatchRange& entry) {
                return entry.range_begin == owner->begin &&
                       entry.range_size == owner->size;
            });
        if (planned == plan.end()) {
            plan.push_back({owner->begin, owner->size, 1});
        } else {
            ++planned->segment_site_count;
        }
    }
    return plan;
}

// Subtract exported-function ranges from a local (.eh_frame/PLT) range.
// A local range that partially overlaps an export used to be dropped
// whole, leaving its tail unregistered; the uncovered head/tail pieces
// must stay registered so sites there remain dispatchable and the
// coverage fence can see them.
[[nodiscard]] inline std::vector<PreparedCodeRange> TrimRangeOutsideExports(
    PreparedCodeRange range, std::span<const PreparedCodeRange> exports) {
    std::vector<PreparedCodeRange> pieces;
    if (!range.size) return pieces;
    pieces.push_back(range);
    for (const auto& exported : exports) {
        if (!exported.size) continue;
        const std::uint64_t export_end = exported.begin + exported.size;
        std::vector<PreparedCodeRange> next;
        for (const auto& piece : pieces) {
            const std::uint64_t piece_end = piece.begin + piece.size;
            if (export_end <= piece.begin || exported.begin >= piece_end) {
                next.push_back(piece);
                continue;
            }
            if (exported.begin > piece.begin)
                next.push_back({piece.begin, exported.begin - piece.begin});
            if (export_end < piece_end)
                next.push_back({export_end, piece_end - export_end});
        }
        pieces = std::move(next);
        if (pieces.empty()) break;
    }
    return pieces;
}

// Merge/dedup overlapping local ranges before batch registration. Trimming
// a local range against exports can produce a piece that overlaps another
// local range (FDE/symtab ranges overlap in real libraries), and batch
// registration rejects any overlapping batch, which would fail the whole
// image load. Merging preserves exactly the covered union, so the
// admission fence is neither weakened nor widened. Merely adjacent ranges
// stay separate: fusing distinct local functions into one translation
// range could exceed the translator's range limits. Zero-size ranges are
// dropped; a range whose end wraps is kept unmerged so downstream
// executable-segment validation still rejects it fail-closed.
[[nodiscard]] inline std::vector<PreparedCodeRange>
MergeOverlappingPreparedCodeRanges(
    std::span<const PreparedCodeRange> ranges) {
    std::vector<PreparedCodeRange> sorted;
    sorted.reserve(ranges.size());
    for (const auto& range : ranges)
        if (range.size) sorted.push_back(range);
    std::ranges::sort(sorted, [](const PreparedCodeRange& left,
                                 const PreparedCodeRange& right) {
        return left.begin != right.begin ? left.begin < right.begin
                                         : left.size > right.size;
    });
    std::vector<PreparedCodeRange> merged;
    merged.reserve(sorted.size());
    for (const auto& range : sorted) {
        if (!merged.empty()) {
            auto& last = merged.back();
            const bool last_wraps = last.size > UINT64_MAX - last.begin;
            const bool range_wraps = range.size > UINT64_MAX - range.begin;
            if (!last_wraps && !range_wraps) {
                const std::uint64_t last_end = last.begin + last.size;
                if (range.begin < last_end) {
                    const std::uint64_t range_end = range.begin + range.size;
                    if (range_end > last_end)
                        last.size = range_end - last.begin;
                    continue;
                }
            }
        }
        merged.push_back(range);
    }
    return merged;
}

} // namespace winand::elf
