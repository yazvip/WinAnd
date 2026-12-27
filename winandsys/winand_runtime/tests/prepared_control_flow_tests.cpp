// Portable unit tests for prepared-plan control-flow dispatch planning.
//
// The WATLS007 control-flow table is only useful if the runtime consumes it:
// every FS/GS-override site (for example libart.so `call gs:[0x1d8]`) must be
// covered by a registered guest code range whose shadow translation installs
// the UD2 gate routed to DispatchGuestControlFlow. A segment site outside
// every registered range must fail admission explicitly instead of leaving
// the original bytes to execute against the host GS/FS base.
#include "prepared_control_flow_site.h"

#include <array>
#include <cstdio>
#include <cstdlib>
#include <source_location>
#include <string>
#include <vector>

namespace {

using winand::elf::MergeOverlappingPreparedCodeRanges;
using winand::elf::PlanPreparedControlFlowDispatch;
using winand::elf::PreparedCodeRange;
using winand::elf::PreparedControlFlowSite;
using winand::elf::PreparedSiteSpan;
using winand::elf::TrimRangeOutsideExports;
using winand::elf::ValidatePreparedSiteCoverage;

void require(bool condition,
             std::source_location location = std::source_location::current()) {
    if (!condition) {
        std::fprintf(stderr, "%s:%u: check failed\n", location.file_name(),
                     location.line());
        std::_Exit(1);
    }
}

PreparedControlFlowSite Site(std::uint64_t address, std::uint8_t kind,
                             std::uint8_t size, std::uint8_t flags) {
    PreparedControlFlowSite site{};
    site.address = address;
    site.kind = kind;
    site.instruction_size = size;
    site.flags = flags;
    // `call gs:[0x1d8]` bytes, as recorded by the WATLS planner.
    site.original = {0x65, 0xff, 0x14, 0x25, 0xd8, 0x01, 0x00, 0x00};
    return site;
}

constexpr std::uint8_t kCall = 1;
constexpr std::uint8_t kIndirectJump = 2;
constexpr std::uint8_t kReturn = 3;

void SegmentSiteInsideRangeIsPlannedForDispatch() {
    const std::vector<PreparedControlFlowSite> sites{
        Site(0x22c9e1, kCall, 8, PreparedControlFlowSite::kGsOverrideFlag)};
    const std::vector<PreparedCodeRange> ranges{{0x22c900, 0x200}};
    std::string error;
    const auto plan = PlanPreparedControlFlowDispatch(sites, ranges, error);
    require(plan.has_value());
    require(plan->size() == 1);
    require((*plan)[0].range_begin == 0x22c900);
    require((*plan)[0].range_size == 0x200);
    require((*plan)[0].segment_site_count == 1);
}

void SegmentSiteOutsideEveryRangeFailsClosed() {
    const std::vector<PreparedControlFlowSite> sites{
        Site(0x22c9e1, kCall, 8, PreparedControlFlowSite::kGsOverrideFlag)};
    const std::vector<PreparedCodeRange> ranges{{0x1000, 0x100}, {0x300000, 0x100}};
    std::string error;
    const auto plan = PlanPreparedControlFlowDispatch(sites, ranges, error);
    require(!plan.has_value());
    require(error.find("0x22c9e1") != std::string::npos);
}

void SegmentSiteStraddlingRangeEndFailsClosed() {
    const std::vector<PreparedControlFlowSite> sites{
        Site(0x10fc, kCall, 8, PreparedControlFlowSite::kFsOverrideFlag)};
    const std::vector<PreparedCodeRange> ranges{{0x1000, 0x100}};
    std::string error;
    require(!PlanPreparedControlFlowDispatch(sites, ranges, error).has_value());
}

void NonSegmentSitesNeedNoDispatch() {
    // Ordinary CALL/RET records carry no segment override; they are correct
    // as native shadow instructions and must not force eager translation.
    const std::vector<PreparedControlFlowSite> sites{
        Site(0x5000, kCall, 5, 0), Site(0x5010, kReturn, 1, 0)};
    const std::vector<PreparedCodeRange> ranges{};
    std::string error;
    const auto plan = PlanPreparedControlFlowDispatch(sites, ranges, error);
    require(plan.has_value());
    require(plan->empty());
}

void SitesInSameRangeShareOneDispatch() {
    const std::vector<PreparedControlFlowSite> sites{
        Site(0x1010, kCall, 8, PreparedControlFlowSite::kGsOverrideFlag),
        Site(0x1040, kIndirectJump, 8, PreparedControlFlowSite::kGsOverrideFlag),
        Site(0x2010, kCall, 8, PreparedControlFlowSite::kFsOverrideFlag)};
    const std::vector<PreparedCodeRange> ranges{{0x1000, 0x100}, {0x2000, 0x100}};
    std::string error;
    const auto plan = PlanPreparedControlFlowDispatch(sites, ranges, error);
    require(plan.has_value());
    require(plan->size() == 2);
    require((*plan)[0].segment_site_count == 2);
    require((*plan)[1].segment_site_count == 1);
}

void MalformedSitesAreRejected() {
    const std::vector<PreparedCodeRange> ranges{{0x1000, 0x1000}};
    std::string error;
    const auto rejected = [&](std::vector<PreparedControlFlowSite> sites) {
        return !PlanPreparedControlFlowDispatch(sites, ranges, error)
                    .has_value();
    };
    // Both segment overrides at once is not a decodable instruction.
    require(rejected({Site(0x1010, kCall, 8,
                       PreparedControlFlowSite::kFsOverrideFlag |
                           PreparedControlFlowSite::kGsOverrideFlag)}));
    // Unknown kind.
    require(rejected({Site(0x1010, 9, 8, PreparedControlFlowSite::kGsOverrideFlag)}));
    // Zero / oversized instruction.
    require(rejected({Site(0x1010, kCall, 0, PreparedControlFlowSite::kGsOverrideFlag)}));
    require(rejected({Site(0x1010, kCall, 16, PreparedControlFlowSite::kGsOverrideFlag)}));
    // Overlapping segment sites cannot both be instruction boundaries.
    require(rejected({Site(0x1010, kCall, 8, PreparedControlFlowSite::kGsOverrideFlag),
                  Site(0x1014, kCall, 8, PreparedControlFlowSite::kGsOverrideFlag)}));
    // Out-of-order sites are not a planner-produced table.
    require(rejected({Site(0x1040, kCall, 8, PreparedControlFlowSite::kGsOverrideFlag),
                  Site(0x1010, kCall, 8, PreparedControlFlowSite::kGsOverrideFlag)}));
}

void CoverageFenceRejectsUnregisteredSitesFromEveryTable() {
    // The same fence guards the TLS GS/FS, standalone syscall, fused
    // syscall, and control-flow tables: a site whose owning function is not
    // registered would execute its original bytes (host TEB for GS/FS, a
    // Linux syscall number against the Windows kernel for syscall sites).
    const std::vector<PreparedCodeRange> ranges{{0x1000, 0x100}};
    std::string error;
    const std::vector<PreparedSiteSpan> covered{{0x1010, 8}, {0x10f8, 2}};
    require(ValidatePreparedSiteCoverage("tls-gs", covered, ranges, error));
    const std::vector<PreparedSiteSpan> uncovered{{0x2010, 2}};
    require(!ValidatePreparedSiteCoverage("syscall", uncovered, ranges, error));
    require(error.find("syscall") != std::string::npos);
    require(error.find("0x2010") != std::string::npos);
    // A fused site straddling the range end is not covered.
    const std::vector<PreparedSiteSpan> straddling{{0x10fc, 7}};
    require(!ValidatePreparedSiteCoverage("fused-syscall", straddling, ranges,
                                          error));
    // Empty tables are admissible.
    require(ValidatePreparedSiteCoverage("control-flow", {}, ranges, error));
}

void OverlappingFdeRangeIsTrimmedNotDropped() {
    // An .eh_frame range larger than the exported symbol covering its head:
    // the tail must stay registered instead of being dropped whole.
    const std::vector<PreparedCodeRange> exports{{0x1000, 0x80}};
    const auto trimmed = TrimRangeOutsideExports({0x1000, 0x100}, exports);
    require(trimmed.size() == 1);
    require(trimmed[0].begin == 0x1080);
    require(trimmed[0].size == 0x80);
    // Export in the middle splits the range into head and tail.
    const std::vector<PreparedCodeRange> middle{{0x1040, 0x40}};
    const auto split = TrimRangeOutsideExports({0x1000, 0x100}, middle);
    require(split.size() == 2);
    require(split[0].begin == 0x1000 && split[0].size == 0x40);
    require(split[1].begin == 0x1080 && split[1].size == 0x80);
    // Fully covered range leaves nothing; disjoint range is untouched.
    require(TrimRangeOutsideExports({0x1010, 0x10}, exports).empty());
    const auto disjoint = TrimRangeOutsideExports({0x2000, 0x50}, exports);
    require(disjoint.size() == 1 && disjoint[0].begin == 0x2000 &&
            disjoint[0].size == 0x50);
}

void TrimmedPiecesOverlappingOtherLocalsAreMergedBeforeRegistration() {
    // Verifier probe: a local range [0x1000,0x300) overlapping the export
    // [0x1100,0x100) trims to pieces [0x1000,0x100) and [0x1200,0x100); the
    // tail piece overlaps the second local range [0x1200,0x200). Registering
    // the pieces as-is makes the batch registration reject the whole image,
    // so overlapping pieces must merge/dedup first without changing the
    // covered union the admission fence sees.
    const std::vector<PreparedCodeRange> exports{{0x1100, 0x100}};
    std::vector<PreparedCodeRange> pieces;
    for (const auto local :
         {PreparedCodeRange{0x1000, 0x300}, PreparedCodeRange{0x1200, 0x200}})
        for (const auto& piece : TrimRangeOutsideExports(local, exports))
            pieces.push_back(piece);
    require(pieces.size() == 3);
    const auto merged = MergeOverlappingPreparedCodeRanges(pieces);
    require(merged.size() == 2);
    require(merged[0].begin == 0x1000 && merged[0].size == 0x100);
    require(merged[1].begin == 0x1200 && merged[1].size == 0x200);
    // No overlap remains for batch registration to reject.
    require(merged[0].begin + merged[0].size <= merged[1].begin);
    // The fence sees exactly the same union: the trimmed tail is covered,
    // the export's span is not claimed by the local pieces.
    std::string error;
    const std::vector<PreparedSiteSpan> tail{{0x12f8, 8}};
    require(ValidatePreparedSiteCoverage("control-flow", tail, merged, error));
    const std::vector<PreparedSiteSpan> in_export{{0x1100, 8}};
    require(!ValidatePreparedSiteCoverage("control-flow", in_export, merged,
                                          error));
    // Exact duplicates dedup, contained ranges absorb, unsorted input is
    // ordered, and merely adjacent ranges stay separate so distinct local
    // functions are not fused into one translation range.
    const std::vector<PreparedCodeRange> messy{
        {0x2000, 0x100}, {0x2000, 0x100}, {0x2080, 0x40},
        {0x2100, 0x80},  {0x1000, 0x50},  {0x3000, 0}};
    const auto cleaned = MergeOverlappingPreparedCodeRanges(messy);
    require(cleaned.size() == 3);
    require(cleaned[0].begin == 0x1000 && cleaned[0].size == 0x50);
    require(cleaned[1].begin == 0x2000 && cleaned[1].size == 0x100);
    require(cleaned[2].begin == 0x2100 && cleaned[2].size == 0x80);
}

void EmptyPlanIsAdmissible() {
    std::string error;
    const auto plan = PlanPreparedControlFlowDispatch({}, {}, error);
    require(plan.has_value());
    require(plan->empty());
}

} // namespace

int main() {
    SegmentSiteInsideRangeIsPlannedForDispatch();
    SegmentSiteOutsideEveryRangeFailsClosed();
    SegmentSiteStraddlingRangeEndFailsClosed();
    NonSegmentSitesNeedNoDispatch();
    SitesInSameRangeShareOneDispatch();
    MalformedSitesAreRejected();
    CoverageFenceRejectsUnregisteredSitesFromEveryTable();
    OverlappingFdeRangeIsTrimmedNotDropped();
    TrimmedPiecesOverlappingOtherLocalsAreMergedBeforeRegistration();
    EmptyPlanIsAdmissible();
    std::printf("prepared_control_flow_tests: all checks passed\n");
    return 0;
}
