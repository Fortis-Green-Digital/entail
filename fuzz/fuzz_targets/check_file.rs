//! Fuzzes `entail check` on one spec file's text.

#![no_main]

use entail_fuzz::memory::Counting;
use libfuzzer_sys::fuzz_target;

/// Counts allocations, so an input whose memory grows faster than its
/// length fails.
#[global_allocator]
static ALLOCATOR: Counting = Counting::zero();

fuzz_target!(|data: &[u8]| {
    // cargo-mutants does not mutate macro bodies, so the checks live in the
    // library, where its tests kill their mutants.
    let checked = ALLOCATOR.within_bound(data.len(), || {
        entail_fuzz::check_file(data, entail_dsl::parse, entail_check::check_source)
    });
    if let Err(problem) = checked {
        panic!("{problem}");
    }
});
