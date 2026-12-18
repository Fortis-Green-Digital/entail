//! Fuzzes `entail check` on one spec file's text.

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // cargo-mutants does not mutate macro bodies, so the checks live in the
    // library, where its tests kill their mutants.
    let checked = entail_fuzz::check_file(data, entail_dsl::parse, entail_check::check_source);
    if let Err(problem) = checked {
        panic!("{problem}");
    }
});
