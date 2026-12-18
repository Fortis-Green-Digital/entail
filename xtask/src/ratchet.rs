//! Compares a cargo-mutants run with `mutants-baseline.txt`, the committed list
//! of mutants that no test catches yet.
//!
//! A survivor's key is its file and cargo-mutants' description, without line
//! and column, such as `apps/server/src/main.rs: replace * with +`. Keys are
//! counted, so two identical survivors in one file need two lines.

use std::collections::BTreeMap;

use serde::Deserialize;

/// Survivor keys and how many times each one occurs.
pub type Survivors = BTreeMap<String, usize>;

/// What one cargo-mutants run found.
pub struct Run {
    /// Mutants that compiled and passed every test.
    pub survivors: Survivors,
    /// Full names of mutants whose tests timed out. They do not count as survivors.
    pub timeouts: Vec<String>,
    /// How many mutants were tested.
    pub tested: usize,
}

/// The part of `mutants.out/outcomes.json` the ratchet reads.
#[derive(Deserialize)]
struct Outcomes {
    /// One entry per scenario: the unmutated baseline, then each mutant.
    outcomes: Vec<Outcome>,
}

/// One tested scenario and its result.
#[derive(Deserialize)]
struct Outcome {
    /// The unmutated baseline or a mutant.
    scenario: Scenario,
    /// Such as `CaughtMutant`, `MissedMutant`, `Unviable`, or `Timeout`.
    summary: String,
}

/// What a scenario tested.
#[derive(Deserialize)]
enum Scenario {
    /// The unmutated tree.
    Baseline,
    /// One mutation.
    Mutant(Mutant),
}

/// A mutant, as cargo-mutants describes it.
#[derive(Deserialize)]
struct Mutant {
    /// `<file>:<line>:<col>: <description>`.
    name: String,
    /// The mutated file, relative to the workspace root.
    file: String,
}

/// Reads the outcomes of a cargo-mutants run.
pub fn parse_outcomes(json: &str) -> Result<Run, String> {
    let outcomes: Outcomes =
        serde_json::from_str(json).map_err(|e| format!("cannot read outcomes.json: {e}"))?;
    let mut run = Run {
        survivors: Survivors::new(),
        timeouts: Vec::new(),
        tested: 0,
    };
    for outcome in outcomes.outcomes {
        let Scenario::Mutant(mutant) = outcome.scenario else {
            continue;
        };
        run.tested += 1;
        match outcome.summary.as_str() {
            "MissedMutant" => *run.survivors.entry(key(&mutant)?).or_default() += 1,
            "Timeout" => run.timeouts.push(mutant.name),
            _ => {}
        }
    }
    Ok(run)
}

/// The baseline key for a mutant: its name without line and column.
fn key(mutant: &Mutant) -> Result<String, String> {
    // The name is `<file>:<line>:<col>: <description>`, and the description
    // can itself contain colons, as in `Default::default()`.
    let description = mutant
        .name
        .strip_prefix(&mutant.file)
        .and_then(|rest| rest.splitn(4, ':').nth(3))
        .ok_or_else(|| format!("unexpected mutant name `{}`", mutant.name))?;
    Ok(format!("{}: {}", mutant.file, description.trim()))
}

/// Reads `mutants-baseline.txt`. Blank lines and `#` comments are ignored.
pub fn parse_baseline(text: &str) -> Survivors {
    let mut survivors = Survivors::new();
    for line in text.lines().map(str::trim) {
        if !line.is_empty() && !line.starts_with('#') {
            *survivors.entry(line.to_owned()).or_default() += 1;
        }
    }
    survivors
}

/// Keys that occur more often in `a` than in `b`, once per extra occurrence.
pub fn difference(a: &Survivors, b: &Survivors) -> Vec<String> {
    let mut extra = Vec::new();
    for (key, &count) in a {
        let missing = count.saturating_sub(b.get(key).copied().unwrap_or(0));
        extra.extend(std::iter::repeat_n(key.clone(), missing));
    }
    extra
}

/// How many mutants `cargo mutants --list` printed, one per line.
pub fn count_listed(list: &str) -> usize {
    list.lines().filter(|line| !line.trim().is_empty()).count()
}

/// Baseline lines that no longer survive, which must be deleted. A run of only
/// the mutants in a diff cannot tell, because it skips most listed mutants, so
/// it reports none; the full run, nightly and on request, does.
pub fn stale(baseline: &Survivors, survivors: &Survivors, whole_run: bool) -> Vec<String> {
    if whole_run {
        difference(baseline, survivors)
    } else {
        Vec::new()
    }
}

/// Fails unless `cargo mutants --version` printed the expected version, so a
/// different install on `PATH` cannot change which mutants exist.
pub fn check_version(output: &str, expected: &str) -> Result<(), String> {
    let wanted = format!("cargo-mutants {expected}");
    if output.trim() == wanted {
        Ok(())
    } else {
        Err(format!(
            "expected `{wanted}` but `cargo mutants --version` printed `{}`; run .agents/setup",
            output.trim()
        ))
    }
}

/// The part of `cargo metadata` output the membership check reads.
#[derive(Deserialize)]
struct Metadata {
    /// The workspace's own packages.
    packages: Vec<Package>,
}

/// One workspace package.
#[derive(Deserialize)]
struct Package {
    /// The absolute path of its `Cargo.toml`.
    manifest_path: String,
}

/// Tracked package manifests, relative to `root`, that are not workspace
/// members. cargo-mutants never mutates such packages. The root manifest is
/// left out: it is the workspace itself.
pub fn packages_outside_workspace(
    metadata: &str,
    root: &str,
    manifests: &[String],
) -> Result<Vec<String>, String> {
    let metadata: Metadata =
        serde_json::from_str(metadata).map_err(|e| format!("cannot read cargo metadata: {e}"))?;
    let prefix = format!("{}/", root.trim_end_matches('/'));
    let members: Vec<&str> = metadata
        .packages
        .iter()
        .filter_map(|p| p.manifest_path.strip_prefix(&prefix))
        .collect();
    Ok(manifests
        .iter()
        .filter(|m| m.as_str() != "Cargo.toml" && !members.contains(&m.as_str()))
        .cloned()
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_listed_mutants() {
        let list = "a.rs:1:5: replace f -> u8 with 0\n\na.rs:1:5: replace f -> u8 with 1\n";
        assert_eq!(count_listed(list), 2);
        assert_eq!(count_listed(" \n"), 0);
    }

    #[test]
    fn only_a_whole_run_finds_stale_baseline_lines() {
        let baseline = parse_baseline("a.rs: x\na.rs: x\nb.rs: y\n");
        let survivors = parse_baseline("a.rs: x\n");
        assert_eq!(stale(&baseline, &survivors, true), ["a.rs: x", "b.rs: y"]);
        assert_eq!(stale(&baseline, &survivors, false), Vec::<String>::new());
    }

    /// Outcomes recorded from cargo-mutants 27.1.0 on this workspace, with
    /// each outcome cut down to its scenario and summary.
    const RECORDED: &str = include_str!("testdata/outcomes.json");

    /// The three survivors in the recorded run.
    const RECORDED_SURVIVORS: &str = "\
apps/cli/src/main.rs: replace main -> ExitCode with Default::default()
apps/server/src/main.rs: replace * with +
apps/server/src/main.rs: replace main -> ExitCode with Default::default()
";

    #[test]
    fn recorded_run_yields_only_missed_mutants_as_keys() {
        let run = parse_outcomes(RECORDED).unwrap();
        // 20 mutants: 12 caught and 5 unviable, which must not count, and 3 missed.
        assert_eq!(run.tested, 20);
        assert_eq!(run.survivors, parse_baseline(RECORDED_SURVIVORS));
        assert!(run.timeouts.is_empty());
    }

    #[test]
    fn timeouts_are_reported_but_are_not_survivors() {
        let json = r#"{"outcomes": [
            {"scenario": "Baseline", "summary": "Success"},
            {"scenario": {"Mutant": {"name": "a.rs:3:9: replace f -> u8 with 1", "file": "a.rs"}},
             "summary": "Timeout"},
            {"scenario": {"Mutant": {"name": "a.rs:4:9: replace g -> u8 with 0", "file": "a.rs"}},
             "summary": "MissedMutant"}
        ]}"#;
        let run = parse_outcomes(json).unwrap();
        assert_eq!(run.tested, 2);
        assert_eq!(run.timeouts, ["a.rs:3:9: replace f -> u8 with 1"]);
        assert_eq!(
            run.survivors,
            parse_baseline("a.rs: replace g -> u8 with 0")
        );
    }

    #[test]
    fn baseline_ignores_comments_and_blank_lines_and_counts_repeats() {
        let baseline = parse_baseline("# note\n\n  a.rs: x  \na.rs: x\nb.rs: y\n");
        assert_eq!(baseline.get("a.rs: x"), Some(&2));
        assert_eq!(baseline.get("b.rs: y"), Some(&1));
        assert_eq!(baseline.len(), 2);
    }

    #[test]
    fn difference_reports_each_extra_occurrence_in_one_direction_only() {
        let run = parse_baseline("a.rs: x\na.rs: x\na.rs: x\nc.rs: z\n");
        let baseline = parse_baseline("a.rs: x\nb.rs: y\nc.rs: z\n");
        // New survivors: two more `x` than listed.
        assert_eq!(difference(&run, &baseline), ["a.rs: x", "a.rs: x"]);
        // Listed but gone: `y`.
        assert_eq!(difference(&baseline, &run), ["b.rs: y"]);
    }

    #[test]
    fn only_the_pinned_version_passes() {
        assert!(check_version("cargo-mutants 27.1.0\n", "27.1.0").is_ok());
        assert!(check_version("cargo-mutants 27.1.01\n", "27.1.0").is_err());
        assert!(check_version("cargo-mutants 27.2.0\n", "27.1.0").is_err());
        assert!(check_version("", "27.1.0").is_err());
    }

    #[test]
    fn packages_outside_the_workspace_are_reported() {
        let metadata = r#"{"packages": [
            {"manifest_path": "/w/libs/a/Cargo.toml"},
            {"manifest_path": "/w/apps/b/Cargo.toml"}
        ]}"#;
        let manifests = [
            "Cargo.toml",
            "libs/a/Cargo.toml",
            "apps/b/Cargo.toml",
            "libs/dsl/Cargo.toml",
        ]
        .map(String::from);
        assert_eq!(
            packages_outside_workspace(metadata, "/w/", &manifests).unwrap(),
            ["libs/dsl/Cargo.toml"]
        );
        assert!(
            packages_outside_workspace(metadata, "/w", &manifests[..3])
                .unwrap()
                .is_empty()
        );
        assert!(packages_outside_workspace("{}", "/w", &manifests).is_err());
    }

    #[test]
    fn unexpected_name_is_an_error_not_a_silent_key() {
        let json = r#"{"outcomes": [{"scenario": {"Mutant": {"name": "a.rs: no position", "file": "a.rs"}},
            "summary": "MissedMutant"}]}"#;
        assert!(parse_outcomes(json).is_err());
    }
}
