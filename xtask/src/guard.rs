//! Checks that the mutation gate is no looser than at the merge base.
//!
//! The gate gets looser when `mutants-baseline.txt` gains a line, when Rust
//! sources gain a `mutants::skip` or `mutants::exclude_re` attribute, or when
//! `.cargo/mutants.toml` changes. Each is allowed only when a commit since the
//! merge base carries a `Ratchet-Exemption: <reason>` trailer. Every exemption
//! attribute also needs a `// mutants: <reason>` comment on its line or the
//! line above.

use crate::ratchet::{difference, parse_baseline};

/// The files the guard reads at one revision.
pub struct Snapshot {
    /// `mutants-baseline.txt`, empty when absent.
    pub baseline: String,
    /// `.cargo/mutants.toml`, empty when absent.
    pub mutants_config: String,
    /// Every Rust source file, as path and contents.
    pub sources: Vec<(String, String)>,
}

/// The trailer that allows loosening the gate.
const TRAILER: &str = "Ratchet-Exemption:";

/// The comment that explains an exemption attribute.
const REASON: &str = "// mutants:";

/// Returns one message per problem; an empty list passes.
pub fn check(base: &Snapshot, head: &Snapshot, commit_messages: &[String]) -> Vec<String> {
    let mut loosened: Vec<String> = difference(
        &parse_baseline(&head.baseline),
        &parse_baseline(&base.baseline),
    )
    .into_iter()
    .map(|key| format!("mutants-baseline.txt gained `{key}`"))
    .collect();
    if head.mutants_config != base.mutants_config {
        loosened.push(".cargo/mutants.toml changed".to_owned());
    }
    let (before, after) = (exemptions(&base.sources), exemptions(&head.sources));
    if after > before {
        loosened.push(format!(
            "mutants::skip and mutants::exclude_re attributes rose from {before} to {after}"
        ));
    }

    let mut problems = unexplained(&head.sources);
    if !commit_messages.iter().any(|m| has_trailer(m)) {
        problems.extend(loosened.into_iter().map(|change| {
            format!(
                "{change}, and no commit since the merge base has a `{TRAILER} <reason>` trailer"
            )
        }));
    }
    problems
}

/// Whether a line is an attribute that exempts code from mutation.
fn is_exemption(line: &str) -> bool {
    let line = line.trim_start();
    line.starts_with('#')
        && (line.contains("mutants::skip") || line.contains("mutants::exclude_re"))
}

/// Counts exemption attributes across all sources.
fn exemptions(sources: &[(String, String)]) -> usize {
    sources
        .iter()
        .map(|(_, src)| src.lines().filter(|line| is_exemption(line)).count())
        .sum()
}

/// Exemption attributes with no reason comment on their line or the line above.
fn unexplained(sources: &[(String, String)]) -> Vec<String> {
    let mut problems = Vec::new();
    for (path, src) in sources {
        let mut previous = "";
        for (index, line) in src.lines().enumerate() {
            let explained = line.contains(REASON) || previous.trim_start().starts_with(REASON);
            if is_exemption(line) && !explained {
                problems.push(format!(
                    "{path}:{}: exemption has no `{REASON} <reason>` comment",
                    index + 1
                ));
            }
            previous = line;
        }
    }
    problems
}

/// Whether a commit message has a `Ratchet-Exemption:` line with a reason.
fn has_trailer(message: &str) -> bool {
    message.lines().any(|line| {
        line.trim()
            .strip_prefix(TRAILER)
            .is_some_and(|reason| !reason.trim().is_empty())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A snapshot with one source file.
    fn snapshot(baseline: &str, config: &str, src: &str) -> Snapshot {
        Snapshot {
            baseline: baseline.to_owned(),
            mutants_config: config.to_owned(),
            sources: vec![("src/lib.rs".to_owned(), src.to_owned())],
        }
    }

    /// Commit messages, one with the trailer.
    fn exempted() -> Vec<String> {
        vec![
            "Fix parser\n".to_owned(),
            "Upgrade cargo-mutants\n\nRatchet-Exemption: 27.2 adds new operators\n".to_owned(),
        ]
    }

    const SKIP: &str = "// mutants: equivalent, both arms return 0\n#[mutants::skip]\nfn f() {}\n";

    #[test]
    fn unchanged_tree_passes() {
        let s = snapshot("a.rs: x\n", "timeout_multiplier = 3\n", SKIP);
        assert!(
            check(
                &s,
                &snapshot("a.rs: x\n", "timeout_multiplier = 3\n", SKIP),
                &[]
            )
            .is_empty()
        );
    }

    #[test]
    fn shrinking_the_baseline_needs_no_trailer() {
        let base = snapshot("a.rs: x\nb.rs: y\n", "", "");
        assert!(check(&base, &snapshot("b.rs: y\n", "", ""), &[]).is_empty());
    }

    #[test]
    fn growing_the_baseline_needs_a_trailer() {
        let base = snapshot("a.rs: x\n", "", "");
        // A repeat of an existing key is growth too.
        let head = snapshot("a.rs: x\na.rs: x\n# comment\n", "", "");
        let problems = check(&base, &head, &["Add feature\n".to_owned()]);
        assert_eq!(problems.len(), 1);
        assert!(problems[0].contains("gained `a.rs: x`"), "{problems:?}");
        assert!(check(&base, &head, &exempted()).is_empty());
    }

    #[test]
    fn a_trailer_without_a_reason_does_not_count() {
        let base = snapshot("", "", "");
        let head = snapshot("a.rs: x\n", "", "");
        let messages = ["Add\n\nRatchet-Exemption:   \n".to_owned()];
        assert_eq!(check(&base, &head, &messages).len(), 1);
    }

    #[test]
    fn adding_an_exemption_needs_a_trailer() {
        let base = snapshot("", "", "fn f() {}\n");
        let head = snapshot("", "", SKIP);
        let problems = check(&base, &head, &[]);
        assert_eq!(problems.len(), 1);
        assert!(problems[0].contains("rose from 0 to 1"), "{problems:?}");
        assert!(check(&base, &head, &exempted()).is_empty());
    }

    #[test]
    fn moving_an_exemption_between_files_needs_no_trailer() {
        let base = snapshot("", "", SKIP);
        let head = Snapshot {
            sources: vec![
                ("src/lib.rs".to_owned(), "fn g() {}\n".to_owned()),
                ("src/other.rs".to_owned(), SKIP.to_owned()),
            ],
            ..snapshot("", "", "")
        };
        assert!(check(&base, &head, &[]).is_empty());
    }

    #[test]
    fn an_exemption_needs_a_reason_even_with_a_trailer() {
        let base = snapshot("", "", "");
        let src = "fn a() {}\n    #[cfg_attr(test, mutants::exclude_re(\"with 0\"))]\nfn f() {}\n";
        let problems = check(&base, &snapshot("", "", src), &exempted());
        assert_eq!(
            problems,
            ["src/lib.rs:2: exemption has no `// mutants: <reason>` comment"]
        );
        // A reason on the same line also counts.
        let same_line = "#[mutants::skip] // mutants: only logs\nfn f() {}\n";
        assert!(check(&base, &snapshot("", "", same_line), &exempted()).is_empty());
    }

    #[test]
    fn mentions_outside_attributes_are_not_exemptions() {
        let src = "/// Unlike mutants::skip, this keeps mutants.\nlet s = \"#[mutants::skip]\";\n";
        assert!(check(&snapshot("", "", ""), &snapshot("", "", src), &[]).is_empty());
    }

    #[test]
    fn changing_the_mutants_config_needs_a_trailer() {
        let base = snapshot("", "", "");
        let head = snapshot("", "exclude_re = [\"fmt\"]\n", "");
        let problems = check(&base, &head, &[]);
        assert_eq!(problems.len(), 1);
        assert!(
            problems[0].starts_with(".cargo/mutants.toml changed"),
            "{problems:?}"
        );
        assert!(check(&base, &head, &exempted()).is_empty());
    }
}
