//! Checks that no commit loosens the mutation gate without saying why.
//!
//! Each commit is compared with its parent. It loosens the gate when
//! `mutants-baseline.txt` gains a line, when an exemption appears (see
//! `exemptions.rs`), or when a file that decides how mutants run changes:
//! anything under `xtask/`, `.githooks/`, or `.cargo/`. Such a commit needs its
//! own `Ratchet-Exemption: <reason>` trailer. A merge loosens the gate only
//! with changes that are looser than every parent. Gate files are compared by
//! blob ID and mode, and may not be symlinks, whose targets would go unseen.
//! Separately, every exemption in the tree needs a `// mutants: <reason>`
//! comment on its line or the line above.
//!
//! Exemption keys start with their package directory, so moving a skip within
//! a package is free but moving it to another package is not. Files under a
//! package's own `tests/`, `benches/`, or `examples/` are never mutated, so
//! they are not checked.

use std::collections::{BTreeMap, BTreeSet};

use crate::exemptions;
use crate::ratchet::{Survivors, difference, parse_baseline};

/// The files the guard reads at one revision.
#[derive(Default)]
pub struct Snapshot {
    /// `mutants-baseline.txt`, empty when absent.
    pub baseline: String,
    /// Files that decide how mutants run: path, then mode and blob ID.
    pub gate_files: BTreeMap<String, String>,
    /// Every Rust source file, as path and contents.
    pub sources: Vec<(String, String)>,
    /// Directories that hold a `Cargo.toml`, `""` for the root.
    pub packages: Vec<String>,
}

/// The git mode of a symlink.
const SYMLINK: &str = "120000";

/// The trailer that allows loosening the gate.
const TRAILER: &str = "Ratchet-Exemption:";

/// The comment that explains an exemption attribute.
const REASON: &str = "// mutants:";

/// Whether a file decides how mutants run, so changing it loosens the gate.
pub fn is_gate_file(path: &str) -> bool {
    ["xtask/", ".githooks/", ".cargo/"]
        .iter()
        .any(|dir| path.starts_with(dir))
}

/// The committed list of mutants that no test catches yet.
pub const BASELINE: &str = "mutants-baseline.txt";

/// Builds a snapshot from `git ls-tree -r -z` output, reading each blob it
/// needs by object ID with `read`, whose errors are passed up.
pub fn snapshot_from(
    ls_tree: &str,
    mut read: impl FnMut(&str) -> Result<String, String>,
) -> Result<Snapshot, String> {
    let mut snapshot = Snapshot::default();
    for entry in ls_tree.split('\0').filter(|e| !e.is_empty()) {
        let (meta, path) = entry
            .split_once('\t')
            .ok_or_else(|| format!("unexpected ls-tree entry `{entry}`"))?;
        let [mode, kind, id] = meta.split(' ').collect::<Vec<_>>()[..] else {
            return Err(format!("unexpected ls-tree entry `{entry}`"));
        };
        if kind != "blob" {
            continue;
        }
        if path == BASELINE {
            snapshot.baseline = read(id)?;
        }
        if is_gate_file(path) {
            snapshot
                .gate_files
                .insert(path.to_owned(), format!("{mode} {id}"));
        }
        if path == "Cargo.toml" || path.ends_with("/Cargo.toml") {
            let dir = path.strip_suffix("Cargo.toml").unwrap_or("");
            snapshot.packages.push(dir.trim_end_matches('/').to_owned());
        }
        if path.ends_with(".rs") {
            snapshot.sources.push((path.to_owned(), read(id)?));
        }
    }
    Ok(snapshot)
}

/// Problems with one commit, given its parents' snapshots; empty passes. A
/// commit with no parents is compared with an empty tree.
pub fn check_commit(parents: &[Snapshot], head: &Snapshot, message: &str) -> Vec<String> {
    let empty = [Snapshot::default()];
    let parents = if parents.is_empty() {
        &empty[..]
    } else {
        parents
    };
    let mut common: Option<Vec<String>> = None;
    for parent in parents {
        let loosened = match loosening(parent, head) {
            Ok(loosened) => loosened,
            Err(error) => return vec![error],
        };
        common = Some(match common {
            None => loosened,
            Some(earlier) => earlier
                .into_iter()
                .filter(|change| loosened.contains(change))
                .collect(),
        });
    }
    if has_trailer(message) {
        return Vec::new();
    }
    common
        .unwrap_or_default()
        .into_iter()
        .map(|change| format!("{change}, and the commit has no `{TRAILER} <reason>` trailer"))
        .collect()
}

/// How `head` is looser than `parent`.
fn loosening(parent: &Snapshot, head: &Snapshot) -> Result<Vec<String>, String> {
    let mut changes: Vec<String> = difference(
        &parse_baseline(&head.baseline),
        &parse_baseline(&parent.baseline),
    )
    .into_iter()
    .map(|key| format!("mutants-baseline.txt gained `{key}`"))
    .collect();
    let paths: BTreeSet<&String> = parent
        .gate_files
        .keys()
        .chain(head.gate_files.keys())
        .collect();
    changes.extend(
        paths
            .into_iter()
            .filter(|path| parent.gate_files.get(*path) != head.gate_files.get(*path))
            .map(|path| format!("{path} changed")),
    );
    changes.extend(
        difference(&exemption_keys(head)?, &exemption_keys(parent)?)
            .into_iter()
            .map(|key| format!("new exemption `{key}`")),
    );
    Ok(changes)
}

/// Every exemption key in a snapshot, counted.
fn exemption_keys(snapshot: &Snapshot) -> Result<Survivors, String> {
    let mut keys = Survivors::new();
    for (path, src) in &snapshot.sources {
        let Some(package) = mutated_package(path, &snapshot.packages) else {
            continue;
        };
        for exemption in exemptions::find(path, src)? {
            *keys
                .entry(format!("{package}: {}", exemption.key))
                .or_default() += 1;
        }
    }
    Ok(keys)
}

/// The package directory of a file cargo-mutants may mutate, or `None` for a
/// file in a package's own `tests/`, `benches/`, or `examples/`. Files outside
/// every package belong to `.`.
fn mutated_package<'a>(path: &str, packages: &'a [String]) -> Option<&'a str> {
    let package = packages
        .iter()
        .filter(|dir| dir.is_empty() || path.starts_with(&format!("{dir}/")))
        .max_by_key(|dir| dir.len())
        .map_or("", String::as_str);
    let relative = if package.is_empty() {
        path
    } else {
        &path[package.len() + 1..]
    };
    let top = relative.split('/').next().unwrap_or("");
    let unmutated = relative.contains('/') && ["tests", "benches", "examples"].contains(&top);
    match (unmutated, package) {
        (true, _) => None,
        (false, "") => Some("."),
        (false, dir) => Some(dir),
    }
}

/// Problems in the tree itself: symlinked gate files, and exemptions with no
/// reason comment on their line or the line above.
pub fn tree_problems(snapshot: &Snapshot) -> Vec<String> {
    let mut problems: Vec<String> = snapshot
        .gate_files
        .iter()
        .filter(|(_, mode_and_id)| mode_and_id.starts_with(SYMLINK))
        .map(|(path, _)| {
            format!("{path} is a symlink; files that decide how mutants run must be regular files")
        })
        .collect();
    for (path, src) in &snapshot.sources {
        if mutated_package(path, &snapshot.packages).is_none() {
            continue;
        }
        let found = match exemptions::find(path, src) {
            Ok(found) => found,
            Err(error) => {
                problems.push(error);
                continue;
            }
        };
        let lines: Vec<&str> = src.lines().collect();
        for exemption in found {
            let line = |n: usize| {
                n.checked_sub(1)
                    .and_then(|i| lines.get(i))
                    .copied()
                    .unwrap_or("")
            };
            let explained = line(exemption.line).contains(REASON)
                || line(exemption.line - 1).trim_start().starts_with(REASON);
            if !explained {
                problems.push(format!(
                    "{path}:{}: exemption has no `{REASON} <reason>` comment",
                    exemption.line
                ));
            }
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

    /// A snapshot with a baseline and Rust sources.
    fn snapshot(baseline: &str, sources: &[(&str, &str)]) -> Snapshot {
        Snapshot {
            baseline: baseline.to_owned(),
            sources: sources
                .iter()
                .map(|(p, s)| (p.to_string(), s.to_string()))
                .collect(),
            ..Snapshot::default()
        }
    }

    /// A snapshot with packages at `libs/a` and `libs/b` and the given sources.
    fn packaged(sources: &[(&str, &str)]) -> Snapshot {
        Snapshot {
            packages: vec![String::new(), "libs/a".into(), "libs/b".into()],
            ..snapshot("", sources)
        }
    }

    /// A snapshot with gate files only.
    fn gates(files: &[(&str, &str)]) -> Snapshot {
        Snapshot {
            gate_files: files
                .iter()
                .map(|(p, s)| (p.to_string(), s.to_string()))
                .collect(),
            ..Snapshot::default()
        }
    }

    const EXEMPT: &str = "Upgrade\n\nRatchet-Exemption: 27.2 adds new operators\n";
    const PLAIN: &str = "Fix parser\n";
    const SKIP_A: &str = "// mutants: only logs\n#[mutants::skip]\nfn a() {}\nfn b() {}\n";
    const SKIP_B: &str = "fn a() {}\n// mutants: only logs\n#[mutants::skip]\nfn b() {}\n";

    #[test]
    fn an_unchanged_commit_passes() {
        let s = || snapshot("a.rs: x\n", &[("src/lib.rs", SKIP_A)]);
        assert!(check_commit(&[s()], &s(), PLAIN).is_empty());
    }

    #[test]
    fn shrinking_the_baseline_needs_no_trailer() {
        let parent = snapshot("a.rs: x\nb.rs: y\n", &[]);
        assert!(check_commit(&[parent], &snapshot("b.rs: y\n", &[]), PLAIN).is_empty());
    }

    #[test]
    fn growing_the_baseline_needs_a_trailer_in_that_commit() {
        let parent = || snapshot("a.rs: x\n", &[]);
        // A repeat of an existing key is growth too.
        let head = || snapshot("a.rs: x\na.rs: x\n# comment\n", &[]);
        let problems = check_commit(&[parent()], &head(), PLAIN);
        assert_eq!(problems.len(), 1);
        assert!(problems[0].contains("gained `a.rs: x`"), "{problems:?}");
        assert!(check_commit(&[parent()], &head(), EXEMPT).is_empty());
    }

    #[test]
    fn a_trailer_without_a_reason_does_not_count() {
        let head = snapshot("a.rs: x\n", &[]);
        assert_eq!(
            check_commit(&[], &head, "Add\n\nRatchet-Exemption:   \n").len(),
            1
        );
    }

    #[test]
    fn a_root_commit_is_compared_with_an_empty_tree() {
        assert_eq!(
            check_commit(&[], &snapshot("a.rs: x\n", &[]), PLAIN).len(),
            1
        );
        assert!(check_commit(&[], &snapshot("", &[("src/lib.rs", "fn a() {}")]), PLAIN).is_empty());
    }

    #[test]
    fn swapping_which_function_is_skipped_needs_a_trailer() {
        let parent = || snapshot("", &[("src/lib.rs", SKIP_A)]);
        let head = || snapshot("", &[("src/lib.rs", SKIP_B)]);
        let problems = check_commit(&[parent()], &head(), PLAIN);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("new exemption `.: fn b: #[mutants::skip]`"),
            "{problems:?}"
        );
        assert!(check_commit(&[parent()], &head(), EXEMPT).is_empty());
    }

    #[test]
    fn moving_a_skipped_function_to_another_file_needs_no_trailer() {
        let parent = snapshot("", &[("src/lib.rs", SKIP_A)]);
        let head = snapshot(
            "",
            &[("src/lib.rs", "fn b() {}\n"), ("src/other.rs", SKIP_A)],
        );
        assert!(check_commit(&[parent], &head, PLAIN).is_empty());
    }

    #[test]
    fn moving_a_skip_to_another_package_needs_a_trailer() {
        let parent = || {
            packaged(&[
                ("libs/a/src/lib.rs", SKIP_A),
                ("libs/b/src/lib.rs", "fn a() {}\n"),
            ])
        };
        let within = packaged(&[
            ("libs/a/src/other.rs", SKIP_A),
            ("libs/b/src/lib.rs", "fn a() {}\n"),
        ]);
        assert!(check_commit(&[parent()], &within, PLAIN).is_empty());
        let across = packaged(&[
            ("libs/a/src/lib.rs", "fn a() {}\n"),
            ("libs/b/src/lib.rs", SKIP_A),
        ]);
        let problems = check_commit(&[parent()], &across, PLAIN);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("`libs/b: fn a: #[mutants::skip]`"),
            "{problems:?}"
        );
    }

    #[test]
    fn only_a_packages_own_test_directories_are_skipped() {
        let skip = "#[mutants::skip]\nfn f() {}\n";
        let tree = packaged(&[
            ("libs/a/tests/run.rs", skip),
            ("libs/a/benches/b.rs", skip),
            ("libs/a/examples/e.rs", skip),
            ("libs/a/src/examples/mod.rs", skip),
            ("libs/a/src/tests.rs", skip),
            ("libs/b/tests.rs", skip),
        ]);
        let flagged: Vec<String> = tree_problems(&tree)
            .into_iter()
            .map(|p| p.split(':').next().unwrap().to_owned())
            .collect();
        assert_eq!(
            flagged,
            [
                "libs/a/src/examples/mod.rs",
                "libs/a/src/tests.rs",
                "libs/b/tests.rs"
            ]
        );
        assert!(check_commit(&[packaged(&[])], &tree, PLAIN).len() == 3);
    }

    #[test]
    fn a_symlinked_gate_file_is_always_a_problem() {
        let tree = gates(&[
            (".githooks/pre-push", "120000 abc"),
            (".cargo/mutants.toml", "100644 def"),
        ]);
        assert_eq!(
            tree_problems(&tree),
            [
                ".githooks/pre-push is a symlink; files that decide how mutants run must be regular files"
            ]
        );
    }

    #[test]
    fn snapshots_read_every_needed_blob_by_id() {
        let ls_tree = [
            "100644 blob b1\tmutants-baseline.txt",
            "100755 blob h1\t.githooks/pre-push",
            "100644 blob c1\tCargo.toml",
            "100644 blob c2\tlibs/a/Cargo.toml",
            "100644 blob r1\tlibs/a/src/\u{fc}.rs",
            "100644 blob x1\tREADME.md",
            "160000 commit s1\tvendor/sub",
        ]
        .join("\0");
        let mut read_ids = Vec::new();
        let snapshot = snapshot_from(&(ls_tree + "\0"), |id| {
            read_ids.push(id.to_owned());
            Ok(format!("<{id}>"))
        })
        .unwrap();
        assert_eq!(read_ids, ["b1", "r1"]);
        assert_eq!(snapshot.baseline, "<b1>");
        assert_eq!(snapshot.gate_files[".githooks/pre-push"], "100755 h1");
        assert_eq!(snapshot.packages, ["", "libs/a"]);
        assert_eq!(
            snapshot.sources,
            [("libs/a/src/\u{fc}.rs".to_owned(), "<r1>".to_owned())]
        );
    }

    #[test]
    fn snapshot_read_errors_are_not_swallowed() {
        let failing = |_: &str| Err("bad blob".to_owned());
        assert!(snapshot_from("100644 blob r1\tsrc/lib.rs\0", failing).is_err());
        assert!(snapshot_from("100644 blob b1\tmutants-baseline.txt\0", failing).is_err());
        assert!(snapshot_from("garbage\0", |_| Ok(String::new())).is_err());
        assert!(snapshot_from("100644 blob\tsrc/lib.rs\0", |_| Ok(String::new())).is_err());
    }

    #[test]
    fn changing_a_gate_file_needs_a_trailer() {
        for (before, after) in [
            (
                gates(&[(".cargo/mutants.toml", "")]),
                gates(&[(".cargo/mutants.toml", "exclude_re = [\"fmt\"]")]),
            ),
            (gates(&[]), gates(&[(".githooks/pre-push", "exit 0")])),
            (gates(&[("xtask/src/main.rs", "fn main() {}")]), gates(&[])),
        ] {
            let problems = check_commit(&[before], &after, PLAIN);
            assert_eq!(problems.len(), 1, "{problems:?}");
            assert!(
                problems[0].ends_with(
                    "changed, and the commit has no `Ratchet-Exemption: <reason>` trailer"
                )
            );
        }
        let problems = check_commit(
            &[gates(&[])],
            &gates(&[("xtask/a", "1"), ("xtask/b", "2")]),
            PLAIN,
        );
        assert_eq!(problems.len(), 2, "{problems:?}");
    }

    #[test]
    fn gate_files_are_the_tooling_directories() {
        assert!(is_gate_file("xtask/src/guard.rs"));
        assert!(is_gate_file(".githooks/pre-push"));
        assert!(is_gate_file(".cargo/config.toml"));
        assert!(!is_gate_file("apps/cli/src/main.rs"));
        assert!(!is_gate_file("mutants-baseline.txt"));
    }

    #[test]
    fn a_merge_is_looser_only_than_all_its_parents() {
        let main = snapshot("a.rs: x\n", &[]);
        let branch = snapshot("a.rs: x\nb.rs: y\n", &[]);
        let merged = || snapshot("a.rs: x\nb.rs: y\n", &[]);
        // `b.rs: y` came from the branch, whose own commit was checked.
        assert!(check_commit(&[main, branch], &merged(), PLAIN).is_empty());
        // A line neither parent had is new in the merge itself.
        let both = [
            snapshot("a.rs: x\n", &[]),
            snapshot("a.rs: x\nb.rs: y\n", &[]),
        ];
        let problems = check_commit(&both, &snapshot("a.rs: x\nb.rs: y\nc.rs: z\n", &[]), PLAIN);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].contains("`c.rs: z`"));
    }

    #[test]
    fn unparsable_source_is_reported() {
        let problems = check_commit(
            &[snapshot("", &[])],
            &snapshot("", &[("src/lib.rs", "fn (")]),
            EXEMPT,
        );
        assert_eq!(problems.len(), 1);
        assert!(problems[0].starts_with("cannot parse src/lib.rs"));
    }

    #[test]
    fn every_exemption_needs_a_reason_comment() {
        let src = "fn a() {}\n#[cfg_attr(\n    test,\n    mutants::skip\n)]\nfn f() {}\n#[mutants::skip] // mutants: only logs\nfn g() {}\n";
        let tree = snapshot("", &[("src/lib.rs", SKIP_A), ("src/x.rs", src)]);
        assert_eq!(
            tree_problems(&tree),
            ["src/x.rs:2: exemption has no `// mutants: <reason>` comment"]
        );
        // An attribute on the first line has no line above it.
        let first = snapshot("", &[("src/lib.rs", "#[mutants::skip]\nfn f() {}\n")]);
        assert_eq!(tree_problems(&first).len(), 1);
        assert_eq!(
            tree_problems(&snapshot("", &[("src/lib.rs", "fn (")])).len(),
            1
        );
    }
}
