//! A project's `entail.toml`: finding it, and reading it with the folders
//! it lists resolved on disk. `entail-settings` reads the text, as the
//! playground does, and this module adds what needs the disk.

use std::ops::Range;
use std::path::{Path, PathBuf};

use entail_dsl::{Diagnostic, Related};
use entail_settings::Folders;

pub use entail_settings::{FILE_NAME, Product};

/// A project's settings.
pub struct Project {
    /// Folders that hold spec files.
    pub specs: Vec<PathBuf>,
    /// Folders that hold ontology files. Module names are paths under them.
    pub ontology: Vec<PathBuf>,
    /// The products `[products]` lists, sorted by name. With none listed,
    /// a conflict check takes one product with every component.
    pub products: Vec<Product>,
}

/// The `entail.toml` in `dir` or the nearest of its parents, as cargo finds
/// `Cargo.toml`.
pub fn find(dir: &Path) -> Option<PathBuf> {
    dir.ancestors()
        .map(|d| d.join(FILE_NAME))
        .find(|path| path.is_file())
}

/// Reads `text`, the `entail.toml` in `dir`, with roots relative to `dir`.
/// Returns every problem found, with spans into `text`, in order of where
/// they start.
pub fn parse(dir: &Path, text: &str) -> Result<Project, Vec<Diagnostic>> {
    let parsed = entail_settings::parse(text)?;
    let mut problems = parsed.problems;
    let settings = parsed.settings;
    let specs = roots(dir, settings.specs, "specs", false, &mut problems);
    let ontology = roots(dir, settings.ontology, "ontology", true, &mut problems);
    if problems.is_empty() {
        Ok(Project {
            specs,
            ontology,
            products: settings.products,
        })
    } else {
        problems.sort_by_key(|d| d.span.start);
        Err(problems)
    }
}

/// The roots listed, under `dir`, or `default` when none are. A listed root
/// must be a folder; a default one may be missing, and then holds nothing.
/// If `apart`, as ontology roots must be, no root may be inside another,
/// because a file under both would have two module names.
fn roots(
    dir: &Path,
    listed: Option<Folders>,
    default: &str,
    apart: bool,
    problems: &mut Vec<Diagnostic>,
) -> Vec<PathBuf> {
    let Some(listed) = listed else {
        return Vec::from([dir.join(default)]);
    };
    let listed = listed.folders;
    let mut roots = Vec::new();
    // Each earlier root that exists, by its real path, and its span.
    let mut real: Vec<(PathBuf, &(String, Range<usize>))> = Vec::new();
    for root in &listed {
        let path = dir.join(&root.0);
        roots.push(path.clone());
        let canonical = path.canonicalize().ok().filter(|p| p.is_dir());
        let Some(canonical) = canonical else {
            problems.push(Diagnostic {
                message: format!("there is no folder `{}`", root.0),
                label: format!("expected a folder relative to `{FILE_NAME}`"),
                span: root.1.clone(),
                related: Vec::new(),
            });
            continue;
        };
        let overlap = real
            .iter()
            .find(|(other, _)| canonical.starts_with(other) || other.starts_with(&canonical));
        if apart && let Some((_, other)) = overlap {
            problems.push(Diagnostic {
                message: format!("ontology folders `{}` and `{}` overlap", other.0, root.0),
                label: "a file in both would have two module names; list only one".to_string(),
                span: root.1.clone(),
                related: Vec::from([Related {
                    source: 0,
                    span: other.1.clone(),
                    label: "listed here".to_string(),
                }]),
            });
        }
        real.push((canonical, root));
    }
    roots
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::tree;

    #[test]
    fn reads_roots_with_their_defaults() {
        let dir = tree("config-roots", &[("a/x", ""), ("b/y", "")]);
        let base = "[project]\nbase_iri = \"https://example.com/t#\"\n";
        let project = parse(&dir, base).unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(project.specs, [dir.join("specs")]);
        assert_eq!(project.ontology, [dir.join("ontology")]);
        let listed = format!("{base}[paths]\nspecs = [\"a\", \"b\"]\nontology = []\n");
        let project = parse(&dir, &listed).unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(project.specs, [dir.join("a"), dir.join("b")]);
        assert_eq!(project.ontology, Vec::<PathBuf>::new());
    }

    /// Each problem's message and label, and the text under its span.
    fn problems<'a>(dir: &Path, text: &'a str) -> Vec<(String, String, &'a str)> {
        let Err(problems) = parse(dir, text) else {
            panic!("expected problems in {text:?}");
        };
        problems
            .into_iter()
            .map(|d| (d.message, d.label, &text[d.span]))
            .collect()
    }

    #[test]
    fn points_at_each_problem_in_the_file() {
        let dir = tree("config-problems", &[("specs/x", "")]);
        let text = "[project]\nbase_iri = \"https://example.com/t\"\n\
                    [paths]\nspecs = [\"specs\", \"gone\"]\nontology = [\"lost\"]\n";
        let expect = |message: &str, label: &str, at: &'static str| {
            (message.to_string(), label.to_string(), at)
        };
        assert_eq!(
            problems(&dir, text),
            [
                expect(
                    "`base_iri` must end in `#` or `/`, so that names can follow it",
                    "expected an IRI such as `https://example.com/thermostat#`",
                    "\"https://example.com/t\"",
                ),
                expect(
                    "there is no folder `gone`",
                    "expected a folder relative to `entail.toml`",
                    "\"gone\"",
                ),
                expect(
                    "there is no folder `lost`",
                    "expected a folder relative to `entail.toml`",
                    "\"lost\"",
                ),
            ]
        );
        // What needs the disk comes in file order with the rest, which
        // `entail-settings` checks.
        let text = "[paths]\nspecs = [\"gone\"]\n[project]\nbase_iri = \"x\"\n";
        let found: Vec<&str> = problems(&dir, text).into_iter().map(|p| p.2).collect();
        assert_eq!(found, ["\"gone\"", "\"x\""]);
    }

    #[test]
    fn ontology_folders_cannot_overlap_but_spec_folders_can() {
        let dir = tree(
            "config-overlap",
            &[("a/b/x", ""), ("c/x", ""), ("link/x", "")],
        );
        let base = "[project]\nbase_iri = \"x:#\"\n[paths]\n";
        let text =
            format!("{base}specs = [\"a\", \"a/b\"]\nontology = [\"a/b\", \"c\", \"a\", \"c/\"]\n");
        let Err(found) = parse(&dir, &text) else {
            panic!("expected problems");
        };
        let shown: Vec<(&str, &str, Vec<&str>)> = found
            .iter()
            .map(|d| {
                let related = d.related.iter().map(|r| &text[r.span.clone()]).collect();
                (d.message.as_str(), &text[d.span.clone()], related)
            })
            .collect();
        assert_eq!(
            shown,
            [
                (
                    "ontology folders `a/b` and `a` overlap",
                    "\"a\"",
                    Vec::from(["\"a/b\""])
                ),
                (
                    "ontology folders `c` and `c/` overlap",
                    "\"c/\"",
                    Vec::from(["\"c\""])
                ),
            ]
        );
        assert_eq!(
            found[0].label,
            "a file in both would have two module names; list only one"
        );
        assert_eq!(found[0].related[0].label, "listed here");
        // Through a symlink, two names for one folder still overlap.
        std::os::unix::fs::symlink(dir.join("c"), dir.join("alias")).unwrap();
        let text = format!("{base}ontology = [\"c\", \"alias\"]\n");
        assert!(parse(&dir, &text).is_err());
        let apart = format!("{base}ontology = [\"a/b\", \"c\"]\n");
        assert!(parse(&dir, &apart).is_ok());
    }

    #[test]
    fn finds_the_nearest_entail_toml_above() {
        let dir = tree(
            "config-find",
            &[
                ("entail.toml", ""),
                ("inner/entail.toml/x", ""),
                ("inner/deep/x", ""),
            ],
        );
        // A folder named `entail.toml` is not one.
        assert_eq!(find(&dir.join("inner/deep")), Some(dir.join(FILE_NAME)));
        assert_eq!(find(&dir), Some(dir.join(FILE_NAME)));
    }
}
