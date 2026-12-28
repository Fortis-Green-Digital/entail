//! A project's `entail.toml`: finding it and reading it.

use std::collections::BTreeMap;
use std::ops::Range;
use std::path::{Path, PathBuf};

use entail_dsl::{Diagnostic, Related};
use serde::Deserialize;
use toml::Spanned;

/// The name of a project's settings file.
pub const FILE_NAME: &str = "entail.toml";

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

/// One product a project ships: its components and its pins.
pub struct Product {
    /// Its key in `[products]`.
    pub name: String,
    /// Each component's name, with its span in `entail.toml`.
    pub components: Vec<(String, Range<usize>)>,
    /// Each `const` group it pins, from entries such as
    /// `"Thermostat.market = EU"`.
    pub pins: Vec<Pin>,
}

/// `Owner.group = Value` in a product: the product gives the `const`
/// group that value in every state.
pub struct Pin {
    /// The object whose group it is.
    pub owner: String,
    /// The `const` group's name.
    pub group: String,
    /// The value it gives the group, which may have kinds below it.
    pub value: String,
    /// The entry's span in `entail.toml`.
    pub span: Range<usize>,
}

/// The pin `entry` writes, as owner, group, and value, if it is one.
fn pin(entry: &str) -> Option<(&str, &str, &str)> {
    let (left, value) = entry.split_once('=')?;
    let (owner, group) = left.trim().split_once('.')?;
    let name = |part: &str| {
        !part.is_empty()
            && part
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '-')
    };
    let value = value.trim();
    [owner, group, value]
        .into_iter()
        .all(name)
        .then_some((owner, group, value))
}

/// The `entail.toml` in `dir` or the nearest of its parents, as cargo finds
/// `Cargo.toml`.
pub fn find(dir: &Path) -> Option<PathBuf> {
    dir.ancestors()
        .map(|d| d.join(FILE_NAME))
        .find(|path| path.is_file())
}

/// The whole file.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    /// `[project]`, which must be there; a missing one is reported in
    /// author's words rather than serde's.
    project: Option<Spanned<ProjectTable>>,
    /// `[paths]`, which may be left out.
    #[serde(default)]
    paths: Paths,
    /// `[products]`: each product's name, and the components it has. Left
    /// out, every component is taken to ship together.
    products: Option<Spanned<ProductsTable>>,
}

/// The `[products]` table: each product's name and its components.
type ProductsTable = BTreeMap<Spanned<String>, Vec<Spanned<String>>>;

/// The `[project]` table.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProjectTable {
    /// The IRI that every term's IRI starts with. It must be there.
    base_iri: Option<Spanned<String>>,
}

/// The `[paths]` table. A list left out takes its default.
#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct Paths {
    /// Spec roots; `["specs"]` by default.
    specs: Option<Vec<Spanned<String>>>,
    /// Ontology roots; `["ontology"]` by default.
    ontology: Option<Vec<Spanned<String>>>,
}

/// Reads `text`, the `entail.toml` in `dir`, with roots relative to `dir`.
/// Returns every problem found, with spans into `text`.
pub fn parse(dir: &Path, text: &str) -> Result<Project, Vec<Diagnostic>> {
    let config: Config = toml::from_str(text).map_err(|error| {
        let start = error.span().map_or(0, |span| span.start);
        let (message, label) = toml_problem(error.message().trim_end(), table_at(text, start));
        Vec::from([Diagnostic {
            message,
            label,
            span: error.span().unwrap_or(0..0),
            related: Vec::new(),
        }])
    })?;
    let mut problems = Vec::new();
    let example = "`base_iri = \"https://example.com/thermostat#\"`";
    let missing = |message: &str, label: String, span| Diagnostic {
        message: message.to_string(),
        label,
        span,
        related: Vec::new(),
    };
    match &config.project {
        None => problems.push(missing(
            "`entail.toml` has no `[project]` table",
            format!("add `[project]` with {example}"),
            0..0,
        )),
        Some(project) => match &project.get_ref().base_iri {
            None => problems.push(missing(
                "`[project]` has no `base_iri`",
                format!("add {example}"),
                project.span(),
            )),
            Some(base_iri) => {
                if let Some(problem) = iri_problem(base_iri.get_ref()) {
                    problems.push(missing(
                        &problem,
                        "expected an IRI such as `https://example.com/thermostat#`".to_string(),
                        base_iri.span(),
                    ));
                }
            }
        },
    }
    let specs = roots(dir, config.paths.specs, "specs", false, &mut problems);
    let ontology = roots(dir, config.paths.ontology, "ontology", true, &mut problems);
    let products = config
        .products
        .map(|table| products(table, &mut problems))
        .unwrap_or_default();
    if problems.is_empty() {
        Ok(Project {
            specs,
            ontology,
            products,
        })
    } else {
        Err(problems)
    }
}

/// The products of `[products]`, which must list at least one, each naming
/// a component at most once.
fn products(table: Spanned<ProductsTable>, problems: &mut Vec<Diagnostic>) -> Vec<Product> {
    let span = table.span();
    let table = table.into_inner();
    if table.is_empty() {
        problems.push(Diagnostic {
            message: "`[products]` lists no products".to_string(),
            label: "add one, such as `basic = []`, or remove the table".to_string(),
            span,
            related: Vec::new(),
        });
    }
    let mut products = Vec::new();
    for (name, components) in table {
        let name = name.into_inner();
        let mut seen: BTreeMap<String, Range<usize>> = BTreeMap::new();
        let mut kept = Vec::new();
        let mut pins: Vec<Pin> = Vec::new();
        for component in components {
            let span = component.span();
            let component = component.into_inner();
            if component.contains('=') {
                let Some((owner, group, value)) = pin(&component) else {
                    problems.push(Diagnostic {
                        message: format!("`{component}` is neither a component nor a pin"),
                        label: "write a pin as `Owner.group = Value`, as in \
                                `\"Thermostat.market = EU\"`"
                            .to_string(),
                        span,
                        related: Vec::new(),
                    });
                    continue;
                };
                if let Some(first) = pins.iter().find(|p| p.owner == owner && p.group == group) {
                    problems.push(Diagnostic {
                        message: format!("`{owner}.{group}` is set twice in product `{name}`"),
                        label: "a product sets each `const` group once".to_string(),
                        span,
                        related: Vec::from([Related {
                            source: 0,
                            span: first.span.clone(),
                            label: "set here".to_string(),
                        }]),
                    });
                    continue;
                }
                pins.push(Pin {
                    owner: owner.to_string(),
                    group: group.to_string(),
                    value: value.to_string(),
                    span,
                });
                continue;
            }
            if let Some(first) = seen.get(&component) {
                problems.push(Diagnostic {
                    message: format!("`{component}` is listed twice in product `{name}`"),
                    label: "list each component once".to_string(),
                    span,
                    related: Vec::from([Related {
                        source: 0,
                        span: first.clone(),
                        label: "listed here".to_string(),
                    }]),
                });
                continue;
            }
            seen.insert(component.clone(), span.clone());
            kept.push((component, span));
        }
        products.push(Product {
            name,
            components: kept,
            pins,
        });
    }
    products
}

/// The name of the table whose header comes last before byte `at` of
/// `text`, such as `products`, or `""` before any header.
fn table_at(text: &str, at: usize) -> &str {
    let before = text.get(..at).unwrap_or(text);
    let header = before
        .lines()
        .rev()
        .map(str::trim)
        .find(|l| l.starts_with('['));
    header.map_or("", |h| h.trim_matches(['[', ']']).trim())
}

/// What to say about toml's `message`, in a spec author's words, as a
/// message and a label, for a problem in the table named `table`. toml and
/// serde put what they expected after a comma; the tests pin the forms read
/// here, so a toml upgrade that changes them fails a test.
fn toml_problem(message: &str, table: &str) -> (String, String) {
    let (what, expected) = message.split_once(", expected ").unwrap_or((message, ""));
    // serde's names for TOML's kinds of value.
    let plain = |kind: &str| match kind {
        "a sequence" | "sequence" => "a list".to_string(),
        "a map" | "map" => "a table".to_string(),
        kind if kind.starts_with("struct ") => "a table".to_string(),
        kind => kind.to_string(),
    };
    if let Some(found) = what.strip_prefix("invalid type: ") {
        let kind = found.split([' ', ',']).next().unwrap_or(found);
        let kind = plain(kind);
        let article = match kind.chars().next() {
            _ if kind.starts_with("a ") => "",
            Some('a' | 'e' | 'i' | 'o' | 'u') => "an ",
            _ => "a ",
        };
        let expected = plain(expected);
        let example = match expected.as_str() {
            "a list" if table == "products" => " of components, such as `[\"Display\"]`",
            "a list" => " of folders, such as `[\"specs\"]`",
            "a string" => " in quotes",
            _ => "",
        };
        return (
            format!("expected {expected} here, not {article}{kind}"),
            format!("write {expected}{example}"),
        );
    }
    if let Some(key) = what.strip_prefix("unknown field ") {
        // Tables that went with timings, which entail no longer checks.
        let gone = match (table, key) {
            ("", "`time`") => Some("`[time]`"),
            ("", "`verify`") => Some("`[verify]`"),
            _ => None,
        };
        if let Some(gone) = gone {
            return (
                format!("entail checks one step at a time, so it has no {gone} settings"),
                format!("remove {gone}"),
            );
        }
        return (
            format!("entail has no setting {key}"),
            format!("expected {expected}"),
        );
    }
    let label = if expected.is_empty() {
        "here".to_string()
    } else {
        format!("expected {expected}")
    };
    (what.to_string(), label)
}

/// The roots listed, under `dir`, or `default` when none are. A listed root
/// must be a folder; a default one may be missing, and then holds nothing.
/// If `apart`, as ontology roots must be, no root may be inside another,
/// because a file under both would have two module names.
fn roots(
    dir: &Path,
    listed: Option<Vec<Spanned<String>>>,
    default: &str,
    apart: bool,
    problems: &mut Vec<Diagnostic>,
) -> Vec<PathBuf> {
    let Some(listed) = listed else {
        return Vec::from([dir.join(default)]);
    };
    let mut roots = Vec::new();
    // Each earlier root that exists, by its real path, and its span.
    let mut real: Vec<(PathBuf, &Spanned<String>)> = Vec::new();
    for root in &listed {
        let path = dir.join(root.get_ref());
        roots.push(path.clone());
        let canonical = path.canonicalize().ok().filter(|p| p.is_dir());
        let Some(canonical) = canonical else {
            problems.push(Diagnostic {
                message: format!("there is no folder `{}`", root.get_ref()),
                label: format!("expected a folder relative to `{FILE_NAME}`"),
                span: root.span(),
                related: Vec::new(),
            });
            continue;
        };
        let overlap = real
            .iter()
            .find(|(other, _)| canonical.starts_with(other) || other.starts_with(&canonical));
        if apart && let Some((_, other)) = overlap {
            problems.push(Diagnostic {
                message: format!(
                    "ontology folders `{}` and `{}` overlap",
                    other.get_ref(),
                    root.get_ref()
                ),
                label: "a file in both would have two module names; list only one".to_string(),
                span: root.span(),
                related: Vec::from([Related {
                    source: 0,
                    span: other.span(),
                    label: "listed here".to_string(),
                }]),
            });
        }
        real.push((canonical, root));
    }
    roots
}

/// Why `iri` cannot be a base IRI, if it cannot. A base IRI is absolute,
/// ends in `#` or `/` so that names can follow it, and holds only characters
/// an IRI allows (RFC 3987), with `#` at most once and `%` only in escapes.
fn iri_problem(iri: &str) -> Option<String> {
    let scheme = iri.split_once(':').map_or("", |(scheme, _)| scheme);
    let scheme_chars = |c: char| c.is_ascii_alphanumeric() || "+-.".contains(c);
    if !scheme.starts_with(|c: char| c.is_ascii_alphabetic()) || !scheme.chars().all(scheme_chars) {
        return Some("`base_iri` must be absolute, starting with a scheme such as `https:`".into());
    }
    let forbidden = |c: char| {
        let n = u32::from(c);
        let private = (0xE000..=0xF8FF).contains(&n) || n >= 0xF_0000;
        let nonchar = (0xFDD0..=0xFDEF).contains(&n) || n & 0xFFFE == 0xFFFE;
        c.is_control() || c == ' ' || "<>\"{}|\\^`".contains(c) || private || nonchar
    };
    if let Some(c) = iri.chars().find(|&c| forbidden(c)) {
        return Some(format!("`base_iri` cannot contain {c:?}"));
    }
    // `[` and `]` may only enclose an IP address in the host, which comes
    // after `//` and ends at the next `/`, `?`, or `#`.
    let rest = &iri[scheme.len() + 1..];
    let after_host = match rest.strip_prefix("//") {
        Some(authority) => authority
            .find(['/', '?', '#'])
            .map_or("", |end| &authority[end..]),
        None => rest,
    };
    if after_host.contains(['[', ']']) {
        return Some("`base_iri` can contain `[` and `]` only around an IP address".into());
    }
    if iri.matches('#').count() > 1 {
        return Some("`base_iri` can contain `#` only once".into());
    }
    let escape = |at: usize| {
        let hex = iri.get(at + 1..at + 3);
        hex.is_some_and(|hex| hex.chars().all(|c| c.is_ascii_hexdigit()))
    };
    if !iri.match_indices('%').all(|(at, _)| escape(at)) {
        return Some("`base_iri` must follow each `%` with two hex digits".into());
    }
    if !iri.ends_with(['#', '/']) {
        return Some("`base_iri` must end in `#` or `/`, so that names can follow it".into());
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::tree;

    #[test]
    fn a_base_iri_is_absolute_ends_in_a_separator_and_holds_only_iri_characters() {
        for good in [
            "https://example.com/thermostat#",
            "https://example.com/terms/",
            "urn:x-entail:t#",
            "a+b-c.d:x/",
            "https://exämple.com/%C3%A9#",
            "https://example.com/a#b/",
            "https://[::1]:8080/terms/",
            "https://[2001:db8::1]#",
        ] {
            assert_eq!(iri_problem(good), None, "{good}");
        }
        let absolute = "`base_iri` must be absolute, starting with a scheme such as `https:`";
        let end = "`base_iri` must end in `#` or `/`, so that names can follow it";
        let percent = "`base_iri` must follow each `%` with two hex digits";
        let brackets = "`base_iri` can contain `[` and `]` only around an IP address";
        for (bad, problem) in [
            ("example.com/t#", absolute),
            ("://example.com/t#", absolute),
            ("1http://example.com/t#", absolute),
            ("ht_tp://example.com/t#", absolute),
            ("https://example.com/t", end),
            ("https://example.com/t#x", end),
            ("https://example.com/a b#", "`base_iri` cannot contain ' '"),
            ("https://example.com/<t>#", "`base_iri` cannot contain '<'"),
            (
                "https://example.com/\u{7f}#",
                "`base_iri` cannot contain '\\u{7f}'",
            ),
            ("https://example.com/^#", "`base_iri` cannot contain '^'"),
            (
                "https://example.com/a#b#",
                "`base_iri` can contain `#` only once",
            ),
            ("https://example.com/%2#", percent),
            ("https://example.com/%G0/", percent),
            ("https://example.com/%é0/", percent),
            ("https://example.com/%", percent),
            ("https://e.com/[x]#", brackets),
            ("https://e.com/a#[x]/", brackets),
            ("urn:[x]/", brackets),
            (
                "https://e.com/\u{e000}#",
                "`base_iri` cannot contain '\\u{e000}'",
            ),
            (
                "https://e.com/\u{fdd0}#",
                "`base_iri` cannot contain '\\u{fdd0}'",
            ),
            (
                "https://e.com/\u{1fffe}#",
                "`base_iri` cannot contain '\\u{1fffe}'",
            ),
            (
                "https://e.com/\u{f0000}#",
                "`base_iri` cannot contain '\\u{f0000}'",
            ),
        ] {
            assert_eq!(iri_problem(bad).as_deref(), Some(problem), "{bad}");
        }
    }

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
        // toml's own errors, in an author's words.
        let base = "[project]\nbase_iri = \"x:#\"\n";
        for (text, message, label, at) in [
            (
                format!("{base}[path]\n"),
                "entail has no setting `path`",
                "expected one of `project`, `paths`, `products`",
                "path",
            ),
            (
                format!("{base}[paths]\nspecs = \"specs\"\n"),
                "expected a list here, not a string",
                "write a list of folders, such as `[\"specs\"]`",
                "\"specs\"",
            ),
            (
                "[project]\nbase_iri = 3\n".to_string(),
                "expected a string here, not an integer",
                "write a string in quotes",
                "3",
            ),
            (
                "project = true\n".to_string(),
                "expected a table here, not a boolean",
                "write a table",
                "true",
            ),
            (
                format!("{base}[paths]\nontology = {{}}\n"),
                "expected a list here, not a table",
                "write a list of folders, such as `[\"specs\"]`",
                "{}",
            ),
            (
                "[paths]\n".to_string(),
                "`entail.toml` has no `[project]` table",
                "add `[project]` with `base_iri = \"https://example.com/thermostat#\"`",
                "",
            ),
            (
                "[project]\n\n".to_string(),
                "`[project]` has no `base_iri`",
                "add `base_iri = \"https://example.com/thermostat#\"`",
                "[project]",
            ),
            (
                "[project\n".to_string(),
                "unclosed table",
                "expected `]`",
                "",
            ),
        ] {
            let found = problems(&dir, &text);
            let [(m, l, a)] = &found[..] else {
                panic!("{text:?}: {found:?}");
            };
            assert_eq!((m.as_str(), l.as_str()), (message, label), "{text:?}");
            if !at.is_empty() {
                assert_eq!(*a, at, "{text:?}");
            }
        }
        let [(message, label, _)] =
            &problems(&dir, "[project]\nbase_iri = \"x:#\"\nbase_iri = \"y:#\"\n")[..]
        else {
            panic!();
        };
        assert!(
            !message.contains("expected") && !message.ends_with('\n'),
            "{message:?}"
        );
        assert_eq!(label, "here");
    }

    #[test]
    fn the_settings_that_went_with_timings_say_so() {
        let dir = tree("config-timings", &[]);
        let base = "[project]\nbase_iri = \"x:#\"\n";
        let time = (
            "entail checks one step at a time, so it has no `[time]` settings".to_string(),
            "remove `[time]`".to_string(),
        );
        let verify = (
            "entail checks one step at a time, so it has no `[verify]` settings".to_string(),
            "remove `[verify]`".to_string(),
        );
        for (text, expected, at) in [
            ("[time]\nevent_gap = \"1 s\"\n", &time, "time"),
            ("[verify]\nmax_ticks = 8\n", &verify, "verify"),
        ] {
            let text = format!("{base}{text}");
            let found = problems(&dir, &text);
            let found: Vec<_> = found.into_iter().map(|(m, l, a)| ((m, l), a)).collect();
            assert_eq!(found, [(expected.clone(), at)], "{text}");
        }
        // Other tables keep the usual message.
        let text = format!("{base}[paths]\ntime = 3\n");
        assert_eq!(problems(&dir, &text)[0].0, "entail has no setting `time`");
    }

    #[test]
    fn reads_each_product_and_its_components() {
        let dir = tree("config-products", &[]);
        let base = "[project]\nbase_iri = \"x:#\"\n";
        let read = |text: &str| -> Vec<(String, Vec<String>)> {
            let Ok(project) = parse(&dir, text) else {
                panic!("{text}");
            };
            let products = project.products.into_iter();
            products
                .map(|p| (p.name, p.components.into_iter().map(|(f, _)| f).collect()))
                .collect()
        };
        assert_eq!(read(base), []);
        let text =
            format!("{base}[products]\nwith-display = [\"Display\", \"Remote\"]\nbasic = []\n");
        let products = parse(&dir, &text).ok().unwrap().products;
        let (component, span) = &products[1].components[1];
        assert_eq!(
            (component.as_str(), &text[span.clone()]),
            ("Remote", "\"Remote\"")
        );
        assert_eq!(
            read(&text),
            [
                ("basic".to_string(), Vec::new()),
                (
                    "with-display".to_string(),
                    Vec::from(["Display".to_string(), "Remote".to_string()])
                ),
            ]
        );
        let text = format!("{base}[products]\n");
        assert_eq!(
            problems(&dir, &text),
            [(
                "`[products]` lists no products".to_string(),
                "add one, such as `basic = []`, or remove the table".to_string(),
                "[products]",
            )]
        );
        let text = format!("{base}[products]\nfull = [\"Display\", \"Remote\", \"Display\"]\n");
        let Err(found) = parse(&dir, &text) else {
            panic!();
        };
        let [d] = &found[..] else { panic!("{found:?}") };
        assert_eq!(d.message, "`Display` is listed twice in product `full`");
        assert_eq!(d.label, "list each component once");
        assert_eq!(d.span.start, text.rfind("\"Display\"").unwrap());
        assert_eq!(d.related[0].span.start, text.find("\"Display\"").unwrap());
        assert_eq!(d.related[0].label, "listed here");
        let text = format!("{base}[products]\nfull = \"Display\"\n");
        let found = problems(&dir, &text);
        assert_eq!(found[0].0, "expected a list here, not a string");
        assert_eq!(
            found[0].1,
            "write a list of components, such as `[\"Display\"]`"
        );
        // A table after `[products]` gets its own example back.
        let text = format!("{base}[products]\nfull = []\n[paths]\nspecs = \"s\"\n");
        assert_eq!(
            problems(&dir, &text)[0].1,
            "write a list of folders, such as `[\"specs\"]`"
        );
    }

    #[test]
    fn reads_each_pin_of_a_const_group() {
        let dir = tree("config-pins", &[]);
        let text = "[project]\nbase_iri = \"x:#\"\n[products]\n\
                    eu = [\"Display\", \" Thermostat.market= EU \", \"T.tier = Gold\", \"T.heat_mode = Low-Power\"]\n";
        let products = parse(&dir, text).ok().unwrap().products;
        let pins: Vec<(&str, &str, &str, &str)> = products[0]
            .pins
            .iter()
            .map(|p| {
                (
                    p.owner.as_str(),
                    p.group.as_str(),
                    p.value.as_str(),
                    &text[p.span.clone()],
                )
            })
            .collect();
        assert_eq!(
            pins,
            [
                ("Thermostat", "market", "EU", "\" Thermostat.market= EU \""),
                ("T", "tier", "Gold", "\"T.tier = Gold\""),
                ("T", "heat_mode", "Low-Power", "\"T.heat_mode = Low-Power\""),
            ]
        );
        assert_eq!(products[0].components.len(), 1);
        let text = "[project]\nbase_iri = \"x:#\"\n[products]\n\
                    eu = [\"T.m = A\", \"T.m = B\", \"T = A\", \"T.m = \", \"T.m.x = A\", \"T. = A\", \"T.m = A B\"]\n";
        let Err(found) = parse(&dir, text) else {
            panic!();
        };
        let shown: Vec<(&str, &str)> = found
            .iter()
            .map(|d| (d.message.as_str(), &text[d.span.clone()]))
            .collect();
        let neither = |entry: &'static str| -> String {
            format!("`{entry}` is neither a component nor a pin")
        };
        assert_eq!(
            shown,
            [
                ("`T.m` is set twice in product `eu`", "\"T.m = B\""),
                (neither("T = A").as_str(), "\"T = A\""),
                (neither("T.m = ").as_str(), "\"T.m = \""),
                (neither("T.m.x = A").as_str(), "\"T.m.x = A\""),
                (neither("T. = A").as_str(), "\"T. = A\""),
                (neither("T.m = A B").as_str(), "\"T.m = A B\""),
            ]
        );
        assert_eq!(found[0].label, "a product sets each `const` group once");
        assert_eq!(&text[found[0].related[0].span.clone()], "\"T.m = A\"");
        assert_eq!(
            found[1].label,
            "write a pin as `Owner.group = Value`, as in `\"Thermostat.market = EU\"`"
        );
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
