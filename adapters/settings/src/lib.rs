//! A project's `entail.toml`, read from its text: the file's shape, its
//! `[project]` table, and its `[products]`, with every problem in a spec
//! author's words. It reads no files, so the CLI and the playground's
//! WebAssembly checker say the same about a file. What depends on the disk,
//! such as whether each folder `[paths]` lists exists, is the caller's:
//! [`Settings`] gives the folders as written, with their spans.
//!
//! It is an adapter, not a core crate, because the `toml` crate needs `std`.

use std::collections::BTreeMap;
use std::ops::Range;

use entail_check::{Entry, Source};
use entail_dsl::Diagnostic;
use serde::Deserialize;
use toml::Spanned;

/// The name of a project's settings file.
pub const FILE_NAME: &str = "entail.toml";

/// What [`parse`] read from a file `toml` could read.
pub struct Parsed {
    pub settings: Settings,
    /// Every problem found, with spans into the text, in order of where
    /// they start within each table; empty when the file is fine.
    pub problems: Vec<Diagnostic>,
}

/// A project's settings, as written.
pub struct Settings {
    /// The spec folders `[paths]` lists, if it lists any.
    pub specs: Option<Folders>,
    /// The ontology folders `[paths]` lists, if it lists any.
    pub ontology: Option<Folders>,
    /// The products `[products]` lists, sorted by name. With none listed,
    /// a conflict check takes one product with every component.
    pub products: Vec<Product>,
}

/// One list of folders in `[paths]`.
pub struct Folders {
    /// The whole list's span.
    pub span: Range<usize>,
    /// Each folder as written, relative to `entail.toml`, with its span.
    pub folders: Vec<(String, Range<usize>)>,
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
    specs: Option<Spanned<Vec<Spanned<String>>>>,
    /// Ontology roots; `["ontology"]` by default.
    ontology: Option<Spanned<Vec<Spanned<String>>>>,
}

/// `listed` as [`Folders`].
fn folders(listed: Option<Spanned<Vec<Spanned<String>>>>) -> Option<Folders> {
    listed.map(|list| Folders {
        span: list.span(),
        folders: list
            .into_inner()
            .into_iter()
            .map(|folder| {
                let span = folder.span();
                (folder.into_inner(), span)
            })
            .collect(),
    })
}

/// Reads `text`, an `entail.toml`: the settings and every problem with
/// them, or, when `toml` cannot read the file, why.
pub fn parse(text: &str) -> Result<Parsed, Vec<Diagnostic>> {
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
    let products = config
        .products
        .map(|table| products(table, &mut problems))
        .unwrap_or_default();
    let settings = Settings {
        specs: folders(config.paths.specs),
        ontology: folders(config.paths.ontology),
        products,
    };
    Ok(Parsed { settings, problems })
}

/// The products of `[products]`, which must list at least one, each named
/// with letters, digits, `-`, and `_` only and naming a component at most
/// once.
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
    // `entail diagram` names files after products, so a name must be one
    // part of a file name on any system.
    let allowed = |c: char| c.is_ascii_alphanumeric() || c == '-' || c == '_';
    for name in table.keys() {
        let text = name.get_ref();
        if text.is_empty() || !text.chars().all(allowed) {
            problems.push(Diagnostic {
                message: format!("`{text}` is not a product name"),
                label: "use only letters, digits, `-`, and `_`, as in `with-display`".to_string(),
                span: name.span(),
                related: Vec::new(),
            });
        }
    }
    let entries: Vec<Entry> = table
        .iter()
        .flat_map(|(name, entries)| {
            entries.iter().map(|entry| Entry {
                product: name.get_ref(),
                text: entry.get_ref(),
                span: entry.span(),
            })
        })
        .collect();
    let (listed, pinned, found) = entail_check::product_entries(&entries);
    problems.extend(found);
    // Every product the table names, by name, with no entries yet.
    let mut products: BTreeMap<&str, Product> = table
        .keys()
        .map(|name| {
            let product = Product {
                name: name.get_ref().clone(),
                components: Vec::new(),
                pins: Vec::new(),
            };
            (name.get_ref().as_str(), product)
        })
        .collect();
    for listed in listed {
        let component = (listed.component.to_string(), listed.span);
        products
            .get_mut(listed.product)
            .unwrap()
            .components
            .push(component);
    }
    for pinned in pinned {
        products.get_mut(pinned.product).unwrap().pins.push(Pin {
            owner: pinned.owner.to_string(),
            group: pinned.group.to_string(),
            value: pinned.value.to_string(),
            span: pinned.span,
        });
    }
    products.into_values().collect()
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

/// A diagnostic for each component a product lists that the project in
/// `sources` does not define as a component, and each pin of what is not a
/// `const` group's value.
pub fn check_products(sources: &[Source], products: &[Product]) -> Vec<Diagnostic> {
    let listed: Vec<entail_check::Listed> = products
        .iter()
        .flat_map(|p| {
            p.components
                .iter()
                .map(|(component, span)| entail_check::Listed {
                    product: &p.name,
                    component,
                    span: span.clone(),
                })
        })
        .collect();
    let pinned: Vec<entail_check::Pinned> = products
        .iter()
        .flat_map(|p| {
            p.pins.iter().map(|pin| entail_check::Pinned {
                product: &p.name,
                owner: &pin.owner,
                group: &pin.group,
                value: &pin.value,
                span: pin.span.clone(),
            })
        })
        .collect();
    entail_check::check_products(sources, &listed, &pinned)
}

/// `products` as the verifier and the diagrams take them.
pub fn listed(products: &[Product]) -> Vec<entail_verify::project::Product> {
    let each = products.iter().map(|p| entail_verify::project::Product {
        name: p.name.clone(),
        components: p.components.iter().map(|(c, _)| c.clone()).collect(),
        pins: p
            .pins
            .iter()
            .map(|pin| (pin.owner.clone(), pin.group.clone(), pin.value.clone()))
            .collect(),
    });
    each.collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each problem's message and label, and the text under its span.
    fn problems(text: &str) -> Vec<(String, String, &str)> {
        let found = match parse(text) {
            Ok(parsed) => parsed.problems,
            Err(problems) => problems,
        };
        assert!(!found.is_empty(), "expected problems in {text:?}");
        found
            .into_iter()
            .map(|d| (d.message, d.label, &text[d.span]))
            .collect()
    }

    /// The products `text` lists, when it has no problems.
    fn products(text: &str) -> Vec<Product> {
        let Ok(parsed) = parse(text) else {
            panic!("{text}");
        };
        assert!(parsed.problems.is_empty(), "{text}");
        parsed.settings.products
    }

    /// The problems `text` has, when `toml` reads it.
    fn found(text: &str) -> Vec<Diagnostic> {
        let Ok(parsed) = parse(text) else {
            panic!("{text}");
        };
        parsed.problems
    }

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
    fn puts_tomls_errors_and_the_project_table_in_an_authors_words() {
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
            let found = problems(&text);
            let [(m, l, a)] = &found[..] else {
                panic!("{text:?}: {found:?}");
            };
            assert_eq!((m.as_str(), l.as_str()), (message, label), "{text:?}");
            if !at.is_empty() {
                assert_eq!(*a, at, "{text:?}");
            }
        }
        let [(message, label, _)] =
            &problems("[project]\nbase_iri = \"x:#\"\nbase_iri = \"y:#\"\n")[..]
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
            let found = problems(&text);
            let found: Vec<_> = found.into_iter().map(|(m, l, a)| ((m, l), a)).collect();
            assert_eq!(found, [(expected.clone(), at)], "{text}");
        }
        // Other tables keep the usual message.
        let text = format!("{base}[paths]\ntime = 3\n");
        assert_eq!(problems(&text)[0].0, "entail has no setting `time`");
    }

    #[test]
    fn reads_each_product_and_its_components() {
        let base = "[project]\nbase_iri = \"x:#\"\n";
        let read = |text: &str| -> Vec<(String, Vec<String>)> {
            let products = products(text).into_iter();
            products
                .map(|p| (p.name, p.components.into_iter().map(|(f, _)| f).collect()))
                .collect()
        };
        assert_eq!(read(base), []);
        let text =
            format!("{base}[products]\nwith-display = [\"Display\", \"Remote\"]\nbasic = []\n");
        let products = products(&text);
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
            problems(&text),
            [(
                "`[products]` lists no products".to_string(),
                "add one, such as `basic = []`, or remove the table".to_string(),
                "[products]",
            )]
        );
        let text = format!("{base}[products]\nfull = [\"Display\", \"Remote\", \"Display\"]\n");
        let found = found(&text);
        let [d] = &found[..] else { panic!("{found:?}") };
        assert_eq!(d.message, "`Display` is listed twice in product `full`");
        assert_eq!(d.label, "list each component once");
        assert_eq!(d.span.start, text.rfind("\"Display\"").unwrap());
        assert_eq!(d.related[0].span.start, text.find("\"Display\"").unwrap());
        assert_eq!(d.related[0].label, "listed here");
        let text = format!("{base}[products]\nfull = \"Display\"\n");
        let found = problems(&text);
        assert_eq!(found[0].0, "expected a list here, not a string");
        assert_eq!(
            found[0].1,
            "write a list of components, such as `[\"Display\"]`"
        );
        // A name is one part of a file name: never empty, and with no `.`,
        // `/`, or other character that a file system may read.
        let text =
            format!("{base}[products]\n\"a+b\" = []\n\"\" = []\n\"../x\" = []\nok_1-A = []\n");
        let label = "use only letters, digits, `-`, and `_`, as in `with-display`";
        let shown: Vec<(String, String, &str)> = problems(&text);
        assert_eq!(
            shown,
            [
                (
                    "`` is not a product name".to_string(),
                    label.to_string(),
                    "\"\""
                ),
                (
                    "`../x` is not a product name".to_string(),
                    label.to_string(),
                    "\"../x\""
                ),
                (
                    "`a+b` is not a product name".to_string(),
                    label.to_string(),
                    "\"a+b\""
                ),
            ]
        );
        // A table after `[products]` gets its own example back.
        let text = format!("{base}[products]\nfull = []\n[paths]\nspecs = \"s\"\n");
        assert_eq!(
            problems(&text)[0].1,
            "write a list of folders, such as `[\"specs\"]`"
        );
    }

    #[test]
    fn reads_each_pin_of_a_const_group() {
        let text = "[project]\nbase_iri = \"x:#\"\n[products]\n\
                    eu = [\"Display\", \" Thermostat.market= EU \", \"T.tier = Gold\", \"T.heat_mode = Low-Power\"]\n";
        let products = products(text);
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
        let found = found(text);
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
    fn gives_each_folder_list_as_written_with_its_spans() {
        let text = "[project]\nbase_iri = \"x:#\"\n[paths]\nspecs = [\"a\", \"b/c\"]\n";
        let Ok(parsed) = parse(text) else { panic!() };
        let specs = parsed.settings.specs.expect("listed");
        assert_eq!(&text[specs.span], "[\"a\", \"b/c\"]");
        let folders: Vec<(&str, &str)> = specs
            .folders
            .iter()
            .map(|(f, span)| (f.as_str(), &text[span.clone()]))
            .collect();
        assert_eq!(folders, [("a", "\"a\""), ("b/c", "\"b/c\"")]);
        // A list left out is the caller's default to fill in.
        assert!(parsed.settings.ontology.is_none());
    }

    #[test]
    fn checks_products_against_the_ontology_and_lists_them_for_the_verifier() {
        let text = "[project]\nbase_iri = \"x:#\"\n[products]\n\
                    full = [\"Bulb\", \"Lamp.market = EU\"]\nbad = [\"Shade\", \"Lamp.market = FR\"]\n";
        let products = products(text);
        let onto = "object Lamp {\n  const market = EU | US\n  has bulb?: Bulb\n}\nobject Bulb {\n  on press()\n}\n";
        let sources = [Source {
            module: Some("lamp"),
            text: onto,
            role: entail_check::Role::Ontology,
            reported: true,
        }];
        let found: Vec<&str> = check_products(&sources, &products)
            .iter()
            .map(|d| &text[d.span.clone()])
            .collect();
        assert_eq!(found, ["\"Shade\"", "\"Lamp.market = FR\""]);
        let shown: Vec<String> = listed(&products)
            .iter()
            .map(|p| format!("{} {:?} {:?}", p.name, p.components, p.pins))
            .collect();
        assert_eq!(
            shown,
            [
                r#"bad {"Shade"} [("Lamp", "market", "FR")]"#,
                r#"full {"Bulb"} [("Lamp", "market", "EU")]"#,
            ]
        );
    }
}
