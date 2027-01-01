//! `entail check` as a WebAssembly module, for the online editor on the
//! site. It reads no files: the page passes a whole project as JSON and
//! gets every file's diagnostics and links back as JSON.
//!
//! The page calls [`entail_input`] for a buffer of the input's length,
//! writes the UTF-8 JSON into it, calls [`entail_check`], which returns the
//! report's length, and reads that many bytes from [`entail_output`]. Both
//! buffers live in this module's memory until the next call, so the module
//! needs no allocator exports and no JavaScript glue, and its only `unsafe`
//! is the `#[unsafe(no_mangle)]` that exports each function by name.
//!
//! A project here keeps the default folders, `ontology/` and `specs/`, as
//! every example does, so `entail.toml` is read for `[products]`, whose
//! entries it checks as the CLI does, and for `[paths]`, which may only
//! list those folders. A file that is not TOML, or that holds the wrong
//! type where those tables are, is reported too, since the playground lets
//! readers edit it. Everything else about the project's settings, and every
//! other check on them, stays with the CLI. Each `.entail` file's name is
//! checked as the CLI checks it: its extension must give its role, and an
//! ontology file must sit under `ontology/` with a name an import can write.

use std::collections::BTreeMap;
use std::sync::Mutex;

use entail_check::{Entry, Role, Source};
use entail_dsl::Diagnostic;
use serde::{Deserialize, Serialize};
use toml::Spanned;

/// The input the page wrote, read by the next [`entail_check`].
static INPUT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// The report of the last [`entail_check`].
static OUTPUT: Mutex<String> = Mutex::new(String::new());

/// A buffer of `len` bytes for the page to write the project into.
#[unsafe(no_mangle)]
pub extern "C" fn entail_input(len: usize) -> *mut u8 {
    let mut input = INPUT.lock().unwrap();
    input.clear();
    input.resize(len, 0);
    input.as_mut_ptr()
}

/// Checks the project in the input buffer and returns the report's length
/// in bytes.
#[unsafe(no_mangle)]
pub extern "C" fn entail_check() -> usize {
    let input = INPUT.lock().unwrap();
    let report = report(&String::from_utf8_lossy(&input));
    let mut output = OUTPUT.lock().unwrap();
    *output = report;
    output.len()
}

/// The report of the last [`entail_check`].
#[unsafe(no_mangle)]
pub extern "C" fn entail_output() -> *const u8 {
    OUTPUT.lock().unwrap().as_ptr()
}

/// The project the page sends.
#[derive(Deserialize)]
struct Project {
    /// Every file, by its path from the project's folder, as
    /// `specs/door.spec.entail`.
    files: Vec<FileIn>,
}

/// One file of the project.
#[derive(Deserialize)]
struct FileIn {
    path: String,
    text: String,
}

/// What [`report`] returns: every file sent, sorted by path.
#[derive(Serialize, Debug, PartialEq)]
struct Report {
    files: Vec<FileOut>,
}

/// One file's diagnostics and links, sorted by where they start. Every
/// offset counts UTF-16 code units, as JavaScript strings and the editor
/// do, rather than the checker's bytes.
#[derive(Serialize, Debug, PartialEq)]
struct FileOut {
    path: String,
    diagnostics: Vec<DiagnosticOut>,
    links: Vec<LinkOut>,
}

/// A diagnostic, with the places that explain it.
#[derive(Serialize, Debug, PartialEq)]
struct DiagnosticOut {
    from: usize,
    to: usize,
    message: String,
    label: String,
    related: Vec<RelatedOut>,
}

/// A place in any file that explains a diagnostic.
#[derive(Serialize, Debug, PartialEq)]
struct RelatedOut {
    path: String,
    from: usize,
    to: usize,
    label: String,
}

/// A name and the definition it names, in `path` at `target`; an import's
/// target is the start of the module's file.
#[derive(Serialize, Debug, PartialEq)]
struct LinkOut {
    from: usize,
    to: usize,
    path: String,
    target: usize,
}

/// The `[products]` and `[paths]` tables, all the editor reads of
/// `entail.toml`.
#[derive(Deserialize, Default)]
struct Settings {
    #[serde(default)]
    products: BTreeMap<String, Vec<Spanned<String>>>,
    #[serde(default)]
    paths: Paths,
}

/// The `[paths]` table, which may only list the default folders.
#[derive(Deserialize, Default)]
struct Paths {
    specs: Option<Spanned<Vec<String>>>,
    ontology: Option<Spanned<Vec<String>>>,
}

/// The settings `text` holds, or why they cannot be read.
fn settings(text: &str) -> Result<Settings, Vec<Diagnostic>> {
    let settings: Settings = toml::from_str(text).map_err(|error| {
        // toml's message ends with a newline, and may run to several lines.
        let reason = error.message().trim_end().replace('\n', " ");
        let span = error.span().unwrap_or(0..0);
        Vec::from([Diagnostic {
            message: format!("`entail.toml` cannot be read: {reason}"),
            label: "fix this first: the products are read from this file".to_string(),
            span,
            related: Vec::new(),
        }])
    })?;
    let problems: Vec<Diagnostic> = [
        ("specs", &settings.paths.specs),
        ("ontology", &settings.paths.ontology),
    ]
    .into_iter()
    .filter_map(|(key, listed)| {
        let listed = listed.as_ref()?;
        (listed.get_ref() != &[key]).then(|| Diagnostic {
            message: format!(
                "this editor keeps the default folders, so `{key}` must list only `{key}`"
            ),
            label: format!("write `{key} = [\"{key}\"]`, or remove it"),
            span: listed.span(),
            related: Vec::new(),
        })
    })
    .collect();
    if problems.is_empty() {
        Ok(settings)
    } else {
        Err(problems)
    }
}

/// The report for `json`, a [`Project`]. Input that is not one, which the
/// page never sends, is reported as no files.
fn report(json: &str) -> String {
    let files = match serde_json::from_str::<Project>(json) {
        Ok(project) => check(project.files),
        Err(_) => Vec::new(),
    };
    serde_json::to_string(&Report { files }).unwrap()
}

/// Checks `files` together, as `entail check` checks a whole project.
fn check(mut files: Vec<FileIn>) -> Vec<FileOut> {
    // The CLI passes files sorted by path, so which of two clashing items
    // is flagged never depends on the order the page sends them in.
    files.sort_by(|a, b| a.path.cmp(&b.path));
    let mut out: Vec<FileOut> = files
        .iter()
        .map(|file| FileOut {
            path: file.path.clone(),
            diagnostics: Vec::new(),
            links: Vec::new(),
        })
        .collect();
    let toml = files.iter().position(|f| f.path == "entail.toml");
    let settings = match toml.map(|i| (i, settings(&files[i].text))) {
        None => Settings::default(),
        Some((_, Ok(settings))) => settings,
        // As in the CLI, a project whose `entail.toml` cannot be read
        // reports that alone.
        Some((i, Err(problems))) => {
            out[i].diagnostics = problems.iter().map(|d| shape(d, &files, i, &[])).collect();
            return out;
        }
    };
    let entries: Vec<Entry> = settings
        .products
        .iter()
        .flat_map(|(product, entries)| {
            entries.iter().map(|entry| Entry {
                product,
                text: entry.get_ref(),
                span: entry.span(),
            })
        })
        .collect();
    let (listed, pinned, problems) = entail_check::product_entries(&entries);
    // As in the CLI, a project whose `entail.toml` has problems of its own
    // reports those alone.
    if let (Some(i), false) = (toml, problems.is_empty()) {
        out[i].diagnostics = problems.iter().map(|d| shape(d, &files, i, &[])).collect();
        return out;
    }
    let mut members = Vec::new();
    let mut sources = Vec::new();
    // Why no import can name each ontology file that none can, by index.
    let mut unnamed = BTreeMap::new();
    for (i, file) in files.iter().enumerate() {
        let Some(role) = entail_check::role(&file.path) else {
            // The CLI finds only `.entail` files in a project.
            if file.path.ends_with(".entail") {
                let problem = entail_check::unknown_role(&file.path);
                out[i].diagnostics = Vec::from([shape(&problem, &files, i, &[])]);
            }
            continue;
        };
        let module = match (role, file.path.strip_prefix("ontology/")) {
            (Role::Spec, _) => None,
            (Role::Ontology, Some(relative)) => entail_check::module_name(relative)
                .map_err(|problem| unnamed.insert(i, problem))
                .ok(),
            (Role::Ontology, None) => {
                unnamed.insert(i, entail_check::outside_ontology(&file.path));
                None
            }
        };
        members.push(i);
        sources.push((role, module));
    }
    let sources: Vec<Source> = members
        .iter()
        .zip(&sources)
        .map(|(&i, (role, module))| Source {
            module: module.as_deref(),
            text: &files[i].text,
            role: *role,
            reported: true,
        })
        .collect();
    let mut checked = entail_check::check_project(&sources);
    for (member, &i) in members.iter().enumerate() {
        let mut diagnostics = std::mem::take(&mut checked.diagnostics[member]);
        // As in the CLI, a file no import can name says so first.
        diagnostics.splice(0..0, unnamed.remove(&i));
        out[i].diagnostics = diagnostics
            .iter()
            .map(|d| shape(d, &files, i, &members))
            .collect();
        out[i].links = checked.links[member]
            .iter()
            .map(|link| {
                let target = &files[members[link.source]];
                LinkOut {
                    from: utf16(&files[i].text, link.span.start),
                    to: utf16(&files[i].text, link.span.end),
                    path: target.path.clone(),
                    target: utf16(&target.text, link.target.start),
                }
            })
            .collect();
    }
    if let Some(i) = toml {
        out[i].diagnostics = entail_check::check_products(&sources, &listed, &pinned)
            .iter()
            .map(|d| shape(d, &files, i, &[]))
            .collect();
    }
    out
}

/// `diagnostic` in the file at `files[file]`, with its related places'
/// sources, indices into `members`, made paths. With no `members`, every
/// related place is in that file.
fn shape(
    diagnostic: &Diagnostic,
    files: &[FileIn],
    file: usize,
    members: &[usize],
) -> DiagnosticOut {
    let text = &files[file].text;
    let related = diagnostic
        .related
        .iter()
        .map(|r| {
            let at = members.get(r.source).map_or(file, |&i| i);
            RelatedOut {
                path: files[at].path.clone(),
                from: utf16(&files[at].text, r.span.start),
                to: utf16(&files[at].text, r.span.end),
                label: r.label.clone(),
            }
        })
        .collect();
    DiagnosticOut {
        from: utf16(text, diagnostic.span.start),
        to: utf16(text, diagnostic.span.end),
        message: diagnostic.message.clone(),
        label: diagnostic.label.clone(),
        related,
    }
}

/// Byte `offset` of `text` in UTF-16 code units.
fn utf16(text: &str, offset: usize) -> usize {
    text[..offset].encode_utf16().count()
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    /// The report for `files`, as `(path, text)`, sent in that order.
    fn run(files: &[(&str, &str)]) -> Value {
        let files: Vec<Value> = files
            .iter()
            .map(|(path, text)| json!({"path": path, "text": text}))
            .collect();
        let report = report(&json!({ "files": files }).to_string());
        serde_json::from_str(&report).unwrap()
    }

    /// The report's entry for `path`.
    fn file<'a>(report: &'a Value, path: &str) -> &'a Value {
        let files = report["files"].as_array().unwrap();
        files.iter().find(|f| f["path"] == path).unwrap()
    }

    // `ö` and `ß` take two bytes each and one UTF-16 unit, so every offset
    // after them differs between bytes and the editor's units.
    const DEVICES: &str = "// Größe\nobject Lamp {\n  power = On | Off\n  on press()\n}\n";
    const A: &str =
        "import hvac.devices\nsubject Lamp\nrequirement L-1 { when press the Lamp shall be On }\n";
    const B: &str = "import hvac.devices\nsubject Lamp\n// é\nrequirement L-1 { when press the Lamp shall be Off }\n";

    #[test]
    fn checks_files_together_sorted_by_path_with_utf16_offsets() {
        // Sent out of order: the CLI sorts by path, so `a` keeps the ID.
        let report = run(&[
            ("specs/b.spec.entail", B),
            ("README.md", "not checked"),
            ("ontology/hvac/devices.onto.entail", DEVICES),
            ("specs/a.spec.entail", A),
        ]);
        let paths: Vec<&str> = report["files"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f["path"].as_str().unwrap())
            .collect();
        let expected = [
            "README.md",
            "ontology/hvac/devices.onto.entail",
            "specs/a.spec.entail",
            "specs/b.spec.entail",
        ];
        assert_eq!(paths, expected);
        assert_eq!(file(&report, "README.md")["diagnostics"], json!([]));
        assert_eq!(
            file(&report, "specs/a.spec.entail")["diagnostics"],
            json!([])
        );
        let b = &file(&report, "specs/b.spec.entail")["diagnostics"];
        assert_eq!(b.as_array().unwrap().len(), 1, "{b}");
        // `L-1` in b, after `é`: byte 51, unit 50; its first use in a.
        assert_eq!((&b[0]["from"], &b[0]["to"]), (&json!(50), &json!(53)));
        let related = &b[0]["related"][0];
        assert_eq!(related["path"], "specs/a.spec.entail");
        assert_eq!((&related["from"], &related["to"]), (&json!(45), &json!(48)));
        // The module is the path under `ontology/`, dots for folders, and
        // `subject Lamp` links to `Lamp` after `Größe`: byte 18, unit 16.
        let links = &file(&report, "specs/a.spec.entail")["links"];
        let import =
            json!({"from": 7, "to": 19, "path": "ontology/hvac/devices.onto.entail", "target": 0});
        let lamp = json!({"from": 28, "to": 32, "path": "ontology/hvac/devices.onto.entail", "target": 16});
        assert_eq!(links[0], import);
        assert_eq!(links[1], lamp);
    }

    #[test]
    fn reports_products_that_name_what_the_ontology_lacks() {
        let onto = "object Lamp {\n  const market = EU | US\n  has bulb?: Bulb\n}\nobject Bulb {\n  on press()\n}\n";
        let toml = "[project]\nbase_iri = \"https://example.com/l#\"\n\n[products]\nok = [\"Bulb\", \"Lamp.market = EU\"]\nbad = [\"Shade\", \"Lamp.market = FR\"]\n";
        let report = run(&[("entail.toml", toml), ("ontology/lamp.onto.entail", onto)]);
        let found = &file(&report, "entail.toml")["diagnostics"];
        let spans: Vec<(&Value, &Value)> = found
            .as_array()
            .unwrap()
            .iter()
            .map(|d| (&d["from"], &d["to"]))
            .collect();
        // `"Shade"` and `"Lamp.market = FR"` on the last line, quotes
        // included, as toml spans a string.
        let line = toml.rfind("bad").unwrap();
        let shade = line + "bad = [".len();
        let fr = shade + "\"Shade\", ".len();
        let expected = [
            (json!(shade), json!(shade + 7)),
            (json!(fr), json!(fr + 18)),
        ];
        let expected: Vec<(&Value, &Value)> = expected.iter().map(|(a, b)| (a, b)).collect();
        assert_eq!(spans, expected, "{found}");
        assert!(
            found[1]["message"].as_str().unwrap().contains("`FR`"),
            "{found}"
        );
    }

    #[test]
    fn an_entail_toml_with_problems_of_its_own_is_all_reported() {
        let toml = "[products]\nbad = [\"Lamp.market =\"]\n";
        let report = run(&[("entail.toml", toml), ("specs/a.spec.entail", "subject")]);
        let found = &file(&report, "entail.toml")["diagnostics"];
        let entry = toml.find('"').unwrap();
        let expected = json!([{
            "from": entry,
            "to": entry + "\"Lamp.market =\"".len(),
            "message": "`Lamp.market =` is neither a component nor a pin",
            "label": "write a pin as `Owner.group = Value`, as in `\"Thermostat.market = EU\"`",
            "related": [],
        }]);
        assert_eq!(found, &expected);
        // As in the CLI, nothing else is checked until it is fixed.
        assert_eq!(
            file(&report, "specs/a.spec.entail")["diagnostics"],
            json!([])
        );
    }

    /// Each message reported in `path`, with the text under its span.
    fn messages<'a>(report: &'a Value, path: &str, text: &'a str) -> Vec<(&'a str, &'a str)> {
        let found = file(report, path)["diagnostics"].as_array().unwrap();
        found
            .iter()
            .map(|d| {
                let span = d["from"].as_u64().unwrap() as usize..d["to"].as_u64().unwrap() as usize;
                (d["message"].as_str().unwrap(), &text[span])
            })
            .collect()
    }

    #[test]
    fn a_file_is_named_as_the_cli_names_it() {
        let lamp = "object Lamp {\n  on press()\n}\n";
        let report = run(&[
            ("ontology/hvac-fan.onto.entail", lamp),
            ("specs/lamp.onto.entail", "object Fan {\n  on spin()\n}\n"),
            ("specs/old.entail", "subject Lamp\n"),
            ("specs/notes.txt", "subject Lamp\n"),
            ("specs/a.spec.entail", "subject Lamp\n"),
        ]);
        // No import can name it, and the checker still reads it, so a spec
        // that names its object without an import hears where it is.
        let [(unnamed, "")] = messages(&report, "ontology/hvac-fan.onto.entail", lamp)[..] else {
            panic!("{report}");
        };
        assert_eq!(unnamed, "no import can name `hvac-fan.onto.entail`");
        let [(outside, "")] = messages(&report, "specs/lamp.onto.entail", "")[..] else {
            panic!("{report}");
        };
        assert_eq!(
            outside,
            "`lamp.onto.entail` is not in an ontology folder, so no import can name it"
        );
        let [(unknown, "")] = messages(&report, "specs/old.entail", "")[..] else {
            panic!("{report}");
        };
        assert_eq!(
            unknown,
            "`old.entail` does not say whether it holds definitions or requirements"
        );
        // The CLI never finds a file that does not end in `.entail`.
        assert_eq!(file(&report, "specs/notes.txt")["diagnostics"], json!([]));
        let spec = messages(&report, "specs/a.spec.entail", "subject Lamp\n");
        assert_eq!(spec.len(), 1, "{report}");
        assert_eq!(spec[0].1, "Lamp");
    }

    #[test]
    fn an_entail_toml_that_cannot_be_read_or_moves_a_folder_is_reported_alone() {
        let spec = ("specs/a.spec.entail", "subject");
        for (toml, at) in [
            ("[products\n", ""),
            ("[products]\nfull = \"Display\"\n", "\"Display\""),
            ("[paths]\nspecs = 3\n", "3"),
        ] {
            let report = run(&[("entail.toml", toml), spec]);
            let found = messages(&report, "entail.toml", toml);
            let [(message, text)] = found[..] else {
                panic!("{toml:?}: {report}");
            };
            assert!(
                message.starts_with("`entail.toml` cannot be read: "),
                "{message}"
            );
            assert!(!message.contains('\n'), "{message:?}");
            assert_eq!(text, at, "{toml:?}");
            assert_eq!(
                file(&report, "specs/a.spec.entail")["diagnostics"],
                json!([])
            );
        }
        let toml = "[paths]\nspecs = [\"specs\"]\nontology = [\"ontology\", \"shared\"]\n";
        let report = run(&[("entail.toml", toml), spec]);
        let found = messages(&report, "entail.toml", toml);
        assert_eq!(
            found,
            [(
                "this editor keeps the default folders, so `ontology` must list only `ontology`",
                "[\"ontology\", \"shared\"]"
            )]
        );
        assert_eq!(
            file(&report, "specs/a.spec.entail")["diagnostics"],
            json!([])
        );
        let both = "[paths]\nspecs = [\"requirements\"]\nontology = []\n";
        let report = run(&[("entail.toml", both), spec]);
        let texts: Vec<&str> = messages(&report, "entail.toml", both)
            .iter()
            .map(|m| m.1)
            .collect();
        assert_eq!(texts, ["[\"requirements\"]", "[]"]);
    }

    #[test]
    fn every_example_checks_clean_in_its_default_folders() {
        let examples = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples");
        for example in std::fs::read_dir(examples).unwrap() {
            let dir = example.unwrap().path();
            let mut files = Vec::new();
            let mut stack = vec![dir.clone()];
            while let Some(at) = stack.pop() {
                for entry in std::fs::read_dir(at).unwrap() {
                    let path = entry.unwrap().path();
                    if path.is_dir() {
                        stack.push(path);
                        continue;
                    }
                    let name = path
                        .strip_prefix(&dir)
                        .unwrap()
                        .to_str()
                        .unwrap()
                        .to_string();
                    files.push((name, std::fs::read_to_string(&path).unwrap()));
                }
            }
            // The editor assumes the default folders, and reports an
            // `entail.toml` that lists others, so this also checks that no
            // example does.
            let files: Vec<(&str, &str)> = files
                .iter()
                .map(|(p, t)| (p.as_str(), t.as_str()))
                .collect();
            let report = run(&files);
            let checked = report["files"].as_array().unwrap();
            assert_eq!(checked.len(), files.len());
            for entry in checked {
                assert_eq!(entry["diagnostics"], json!([]), "{}", dir.display());
            }
            let links = checked.iter().map(|f| f["links"].as_array().unwrap().len());
            assert!(links.sum::<usize>() > 0, "{}", dir.display());
        }
    }

    #[test]
    fn the_exports_check_the_input_buffer_into_the_output() {
        let json =
            json!({"files": [{"path": "specs/a.spec.entail", "text": "subject"}]}).to_string();
        let buffer = entail_input(json.len());
        // SAFETY: `entail_input` returned a buffer of exactly this length,
        // and nothing else holds it until the next call.
        unsafe { std::ptr::copy_nonoverlapping(json.as_ptr(), buffer, json.len()) };
        let len = entail_check();
        // SAFETY: the output holds `len` bytes until the next check.
        let out = unsafe { std::slice::from_raw_parts(entail_output(), len) };
        let report: Value = serde_json::from_slice(out).unwrap();
        let diagnostics = report["files"][0]["diagnostics"].as_array().unwrap();
        assert!(!diagnostics.is_empty(), "{report}");
        assert_eq!(report["files"][0]["path"], "specs/a.spec.entail");
    }

    #[test]
    fn input_that_is_not_a_project_reports_no_files() {
        assert_eq!(report("{"), r#"{"files":[]}"#);
    }
}
