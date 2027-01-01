//! `entail verify` and `entail diagram` as a WebAssembly module, for the
//! playground. It reads no files and runs no z3 of its own: the page passes
//! a whole project as JSON, and the module asks the page's z3 each question
//! through one imported function, [`solve`], which blocks until z3 answers.
//!
//! The page calls [`entail_input`] for a buffer of the input's length,
//! writes the UTF-8 JSON into it, calls [`entail_verify`](fn@entail_verify) or
//! [`entail_diagram`](fn@entail_diagram), which returns the output's length, and reads that
//! many bytes from [`entail_output`].
//! While it runs, each [`solve`] writes z3's output into the buffer
//! [`entail_answer`] gives and returns its length. The page checks the
//! project with `apps/web` first and verifies or draws only one with no
//! problems, as the CLI does, so this module checks nothing itself.
//!
//! Its only `unsafe` is the `#[unsafe(no_mangle)]` that exports each
//! function by name and the `unsafe extern` block that imports [`solve`].
//! A project here keeps the default folders, as in `apps/web`, and its
//! `entail.toml` is read only for `[products]`.

use std::collections::BTreeMap;
use std::fmt::Display;
use std::sync::Mutex;

use entail_verify::project::{Outcome, Product, Severity, Verified};
use entail_verify::{Answer, Solver};
use serde::{Deserialize, Serialize};
use toml::Spanned;

#[link(wasm_import_module = "entail")]
unsafe extern "C" {
    /// Gives the page's z3 the `len` bytes of UTF-8 at `input`, which
    /// [`entail_z3::input`] wrote, waits for its answer, writes z3's output
    /// into the buffer [`entail_answer`] returns, and returns its length.
    safe fn solve(input: *const u8, len: usize) -> usize;
}

/// The input the page wrote, read by the next [`entail_verify`](fn@entail_verify) or
/// [`entail_diagram`](fn@entail_diagram).
static INPUT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// The output of the last [`entail_verify`](fn@entail_verify) or [`entail_diagram`](fn@entail_diagram).
static OUTPUT: Mutex<String> = Mutex::new(String::new());

/// z3's output for the last [`solve`].
static ANSWER: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// A buffer of `len` bytes for the page to write the project into.
#[unsafe(no_mangle)]
pub extern "C" fn entail_input(len: usize) -> *mut u8 {
    buffer(&INPUT, len)
}

/// A buffer of `len` bytes for the page to write z3's output into, during
/// a [`solve`].
#[unsafe(no_mangle)]
pub extern "C" fn entail_answer(len: usize) -> *mut u8 {
    buffer(&ANSWER, len)
}

/// Verifies the project in the input buffer and returns the report's
/// length in bytes.
#[unsafe(no_mangle)]
pub extern "C" fn entail_verify() -> usize {
    let input = INPUT.lock().unwrap();
    let report = report(&String::from_utf8_lossy(&input), &mut Page);
    let mut output = OUTPUT.lock().unwrap();
    *output = report;
    output.len()
}

/// Draws the diagrams of the project in the input buffer and returns
/// their JSON's length in bytes.
#[unsafe(no_mangle)]
pub extern "C" fn entail_diagram() -> usize {
    let input = INPUT.lock().unwrap();
    let drawn = drawing(&String::from_utf8_lossy(&input), &mut Page);
    let mut output = OUTPUT.lock().unwrap();
    *output = drawn;
    output.len()
}

/// The output of the last [`entail_verify`](fn@entail_verify) or [`entail_diagram`](fn@entail_diagram).
#[unsafe(no_mangle)]
pub extern "C" fn entail_output() -> *const u8 {
    OUTPUT.lock().unwrap().as_ptr()
}

/// `shared`, emptied and grown to `len` bytes, for the page to write into.
fn buffer(shared: &Mutex<Vec<u8>>, len: usize) -> *mut u8 {
    let mut bytes = shared.lock().unwrap();
    bytes.clear();
    bytes.resize(len, 0);
    bytes.as_mut_ptr()
}

/// The page's z3, which [`solve`] reaches.
struct Page;

impl Solver for Page {
    type Error = String;

    fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, String> {
        let input = entail_z3::input(script, constants);
        let len = solve(input.as_ptr(), input.len());
        let answer = ANSWER.lock().unwrap();
        let output = String::from_utf8_lossy(&answer[..len]);
        entail_z3::answer(&output, constants).ok_or_else(|| {
            let first = output.lines().next().unwrap_or("no output");
            format!(
                "z3 gave no answer: {first}; entail wrote the script, so this is a bug in entail \
                 or the playground's z3"
            )
        })
    }
}

/// The project the page sends.
#[derive(Deserialize)]
struct Request {
    /// Every file, by its path from the project's folder, as
    /// `specs/door.spec.entail`.
    files: Vec<FileIn>,
    /// The most instances of each kind a check covers, as `--slots`.
    slots: usize,
    /// For [`entail_diagram`](fn@entail_diagram), whether to ask z3 for the moves, as
    /// `entail diagram --solve`.
    #[serde(default)]
    solve: bool,
}

/// One file of the project.
#[derive(Deserialize)]
struct FileIn {
    path: String,
    text: String,
}

/// The `[products]` table, all the playground reads of `entail.toml`.
#[derive(Deserialize, Default)]
struct Settings {
    #[serde(default)]
    products: BTreeMap<String, Vec<Spanned<String>>>,
}

/// What [`report`] returns: what `entail verify --format json` prints, with
/// UTF-16 offsets as `apps/web` gives them, and each product's summary
/// line; or, when verification fails, why.
#[derive(Serialize, Debug, PartialEq, Default)]
struct Report {
    slots: Vec<(String, usize)>,
    products: Vec<ProductOut>,
    files: Vec<FileOut>,
    error: Option<String>,
}

/// One product checked.
#[derive(Serialize, Debug, PartialEq)]
struct ProductOut {
    name: Option<String>,
    /// `none`, `found`, `unknown`, or `empty`, as the CLI's JSON says.
    conflict: &'static str,
    /// The line `entail verify` prints for it.
    summary: String,
}

/// One file's findings, sorted by where they start.
#[derive(Serialize, Debug, PartialEq)]
struct FileOut {
    path: String,
    findings: Vec<FindingOut>,
}

/// A finding at a requirement, with the places that explain it.
#[derive(Serialize, Debug, PartialEq)]
struct FindingOut {
    from: usize,
    to: usize,
    /// `error` or `warning`.
    severity: &'static str,
    message: String,
    label: String,
    notes: Vec<String>,
    related: Vec<RelatedOut>,
}

/// A place in any file that explains a finding.
#[derive(Serialize, Debug, PartialEq)]
struct RelatedOut {
    path: String,
    from: usize,
    to: usize,
    label: String,
}

/// The report for `json`, a [`Request`], asking `solver`.
fn report<S: Solver>(json: &str, solver: &mut S) -> String
where
    S::Error: Display,
{
    let report = match serde_json::from_str::<Request>(json) {
        Ok(request) => verify(request, solver),
        Err(error) => Report {
            error: Some(format!("not a project: {error}")),
            ..Report::default()
        },
    };
    serde_json::to_string(&report).unwrap()
}

/// Verifies the project `request` holds, as `entail verify` verifies a
/// whole project.
fn verify<S: Solver>(mut request: Request, solver: &mut S) -> Report
where
    S::Error: Display,
{
    let (files, listed) = project(&mut request.files);
    let texts: Vec<&str> = files.iter().map(|f| f.text.as_str()).collect();
    match entail_verify::project::verify(&texts, &listed, request.slots, solver) {
        Ok(verified) => shaped(&verified, &files),
        Err(error) => Report {
            error: Some(error),
            ..Report::default()
        },
    }
}

/// The entail files of `files`, sorted by path, as the checker saw them
/// and the CLI passes them, and the products its `entail.toml` lists.
fn project(files: &mut [FileIn]) -> (Vec<&FileIn>, Vec<Product>) {
    files.sort_by(|a, b| a.path.cmp(&b.path));
    let toml = files.iter().find(|f| f.path == "entail.toml");
    let settings: Settings = toml
        .and_then(|f| toml::from_str(&f.text).ok())
        .unwrap_or_default();
    let entail = files
        .iter()
        .filter(|f| f.path.ends_with(".onto.entail") || f.path.ends_with(".spec.entail"));
    (entail.collect(), products(&settings))
}

/// What [`drawing`] returns: each diagram `entail diagram` writes, by its
/// file name, or, when drawing fails, why.
#[derive(Serialize, Debug, PartialEq, Default)]
struct Drawing {
    diagrams: Vec<DiagramOut>,
    error: Option<String>,
}

/// One diagram, as D2 text.
#[derive(Serialize, Debug, PartialEq)]
struct DiagramOut {
    /// Its file name, as `Thermostat.states.d2`.
    name: String,
    text: String,
}

/// The diagrams of `json`, a [`Request`], asking `solver` for the moves
/// when it says to.
fn drawing<S: Solver>(json: &str, solver: &mut S) -> String
where
    S::Error: Display,
{
    let drawing = match serde_json::from_str::<Request>(json) {
        Ok(mut request) => {
            let (files, listed) = project(&mut request.files);
            let texts: Vec<&str> = files.iter().map(|f| f.text.as_str()).collect();
            let solve = request.solve.then_some((solver, request.slots));
            match entail_diagram::project::diagrams(&texts, &listed, solve) {
                Ok(drawn) => Drawing {
                    diagrams: drawn
                        .into_iter()
                        .map(|(name, text)| DiagramOut { name, text })
                        .collect(),
                    error: None,
                },
                Err(error) => Drawing {
                    error: Some(error),
                    ..Drawing::default()
                },
            }
        }
        Err(error) => Drawing {
            error: Some(format!("not a project: {error}")),
            ..Drawing::default()
        },
    };
    serde_json::to_string(&drawing).unwrap()
}

/// Every product `settings` lists, sorted by name, entries or none.
fn products(settings: &Settings) -> Vec<Product> {
    let entries: Vec<entail_check::Entry> = settings
        .products
        .iter()
        .flat_map(|(product, entries)| {
            entries.iter().map(|entry| entail_check::Entry {
                product,
                text: entry.get_ref(),
                span: entry.span(),
            })
        })
        .collect();
    // A project with problems in `entail.toml` never gets here.
    let (listed, pinned, _) = entail_check::product_entries(&entries);
    let each = settings.products.keys().map(|name| Product {
        name: name.clone(),
        components: listed
            .iter()
            .filter(|l| l.product == name)
            .map(|l| l.component.to_string())
            .collect(),
        pins: pinned
            .iter()
            .filter(|p| p.product == name)
            .map(|p| {
                (
                    p.owner.to_string(),
                    p.group.to_string(),
                    p.value.to_string(),
                )
            })
            .collect(),
    });
    each.collect()
}

/// `verified`, found in `files`, as the page reads it.
fn shaped(verified: &Verified, files: &[&FileIn]) -> Report {
    let mut out: Vec<FileOut> = Vec::new();
    for finding in &verified.findings {
        let file = files[finding.file];
        if out.last().is_none_or(|f| f.path != file.path) {
            out.push(FileOut {
                path: file.path.clone(),
                findings: Vec::new(),
            });
        }
        let diagnostic = &finding.diagnostic;
        let related = diagnostic.related.iter().map(|r| {
            let at = files[r.source];
            RelatedOut {
                path: at.path.clone(),
                from: utf16(&at.text, r.span.start),
                to: utf16(&at.text, r.span.end),
                label: r.label.clone(),
            }
        });
        let shaped = FindingOut {
            from: utf16(&file.text, diagnostic.span.start),
            to: utf16(&file.text, diagnostic.span.end),
            severity: match finding.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            },
            message: diagnostic.message.clone(),
            label: diagnostic.label.clone(),
            notes: finding.notes.clone(),
            related: related.collect(),
        };
        out.last_mut().unwrap().findings.push(shaped);
    }
    let products = verified.products.iter().map(|p| ProductOut {
        name: p.name.clone(),
        conflict: match p.outcome {
            Outcome::Clear => "none",
            Outcome::Conflict => "found",
            Outcome::Unknown => "unknown",
            Outcome::Empty => "empty",
        },
        summary: p.summary(),
    });
    Report {
        slots: verified.slots.clone(),
        products: products.collect(),
        files: out,
        error: None,
    }
}

/// Byte `offset` of `text` in UTF-16 code units.
fn utf16(text: &str, offset: usize) -> usize {
    text[..offset].encode_utf16().count()
}

#[cfg(test)]
mod tests {
    use super::*;
    use entail_z3::Z3;
    use serde_json::{Value, json};
    use std::io::Write;
    use std::process::{Command, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};

    /// Whether [`solve`] answers as a broken z3 would.
    static BROKEN: AtomicBool = AtomicBool::new(false);

    /// The page's import, for tests: it runs the real `z3 -in` on the
    /// input, as the playground's z3 worker runs z3's WebAssembly build.
    #[unsafe(no_mangle)]
    extern "C" fn solve(input: *const u8, len: usize) -> usize {
        // SAFETY: `Page` passes its input's pointer and length.
        let input = unsafe { std::slice::from_raw_parts(input, len) };
        let mut z3 = Command::new("z3")
            .arg("-in")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        z3.stdin.take().unwrap().write_all(input).unwrap();
        let mut out = z3.wait_with_output().unwrap().stdout;
        if BROKEN.load(Ordering::SeqCst) {
            out = b"(error \"line 1\")\n".to_vec();
        }
        let buffer = entail_answer(out.len());
        // SAFETY: `entail_answer` returned a buffer of exactly this length.
        unsafe { std::ptr::copy_nonoverlapping(out.as_ptr(), buffer, out.len()) };
        out.len()
    }

    /// The report for `json`, through the module's exports, as the page
    /// gets it.
    fn exported(json: &str) -> Value {
        exported_by(json, entail_verify, false)
    }

    /// The output of `export` for `json`, through the module's buffers,
    /// with [`solve`] answering as a broken z3 would when `broken`.
    fn exported_by(json: &str, export: extern "C" fn() -> usize, broken: bool) -> Value {
        // Tests run in parallel, and the buffers and [`BROKEN`] are shared.
        static EXPORTING: Mutex<()> = Mutex::new(());
        let _one = EXPORTING.lock().unwrap_or_else(|e| e.into_inner());
        BROKEN.store(broken, Ordering::SeqCst);
        let buffer = entail_input(json.len());
        // SAFETY: `entail_input` returned a buffer of exactly this length.
        unsafe { std::ptr::copy_nonoverlapping(json.as_ptr(), buffer, json.len()) };
        let len = export();
        BROKEN.store(false, Ordering::SeqCst);
        // SAFETY: the output stays in the module until the next call.
        let out = unsafe { std::slice::from_raw_parts(entail_output(), len) };
        serde_json::from_slice(out).unwrap()
    }

    fn run(
        files: &[(&str, &str)],
        slots: usize,
        solver: &mut impl Solver<Error: Display>,
    ) -> Value {
        let files: Vec<Value> = files
            .iter()
            .map(|(path, text)| json!({"path": path, "text": text}))
            .collect();
        let report = report(
            &json!({ "files": files, "slots": slots }).to_string(),
            solver,
        );
        serde_json::from_str(&report).unwrap()
    }

    /// A solver that gives the same answer, or error, to every script.
    struct Fixed(Result<Answer, &'static str>);

    impl Solver for Fixed {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            self.0.clone()
        }
    }

    // `ö`, `ß`, and `é` take two bytes each and one UTF-16 unit.
    const LAMP: &str = "// Größe\nobject Lamp {\n  power = On | Off\n  const market = EU | US\n  \
                        on press()\n  has bulb?: Bulb\n}\nobject Bulb {}\n";
    const A: &str = "subject Lamp\n// é\n\
                     requirement L-1 { while the Lamp is Off when press the Lamp shall be On }\n";
    const B: &str = "subject Lamp\nrequirement L-2 { while the Lamp is Off when press the Lamp shall be Off }\n";
    const TOML: &str = "[products]\nfull = [\"Bulb\"]\nbasic = []\neu = [\"Lamp.market = EU\"]\n";

    #[test]
    fn verifies_files_sorted_by_path_with_utf16_offsets_and_every_product() {
        // Sent out of order, with a file that is not entail's.
        let files = [
            ("specs/b.spec.entail", B),
            ("README.md", "not verified"),
            ("entail.toml", TOML),
            ("ontology/lamp.onto.entail", LAMP),
            ("specs/a.spec.entail", A),
        ];
        let files: Vec<Value> = files
            .iter()
            .map(|(path, text)| json!({"path": path, "text": text}))
            .collect();
        let request = json!({ "files": files, "slots": 3 }).to_string();
        let report = exported(&request);
        // `L-1` starts at byte 31 of a, after `é`: unit 30. `L-2` is at 25
        // in b, which has no wide characters.
        let finding = json!({
            "from": 30, "to": 33, "severity": "error",
            "message": "`L-1` and `L-2` conflict on `Lamp.press`",
            "label": "change one of these, or add an invariant that rules out this state, so \
                      that the system can answer `Lamp.press`",
            "notes": ["from the state where Lamp is Off", "in products `basic`, `eu`, `full`"],
            "related": [{"path": "specs/b.spec.entail", "from": 25, "to": 28,
                         "label": "conflicts with it"}],
        });
        let product = |name: &str| {
            json!({"name": name, "conflict": "found",
                   "summary": format!("product `{name}`: a conflict")})
        };
        let expected = json!({
            "slots": [],
            "products": [product("basic"), product("eu"), product("full")],
            "files": [{"path": "specs/a.spec.entail", "findings": [finding]}],
            "error": null,
        });
        assert_eq!(report, expected);
        // Output that is no answer stops verification, and says why.
        let report = exported_by(&request, entail_verify, true);
        let why = "cannot verify: z3 gave no answer: (error \"line 1\"); entail wrote the script, \
                   so this is a bug in entail or the playground's z3";
        assert_eq!(report["error"], why);
    }

    #[test]
    fn gives_each_product_its_own_components_and_pins() {
        let conflicts = |product: &Value| product["conflict"].as_str().unwrap().to_string();
        // Only a product with the bulb has the conflict.
        let bulb = "subject Lamp\nobject Bulb\n\
                    requirement X-1 { where Bulb when press the Lamp shall be On }\n\
                    requirement X-2 { where Bulb when press the Lamp shall be Off }\n";
        let toml = "[products]\nfull = [\"Bulb\"]\nbasic = []\n";
        let files = [
            ("entail.toml", toml),
            ("ontology/lamp.onto.entail", LAMP),
            ("specs/a.spec.entail", bulb),
        ];
        let report = run(&files, 1, &mut Z3::on_path());
        let products = report["products"].as_array().unwrap();
        let found: Vec<String> = products.iter().map(conflicts).collect();
        assert_eq!(found, ["empty", "found"], "{report}");
        // Only a product pinned to the US has it.
        let us = "subject Lamp\n\
                  requirement X-3 { where the Lamp is US when press the Lamp shall be On }\n\
                  requirement X-4 { where the Lamp is US when press the Lamp shall be Off }\n";
        let toml = "[products]\neu = [\"Lamp.market = EU\"]\nus = [\"Lamp.market = US\"]\n";
        let files = [
            ("entail.toml", toml),
            ("ontology/lamp.onto.entail", LAMP),
            ("specs/a.spec.entail", us),
        ];
        let report = run(&files, 1, &mut Z3::on_path());
        let products = report["products"].as_array().unwrap();
        let found: Vec<String> = products.iter().map(conflicts).collect();
        assert_eq!(found, ["empty", "found"], "{report}");
    }

    #[test]
    fn reports_what_the_solver_cannot_decide_or_do() {
        let onto = "object Box { has items: Item[] }\nobject Item {\n  on poke()\n  x()\n}\n";
        let spec = "subject Item\nrequirement A { when poke the Item shall x }\n\
                    requirement B { when poke the Item shall x }";
        let files = [
            ("ontology/box.onto.entail", onto),
            ("specs/a.spec.entail", spec),
        ];
        let report = run(&files, 2, &mut Fixed(Ok(Answer::Unknown)));
        assert_eq!(report["slots"], json!([["Item", 2]]));
        assert_eq!(
            report["products"],
            json!([{"name": null, "conflict": "unknown",
                    "summary": "the product with every component: no conflict found, but none proven"}])
        );
        // Both of the file's findings, under its one entry.
        let entries = report["files"].as_array().unwrap();
        assert_eq!(entries.len(), 1, "{report}");
        let messages: Vec<&Value> = entries[0]["findings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| &f["message"])
            .collect();
        assert_eq!(
            messages,
            [&json!("`A` may never apply"), &json!("`B` may never apply")]
        );
        assert_eq!(entries[0]["findings"][0]["severity"], "warning");
        let report = run(&files, 2, &mut Fixed(Err("z3 stopped")));
        let failed =
            json!({"slots": [], "products": [], "files": [], "error": "cannot verify: z3 stopped"});
        assert_eq!(report, failed);
        let report: Value = serde_json::from_str(&super::report("[]", &mut Z3::on_path())).unwrap();
        assert!(
            report["error"]
                .as_str()
                .unwrap()
                .starts_with("not a project: "),
            "{report}"
        );
    }

    #[test]
    fn draws_each_diagram_and_with_solve_each_products_moves() {
        let files = [
            ("specs/a.spec.entail", A),
            ("README.md", "not drawn"),
            ("entail.toml", TOML),
            ("ontology/lamp.onto.entail", LAMP),
        ];
        let files: Vec<Value> = files
            .iter()
            .map(|(path, text)| json!({"path": path, "text": text}))
            .collect();
        let names = |drawing: &Value| -> Vec<String> {
            let each = drawing["diagrams"].as_array().unwrap().iter();
            each.map(|d| d["name"].as_str().unwrap().to_string())
                .collect()
        };
        let request = json!({ "files": files, "slots": 1 }).to_string();
        let drawing = exported_by(&request, entail_diagram, false);
        assert_eq!(drawing["error"], Value::Null);
        assert_eq!(names(&drawing), ["ontology.d2", "Lamp.states.d2"]);
        let states = drawing["diagrams"][1]["text"].as_str().unwrap();
        assert!(states.contains("\"Off\" -> \"On\""), "{states}");
        let request = json!({ "files": files, "slots": 1, "solve": true }).to_string();
        let drawing = exported_by(&request, entail_diagram, false);
        assert_eq!(
            names(&drawing),
            [
                "ontology.d2",
                "Lamp.states.d2",
                "Lamp.basic.steps.d2",
                "Lamp.eu.steps.d2",
                "Lamp.full.steps.d2",
            ]
        );
        // z3 finds `press` can turn the lamp on.
        let steps = drawing["diagrams"][2]["text"].as_str().unwrap();
        assert!(
            steps.contains("\"Off\" -> \"On\": \"press (L-1)\""),
            "{steps}"
        );
    }

    #[test]
    fn says_why_it_cannot_draw() {
        let files = [
            json!({"path": "ontology/lamp.onto.entail", "text": LAMP}),
            json!({"path": "specs/a.spec.entail", "text": A}),
        ];
        let request = json!({ "files": files, "slots": 1, "solve": true }).to_string();
        let drawing: Value =
            serde_json::from_str(&drawing(&request, &mut Fixed(Err("z3 stopped")))).unwrap();
        assert_eq!(
            drawing,
            json!({"diagrams": [], "error": "cannot draw: z3 stopped"})
        );
        let drawing: Value =
            serde_json::from_str(&super::drawing("[]", &mut Z3::on_path())).unwrap();
        assert!(
            drawing["error"]
                .as_str()
                .unwrap()
                .starts_with("not a project: "),
            "{drawing}"
        );
    }
}
