//! The `entail` command-line tool.

// clap turns doc comments into `--help` text, so every command and argument
// must have one. `cargo clippy -- -Dwarnings` fails on a missing doc comment.
#![warn(clippy::missing_docs_in_private_items)]

mod config;
mod diagram;
mod load;
mod lsp;
mod verify;

use std::collections::BTreeMap;
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ariadne::{Color, Config, IndexType, Label, Report, ReportKind};
use clap::{Parser, Subcommand, ValueEnum};
use entail_check::{Link, Role, Source};
use entail_dsl::{Diagnostic, Span};
use entail_verify::Solver;
use serde::Serialize;
use verify::{Severity, Verified};

use load::{File, Group, Listed, Open};

/// Specify, validate, and record project specifications.
#[derive(Parser)]
#[command(name = "entail", version)]
struct Cli {
    /// The subcommand to run.
    #[command(subcommand)]
    command: Command,
}

/// The `entail` subcommands.
#[derive(Subcommand)]
enum Command {
    /// Parse and check spec and ontology files, printing every problem found.
    ///
    /// Without files, checks every file in the project: the folders listed
    /// in `entail.toml`, which is looked for in the current directory and
    /// then in each parent. With files, checks those and reports only on
    /// them, after loading every module they import. Each file belongs to
    /// the project whose `entail.toml` is nearest above it; its modules
    /// resolve against that project's ontology folders or, in no project,
    /// the file's own folder.
    Check {
        /// How to print the problems.
        #[arg(long, value_enum, default_value_t = Format::Human)]
        format: Format,
        /// Files to check, each ending in `.onto.entail` or `.spec.entail`.
        files: Vec<PathBuf>,
    },
    /// Look for conflicts between requirements, and for requirements that
    /// can never apply, with the z3 solver.
    ///
    /// Verifies the whole project around the current directory, after
    /// checking it as `entail check` does; it stops if that finds a
    /// problem. Requirements are read one step at a time: a state, one
    /// event, the system's actions, and the next state. A requirement with
    /// no trigger is an invariant, which every state meets, and a state
    /// keeps its value through a step unless a triggered requirement that
    /// applies sets it. In each product `[products]` lists, or in one with
    /// every component, it asks whether some state meets every invariant,
    /// and whether, from every such state, the system can answer each
    /// event; together these prove the requirements can be met however
    /// long a run goes. Any state that meets the invariants counts as one
    /// a run can reach, so every conflict reported is real, and an
    /// invariant that rules out its state fixes it. A requirement can
    /// never apply when, in every product that has it, no step that meets
    /// the others lets it apply. Exits non-zero on a conflict or a
    /// requirement that can never apply. Runs z3 5.5.0: the program
    /// `ENTAIL_Z3` names, else the one a release installs beside entail,
    /// else `z3` on `PATH`.
    Verify {
        /// How to print the results.
        #[arg(long, value_enum, default_value_t = Results::Human)]
        format: Results,
        /// The most seconds z3 may take over one query, after
        /// which its question counts as undecided; 0 means no limit.
        #[arg(long, default_value_t = 60)]
        timeout: u32,
        /// The most instances of each kind, an object a list holds, that
        /// a check covers: every tree up to that many is checked.
        #[arg(long, default_value_t = 3, value_parser = clap::value_parser!(u16).range(1..))]
        slots: u16,
    },
    /// Write D2 diagrams of the project around the current directory.
    ///
    /// Checks the project as `entail check` does first, and stops if that
    /// finds a problem. Writes `ontology.d2`, a class diagram of its
    /// objects, enums, and unions, and for each subject whose states a
    /// requirement names, `<Subject>.states.d2`: a box for each state
    /// group, with a transition labelled with its trigger, guards, and
    /// requirement for each value a requirement moves it from and to, and
    /// a note of the invariants about the subject. A value with no
    /// transition out keeps its value through every step. Each arrow shows
    /// what one requirement allows, whatever the others say.
    ///
    /// With `--solve`, also writes `<Subject>.<product>.steps.d2` for each
    /// product `[products]` lists, or with none listed `<Subject>.steps.d2`
    /// for the product with every optional component, for each subject the
    /// product has, drawn by the z3 solver with the product's components
    /// and pins: an arrow for
    /// each move some step can make while every requirement holds, with a
    /// line for each event that can start it and the requirements that set
    /// the state in such a step, and a faded value for each one no state
    /// that meets the invariants holds. It runs z3 as `entail verify` does.
    /// Prints each file's path. Render them with D2, as in `d2
    /// diagrams/ontology.d2`.
    Diagram {
        /// The folder to write the diagrams into, created if needed.
        #[arg(long, default_value = "diagrams")]
        out: PathBuf,
        /// Also draw the moves the z3 solver finds possible.
        #[arg(long)]
        solve: bool,
        /// With `--solve`, the most seconds z3 may take over one query,
        /// after which the move counts as undecided; 0 means no limit.
        #[arg(long, default_value_t = 60)]
        timeout: u32,
        /// With `--solve`, the most instances of each kind, an object a
        /// list holds, that a move may involve.
        #[arg(long, default_value_t = 3, value_parser = clap::value_parser!(u16).range(1..))]
        slots: u16,
    },
    /// Run a language server on standard input and output, for editors.
    ///
    /// It shows each problem `entail check` finds as the author types, in
    /// every file of the project around each open file, and goes from a
    /// name to where it is defined. Open files are read from the editor,
    /// so unsaved changes count. A file in no project is checked with the
    /// modules it imports, as `entail check` checks a named file.
    Lsp,
}

/// The ways `entail check` can print its results.
#[derive(Clone, Copy, ValueEnum)]
enum Format {
    /// A readable report on standard error, with the source of each problem.
    Human,
    /// One JSON document on standard output, `{"files": [...]}`, with an
    /// entry for each file reported on, sorted by path: its `path`, and its
    /// `diagnostics` or a read `error`. A diagnostic has a `message`, a
    /// `label`, a byte `span`, its `line`, `column`, `end_line`, and
    /// `end_column`, and `related`, a list of other places that explain it,
    /// such as where an ID was first used. Each related place has its own
    /// `path`, `label`, `span`, and line and column fields. Lines and
    /// columns count from 1, columns in characters, and only `\n` ends a
    /// line. `end_column` is just past the span's last character. When an
    /// `entail.toml` has a problem, it is the entry for every file in its
    /// project.
    Json,
}

/// The ways `entail verify` can print its results. Each prints what
/// [`Format`] does for `entail check` when the project fails the check.
#[derive(Clone, Copy, ValueEnum)]
enum Results {
    /// A readable report on standard error, with the source of each finding.
    Human,
    /// One JSON document on standard output, `{"slots", "products",
    /// "files"}`. `slots` gives the most instances of each kind each check
    /// covers. Each product has its `name` (null for the one with every
    /// optional component), its sorted `components`, its `pins` from
    /// `Owner.group` to value, and `conflict`: `"none"`, `"found"`,
    /// `"unknown"` when none was found but none proven, or `"empty"` when
    /// it has no requirement to check. `files` has an entry for each file
    /// with findings, sorted by path: its `path` and its `findings`. A
    /// finding has the fields of `entail check`'s diagnostics, plus
    /// `severity`, `"error"` or `"warning"`, and `notes`, such as the state
    /// a conflict starts from. If the project fails `entail check`, this
    /// prints the check's JSON document instead.
    Json,
}

/// The JSON output of `entail verify --format json`.
#[derive(Serialize)]
struct JsonVerified {
    /// The most instances of each kind that each check covers, by kind.
    slots: BTreeMap<String, usize>,
    /// Each product checked, in order.
    products: Vec<JsonProduct>,
    /// Each file with a finding, sorted by path.
    files: Vec<JsonFindings>,
}

/// One product in [`JsonVerified`].
#[derive(Serialize)]
struct JsonProduct {
    /// Its name in `[products]`, or null for the one with every component.
    name: Option<String>,
    /// Its components, sorted.
    components: Vec<String>,
    /// The value it pins each `const` group to, by `Owner.group`.
    pins: BTreeMap<String, String>,
    /// `"none"`, `"found"`, `"unknown"` when none was found but none
    /// proven either, or `"empty"` when it has no
    /// requirement to check.
    conflict: &'static str,
}

/// One file's findings in [`JsonVerified`].
#[derive(Serialize)]
struct JsonFindings {
    /// The file's path.
    path: String,
    /// Its findings, in source order.
    findings: Vec<JsonFinding>,
}

/// A finding: a diagnostic, how bad it is, and its notes.
#[derive(Serialize)]
struct JsonFinding {
    /// `"error"` or `"warning"`.
    severity: &'static str,
    /// The diagnostic, as `entail check` prints one.
    #[serde(flatten)]
    diagnostic: JsonDiagnostic,
    /// More to say, such as a conflict's events and products.
    notes: Vec<String>,
}

/// The JSON output of `entail check --format json`.
#[derive(Serialize)]
struct JsonReport {
    /// One entry per file reported on, sorted by path.
    files: Vec<JsonFile>,
}

/// One file's entry in [`JsonReport`].
#[derive(Serialize)]
struct JsonFile {
    /// The path as given on the command line, or from the current directory
    /// for a file found in the project.
    path: String,
    /// The file's problems, or why it could not be read.
    #[serde(flatten)]
    outcome: JsonOutcome,
}

/// What checking one file found.
#[derive(Serialize)]
#[serde(rename_all = "lowercase")]
enum JsonOutcome {
    /// Every problem in the file, which is empty when it has none.
    Diagnostics(Vec<JsonDiagnostic>),
    /// Why the file could not be read.
    Error(String),
}

/// A diagnostic with the line and column of each end of its span.
#[derive(Serialize)]
struct JsonDiagnostic {
    /// The message, label, and byte span.
    #[serde(flatten)]
    diagnostic: Diagnostic,
    /// Where the span starts and ends.
    #[serde(flatten)]
    place: Place,
    /// Other places that explain the problem, which may be in other files.
    related: Vec<JsonRelated>,
}

/// A related label, with its file and the line and column of its span.
#[derive(Serialize)]
struct JsonRelated {
    /// The file the span is in.
    path: String,
    /// What to show at the span.
    label: String,
    /// Byte offsets into that file.
    span: Span,
    /// Where the span starts and ends.
    #[serde(flatten)]
    place: Place,
}

/// The line and column of each end of a span.
#[derive(Serialize)]
struct Place {
    /// The line the span starts on.
    line: usize,
    /// The column the span starts at.
    column: usize,
    /// The line the span ends on.
    end_line: usize,
    /// The column just after the span's last character.
    end_column: usize,
}

/// What `entail check` found, before it is printed.
struct Found {
    /// Every file read, including modules that are not reported on.
    files: Vec<File>,
    /// One entry per file reported on.
    entries: Vec<Entry>,
}

/// One file reported on.
struct Entry {
    /// The path to show.
    path: String,
    /// What checking it found.
    outcome: Outcome,
}

/// What checking one file found.
enum Outcome {
    /// The file's diagnostics and links, whose related labels' and links'
    /// `source` is an index into [`Found::files`], like `file`.
    Checked {
        /// The file, as an index into [`Found::files`].
        file: usize,
        /// The file's problems.
        diagnostics: Vec<Diagnostic>,
        /// Where each name in the file is defined, for the language server.
        links: Vec<Link>,
    },
    /// Why the file could not be read.
    Unreadable(String),
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Check { files, format } => {
            let cwd = match std::env::current_dir() {
                Ok(cwd) => cwd,
                Err(error) => {
                    eprintln!("error: cannot read the current directory: {error}");
                    return ExitCode::FAILURE;
                }
            };
            let mut stdout = std::io::BufWriter::new(std::io::stdout().lock());
            let stderr = std::io::stderr();
            // Colour only a terminal.
            let color = stderr.is_terminal();
            check(&cwd, &files, format, &mut stdout, &mut stderr.lock(), color)
        }
        Command::Verify {
            format,
            timeout,
            slots,
        } => {
            let cwd = match std::env::current_dir() {
                Ok(cwd) => cwd,
                Err(error) => {
                    eprintln!("error: cannot read the current directory: {error}");
                    return ExitCode::FAILURE;
                }
            };
            // Through symlinks, such as the one a release puts on `PATH`.
            let exe = std::env::current_exe().and_then(std::fs::canonicalize);
            let mut z3 = entail_z3::Z3::on_path();
            z3.program = solver(std::env::var_os("ENTAIL_Z3"), exe.ok().as_deref());
            z3.timeout_secs = Some(timeout);
            let mut stdout = std::io::BufWriter::new(std::io::stdout().lock());
            let stderr = std::io::stderr();
            let color = stderr.is_terminal();
            let mut err = stderr.lock();
            let mut io = Io {
                out: &mut stdout,
                err: &mut err,
                color,
            };
            // A project that fails `entail check` prints the check's report.
            let format = match format {
                Results::Human => Format::Human,
                Results::Json => Format::Json,
            };
            verify(&cwd, format, usize::from(slots), &mut io, &mut z3)
        }
        Command::Diagram {
            out,
            solve,
            timeout,
            slots,
        } => {
            let cwd = match std::env::current_dir() {
                Ok(cwd) => cwd,
                Err(error) => {
                    eprintln!("error: cannot read the current directory: {error}");
                    return ExitCode::FAILURE;
                }
            };
            let mut stdout = std::io::BufWriter::new(std::io::stdout().lock());
            let stderr = std::io::stderr();
            let color = stderr.is_terminal();
            let mut io = Io {
                out: &mut stdout,
                err: &mut stderr.lock(),
                color,
            };
            // Making it runs nothing, so it is made even when unused.
            let exe = std::env::current_exe().and_then(std::fs::canonicalize);
            let mut z3 = entail_z3::Z3::on_path();
            z3.program = solver(std::env::var_os("ENTAIL_Z3"), exe.ok().as_deref());
            z3.timeout_secs = Some(timeout);
            let solve = solve.then_some((&mut z3, usize::from(slots)));
            diagram(&cwd, &out, solve, &mut io)
        }
        Command::Lsp => {
            let (connection, threads) = lsp_server::Connection::stdio();
            let served = lsp::serve(&connection);
            // Dropped first, so the writer thread sees the channel close.
            drop(connection);
            let joined = threads.join().map_err(lsp::Failure::from);
            match served.and(joined) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("error: {error}");
                    ExitCode::FAILURE
                }
            }
        }
    }
}

/// The z3 program `entail verify` runs: `env`, the value of `ENTAIL_Z3`,
/// unless it is unset or empty; else the z3 a release installs beside the
/// binary `exe`, as `libexec/entail/z3` next to its `bin` folder; else
/// `z3`, found on `PATH`. The bundled z3 comes before `PATH` so that a z3
/// other than 5.5.0, such as Homebrew's, cannot take its place.
fn solver(env: Option<std::ffi::OsString>, exe: Option<&Path>) -> PathBuf {
    if let Some(program) = env.filter(|program| !program.is_empty()) {
        return PathBuf::from(program);
    }
    let prefix = exe.and_then(Path::parent).and_then(Path::parent);
    match prefix.map(|prefix| prefix.join("libexec/entail/z3")) {
        Some(bundled) if bundled.is_file() => bundled,
        _ => PathBuf::from("z3"),
    }
}

/// Where a command writes: JSON to `out`, the human report and errors to
/// `err`, in colour if `color`.
struct Io<'a, O, E> {
    /// Standard output.
    out: &'a mut O,
    /// Standard error.
    err: &'a mut E,
    /// Whether to colour the human report.
    color: bool,
}

/// Verifies the project around `cwd` with `solver`, printing in
/// `format`. Checks it first, and prints the check's report instead if it
/// finds a problem. Fails on a check problem, on what
/// [`Verified::failed`] says, or when the solver cannot be run.
fn verify<S: Solver>(
    cwd: &Path,
    format: Format,
    slots: usize,
    io: &mut Io<impl Write, impl Write>,
    solver: &mut S,
) -> ExitCode
where
    S::Error: std::fmt::Display,
{
    let Some((project, found)) = checked_project(cwd, "verify", "verifying", format, io) else {
        return ExitCode::FAILURE;
    };
    let verified = match verify::verify(&found.files, &project, slots, solver) {
        Ok(verified) => verified,
        Err(problem) => {
            let _ = writeln!(io.err, "error: {problem}");
            return ExitCode::FAILURE;
        }
    };
    match format {
        Format::Human => print_verified(&found.files, &verified, io.err, io.color),
        Format::Json => {
            let report = json_verified(&found.files, &verified);
            if let Err(error) = write_json(io.out, &report) {
                let _ = writeln!(io.err, "error: cannot write the report: {error}");
                return ExitCode::FAILURE;
            }
        }
    }
    if verified.failed() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// The settings of the project around `cwd` and every file it checked, if
/// it passes `entail check`. Otherwise writes why to `io`, as `command`
/// would before `doing`, and the check's report in `format`.
fn checked_project(
    cwd: &Path,
    command: &str,
    doing: &str,
    format: Format,
    io: &mut Io<impl Write, impl Write>,
) -> Option<(config::Project, Found)> {
    let Some(toml) = config::find(cwd) else {
        let _ = writeln!(
            io.err,
            "error: there is no `{}` in {} or its parents; `entail {command}` checks a whole \
             project",
            config::FILE_NAME,
            cwd.display()
        );
        return None;
    };
    let found = match gather(cwd, &[], &Open::new()) {
        Ok(found) => found,
        Err(problem) => {
            let _ = writeln!(io.err, "error: {problem}");
            return None;
        }
    };
    if has_problems(&found) {
        report_found(&found, format, io.out, io.err, io.color);
        let _ = writeln!(io.err, "error: fix these problems before {doing}");
        return None;
    }
    // Checking read and parsed it already, so this fails only if it
    // changed since.
    let read = std::fs::read_to_string(&toml).map_err(|e| e.to_string());
    let dir = toml.parent().unwrap_or(cwd);
    let parsed = read.and_then(|text| {
        config::parse(dir, &text).map_err(|_| "it changed while being read".to_string())
    });
    match parsed {
        Ok(project) => Some((project, found)),
        Err(problem) => {
            let _ = writeln!(
                io.err,
                "error: cannot read {}: {problem}",
                load::shown(cwd, &toml)
            );
            None
        }
    }
}

/// Writes the D2 diagrams of the project around `cwd` into `out`, a folder
/// it creates if needed, and each file's path on a line of `io.out`; with
/// `solve`, also those a solver draws, with up to that many instances of
/// each kind.
/// Checks the project first, and prints the check's report instead if it
/// finds a problem.
fn diagram<S: Solver>(
    cwd: &Path,
    out: &Path,
    solve: Option<(&mut S, usize)>,
    io: &mut Io<impl Write, impl Write>,
) -> ExitCode
where
    S::Error: std::fmt::Display,
{
    let Some((project, found)) = checked_project(cwd, "diagram", "drawing", Format::Human, io)
    else {
        return ExitCode::FAILURE;
    };
    let drawn = match diagram::diagrams(&found.files, &project, solve) {
        Ok(drawn) => drawn,
        Err(problem) => {
            let _ = writeln!(io.err, "error: {problem}");
            return ExitCode::FAILURE;
        }
    };
    let folder = cwd.join(out);
    if let Err(error) = std::fs::create_dir_all(&folder) {
        let _ = writeln!(io.err, "error: cannot create {}: {error}", out.display());
        return ExitCode::FAILURE;
    }
    for (name, text) in drawn {
        let path = out.join(name);
        if let Err(error) = std::fs::write(cwd.join(&path), text) {
            let _ = writeln!(io.err, "error: cannot write {}: {error}", path.display());
            return ExitCode::FAILURE;
        }
        let _ = writeln!(io.out, "{}", path.display());
    }
    ExitCode::SUCCESS
}

/// Writes each finding of `verified` to `err` with its source, in colour
/// if `color`, and then a line on each product checked.
fn print_verified(files: &[File], verified: &Verified, err: &mut impl Write, color: bool) {
    let mut sources = ariadne::sources(files.iter().map(|f| (f.path.clone(), f.text.clone())));
    for finding in &verified.findings {
        let kind = match finding.severity {
            Severity::Error => ReportKind::Error,
            Severity::Warning => ReportKind::Warning,
        };
        let diagnostic = &finding.diagnostic;
        write_report(files, finding.file, diagnostic, kind, &finding.notes, color)
            .write(&mut sources, &mut *err)
            .ok();
    }
    for product in &verified.products {
        let name = match &product.name {
            Some(name) => format!("product `{name}`"),
            None => "the product with every component".to_string(),
        };
        // What its proof covers: every tree up to the bound, of the kinds
        // it can hold.
        let kinds: Vec<String> = product
            .slots
            .iter()
            .map(|(kind, n)| format!("{n} `{kind}`"))
            .collect();
        let bound = if kinds.is_empty() {
            String::new()
        } else {
            let kinds = kinds.join(" and ");
            format!(" with up to {kinds} instances")
        };
        let found = match product.outcome {
            verify::Outcome::Clear => &format!("no conflict, for runs of any length{bound}"),
            verify::Outcome::Conflict => "a conflict",
            verify::Outcome::Unknown => "no conflict found, but none proven",
            verify::Outcome::Empty => {
                let _ = writeln!(err, "{name}: no requirement to check");
                continue;
            }
        };
        let _ = writeln!(err, "{name}: {found}");
    }
}

/// The report of `diagnostic` in `file`, as `kind`, with `notes`.
fn write_report<'a>(
    files: &'a [File],
    file: usize,
    diagnostic: &'a Diagnostic,
    kind: ReportKind<'a>,
    notes: &[String],
    color: bool,
) -> Report<'a, (String, Span)> {
    let config = Config::new()
        .with_index_type(IndexType::Byte)
        .with_color(color);
    // ariadne starts a new group, headed by the wrong line, for a label
    // above the one before it, so order labels by place.
    let order = |span: &Span| i32::try_from(span.start).unwrap_or(i32::MAX);
    let path = &files[file].path;
    let related = diagnostic.related.iter().map(|r| {
        // ariadne heads a report with the file of its first label, so
        // labels in other files come after this file's.
        let at = if r.source == file {
            order(&r.span)
        } else {
            i32::MAX
        };
        Label::new((files[r.source].path.clone(), r.span.clone()))
            .with_message(&r.label)
            .with_color(Color::Blue)
            .with_order(at)
    });
    let mut report = Report::build(kind, (path.clone(), diagnostic.span.clone()))
        .with_config(config)
        .with_message(&diagnostic.message)
        .with_label(
            Label::new((path.clone(), diagnostic.span.clone()))
                .with_message(&diagnostic.label)
                .with_color(Color::Red)
                .with_order(order(&diagnostic.span)),
        )
        .with_labels(related);
    for note in notes {
        report = report.with_note(note);
    }
    report.finish()
}

/// Checks `files`, relative to `cwd`, or the project around `cwd` when there
/// are none, printing problems in `format`. JSON goes to `out`; the human
/// report, in colour if `color`, and errors go to `err`. Fails if any file
/// reported on has a problem or cannot be read.
fn check(
    cwd: &Path,
    files: &[PathBuf],
    format: Format,
    out: &mut impl Write,
    err: &mut impl Write,
    color: bool,
) -> ExitCode {
    let found = match gather(cwd, files, &Open::new()) {
        Ok(found) => found,
        Err(problem) => {
            let _ = writeln!(err, "error: {problem}");
            return ExitCode::FAILURE;
        }
    };
    report_found(&found, format, out, err, color)
}

/// Whether any file reported on in `found` has a problem or cannot be read.
fn has_problems(found: &Found) -> bool {
    found.entries.iter().any(|entry| match &entry.outcome {
        Outcome::Checked { diagnostics, .. } => !diagnostics.is_empty(),
        Outcome::Unreadable(_) => true,
    })
}

/// Prints what checking found in `format`, as [`check`] does, and fails if
/// there is any problem.
fn report_found(
    found: &Found,
    format: Format,
    out: &mut impl Write,
    err: &mut impl Write,
    color: bool,
) -> ExitCode {
    let failed = has_problems(found);
    match format {
        Format::Human => print_human(found, err, color),
        Format::Json => {
            if let Err(error) = write_json(out, &json_report(found)) {
                // Such as a broken pipe when the reader, like `head`, exits early.
                let _ = writeln!(err, "error: cannot write the report: {error}");
                return ExitCode::FAILURE;
            }
        }
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// Where a file's imports resolve.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Home {
    /// The project of this `entail.toml`.
    Project(PathBuf),
    /// This folder, for a file in no project.
    Folder(PathBuf),
}

/// Reads and checks the files to report on: `files`, or with none, every
/// file in the project around `cwd`. Each named file belongs to the project
/// whose `entail.toml` is nearest above it, or to its own folder. A file
/// `open` holds is read from there. Fails when there is nothing to check.
fn gather(cwd: &Path, files: &[PathBuf], open: &Open) -> Result<Found, String> {
    let mut found = Found {
        files: Vec::new(),
        entries: Vec::new(),
    };
    let shown = |path: &Path| load::shown(cwd, path);
    // Each home with its named files, or `None` to check all its files.
    let mut homes: BTreeMap<Home, Option<Vec<(String, PathBuf)>>> = BTreeMap::new();
    if files.is_empty() {
        let Some(toml) = config::find(cwd) else {
            return Err(format!(
                "there is no `{}` in {} or its parents; name the files to check",
                config::FILE_NAME,
                cwd.display()
            ));
        };
        homes.insert(Home::Project(toml), None);
    }
    for file in files {
        let path = cwd.join(file);
        let folder = path.parent().unwrap_or(cwd);
        let folder = folder
            .canonicalize()
            .unwrap_or_else(|_| folder.to_path_buf());
        let home = config::find(&folder).map_or(Home::Folder(folder), Home::Project);
        let named = homes.entry(home).or_insert_with(|| Some(Vec::new()));
        named
            .get_or_insert_default()
            .push((file.display().to_string(), path));
    }
    for (home, named) in homes {
        let group = match home {
            Home::Folder(folder) => Group {
                roots: Vec::from([folder]),
                given: named.unwrap_or_default(),
                products: None,
            },
            Home::Project(toml) => {
                let path = shown(&toml);
                let text = std::fs::read_to_string(&toml)
                    .map_err(|error| format!("cannot read {path}: {error}"))?;
                let project = match config::parse(toml.parent().unwrap_or(cwd), &text) {
                    Ok(project) => project,
                    Err(mut diagnostics) => {
                        let file = found.files.len();
                        for related in diagnostics.iter_mut().flat_map(|d| &mut d.related) {
                            related.source = file;
                        }
                        found.files.push(File {
                            path: path.clone(),
                            real: toml.clone(),
                            text,
                            role: None,
                            module: None,
                            unnamed: None,
                        });
                        let links = Vec::new();
                        let outcome = Outcome::Checked {
                            file,
                            diagnostics,
                            links,
                        };
                        found.entries.push(Entry { path, outcome });
                        continue;
                    }
                };
                // Named files load only what they import, which may not
                // define every component a product lists.
                let products = (named.is_none() && !project.products.is_empty()).then(|| Listed {
                    path: path.clone(),
                    real: toml.clone(),
                    text: text.clone(),
                    products: project.products,
                });
                let given = match named {
                    Some(named) => named,
                    None => {
                        let roots = [project.specs, project.ontology.clone()].concat();
                        let (paths, unreadable) = load::discover(&roots);
                        if paths.is_empty() && unreadable.is_empty() {
                            return Err(format!(
                                "there are no `.entail` files in the folders {path} lists"
                            ));
                        }
                        for (folder, error) in unreadable {
                            let outcome = Outcome::Unreadable(error);
                            found.entries.push(Entry {
                                path: shown(&folder),
                                outcome,
                            });
                        }
                        paths.into_iter().map(|p| (shown(&p), p)).collect()
                    }
                };
                Group {
                    roots: project.ontology,
                    given,
                    products,
                }
            }
        };
        let mut group = group;
        // Sorted, so the order files are named in cannot change which
        // spelling of a file named twice is shown.
        group.given.sort();
        check_group(&group, cwd, open, &mut found);
    }
    found.entries.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(found)
}

/// Loads and checks one group, adding an entry for each file reported on.
fn check_group(group: &Group, cwd: &Path, open: &Open, found: &mut Found) {
    let loaded = load::load(group, cwd, open, &mut found.files);
    for (path, error) in loaded.unreadable {
        let outcome = Outcome::Unreadable(error);
        found.entries.push(Entry { path, outcome });
    }
    for file in loaded.unknown {
        let path = found.files[file].path.clone();
        let (message, label) = load::unknown_role(&path);
        let diagnostics = Vec::from([Diagnostic {
            message,
            label,
            span: 0..0,
            related: Vec::new(),
        }]);
        let links = Vec::new();
        let outcome = Outcome::Checked {
            file,
            diagnostics,
            links,
        };
        found.entries.push(Entry { path, outcome });
    }
    let mut sources: Vec<Source> = loaded
        .members
        .iter()
        .map(|&i| {
            let file = &found.files[i];
            Source {
                module: file.module.as_deref(),
                text: &file.text,
                role: file.role.unwrap_or(Role::Spec),
                reported: false,
            }
        })
        .collect();
    for &member in &loaded.reported {
        sources[member].reported = true;
    }
    let mut checked = entail_check::check_project(&sources);
    let listed = group.products.as_ref();
    let products = listed.map(|listed| product_problems(&sources, &listed.products));
    for member in loaded.reported {
        let mut diagnostics = std::mem::take(&mut checked.diagnostics[member]);
        let mut links = std::mem::take(&mut checked.links[member]);
        let file = loaded.members[member];
        diagnostics.splice(0..0, found.files[file].unnamed.clone());
        for related in diagnostics.iter_mut().flat_map(|d| &mut d.related) {
            related.source = loaded.members[related.source];
        }
        for link in &mut links {
            link.source = loaded.members[link.source];
        }
        let path = found.files[file].path.clone();
        let outcome = Outcome::Checked {
            file,
            diagnostics,
            links,
        };
        found.entries.push(Entry { path, outcome });
    }
    if let (Some(listed), Some(diagnostics)) = (listed, products) {
        let file = found.files.len();
        found.files.push(File {
            path: listed.path.clone(),
            real: listed.real.clone(),
            text: listed.text.clone(),
            role: None,
            module: None,
            unnamed: None,
        });
        let path = listed.path.clone();
        let links = Vec::new();
        let outcome = Outcome::Checked {
            file,
            diagnostics,
            links,
        };
        found.entries.push(Entry { path, outcome });
    }
}

/// A diagnostic for each component a product lists that the project does not
/// define as a component, and each pin of what is not a `const` group's value.
fn product_problems(sources: &[Source], products: &[config::Product]) -> Vec<Diagnostic> {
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

/// Writes every entry to `err`, with each problem's source, in colour if
/// `color`.
fn print_human(found: &Found, err: &mut impl Write, color: bool) {
    let mut sources = ariadne::sources(
        found
            .files
            .iter()
            .map(|file| (file.path.clone(), file.text.clone())),
    );
    for entry in &found.entries {
        let (file, diagnostics) = match &entry.outcome {
            Outcome::Checked {
                file, diagnostics, ..
            } => (*file, diagnostics),
            Outcome::Unreadable(error) => {
                let _ = writeln!(err, "error: cannot read {}: {error}", entry.path);
                continue;
            }
        };
        for diagnostic in diagnostics {
            write_report(
                &found.files,
                file,
                diagnostic,
                ReportKind::Error,
                &[],
                color,
            )
            // Like `eprintln!`, carry on if standard error is gone.
            .write(&mut sources, &mut *err)
            .ok();
        }
    }
}

/// The JSON report of every entry.
fn json_report(found: &Found) -> JsonReport {
    let files = found.entries.iter().map(|entry| JsonFile {
        path: entry.path.clone(),
        outcome: match &entry.outcome {
            Outcome::Checked {
                file, diagnostics, ..
            } => {
                let located = diagnostics.iter().map(|d| located(&found.files, *file, d));
                JsonOutcome::Diagnostics(located.collect())
            }
            Outcome::Unreadable(error) => JsonOutcome::Error(error.clone()),
        },
    });
    JsonReport {
        files: files.collect(),
    }
}

/// `diagnostic`, in `file`, with the line and column of each span.
fn located(files: &[File], file: usize, diagnostic: &Diagnostic) -> JsonDiagnostic {
    JsonDiagnostic {
        diagnostic: diagnostic.clone(),
        place: place(&files[file].text, &diagnostic.span),
        related: diagnostic
            .related
            .iter()
            .map(|r| JsonRelated {
                path: files[r.source].path.clone(),
                label: r.label.clone(),
                span: r.span.clone(),
                place: place(&files[r.source].text, &r.span),
            })
            .collect(),
    }
}

/// The JSON report of `verified`, whose findings are in `files`.
fn json_verified(files: &[File], verified: &Verified) -> JsonVerified {
    let mut by_path: BTreeMap<String, Vec<JsonFinding>> = BTreeMap::new();
    for finding in &verified.findings {
        let path = files[finding.file].path.clone();
        by_path.entry(path).or_default().push(JsonFinding {
            severity: match finding.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            },
            diagnostic: located(files, finding.file, &finding.diagnostic),
            notes: finding.notes.clone(),
        });
    }
    let products = verified.products.iter().map(|p| JsonProduct {
        name: p.name.clone(),
        components: p.components.iter().cloned().collect(),
        pins: p.pins.clone(),
        conflict: match p.outcome {
            verify::Outcome::Clear => "none",
            verify::Outcome::Conflict => "found",
            verify::Outcome::Unknown => "unknown",
            verify::Outcome::Empty => "empty",
        },
    });
    JsonVerified {
        slots: verified.slots.iter().cloned().collect(),
        products: products.collect(),
        files: by_path
            .into_iter()
            .map(|(path, findings)| JsonFindings { path, findings })
            .collect(),
    }
}

/// Writes `report` to `out` as pretty JSON with a final newline, and flushes.
fn write_json(out: &mut impl Write, report: &impl Serialize) -> std::io::Result<()> {
    serde_json::to_writer_pretty(&mut *out, report)?;
    writeln!(out)?;
    out.flush()
}

/// The line and column of both ends of `span` in `src`.
fn place(src: &str, span: &Span) -> Place {
    let (line, column) = position(src, span.start);
    let (end_line, end_column) = position(src, span.end);
    Place {
        line,
        column,
        end_line,
        end_column,
    }
}

/// The line and column of byte `offset` in `src`, both counted from 1. The
/// column counts characters, not bytes. Only `\n` ends a line.
fn position(src: &str, offset: usize) -> (usize, usize) {
    let before = &src[..offset];
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let line = before.matches('\n').count() + 1;
    let column = before[line_start..].chars().count() + 1;
    (line, column)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// Writes `files`, as `(path, text)`, under a fresh folder in the temp
    /// directory, and returns the folder's canonical path.
    pub(crate) fn tree(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("entail-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (path, text) in files {
            let path = dir.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir.canonicalize().unwrap()
    }

    #[test]
    fn verify_runs_the_bundled_z3_unless_entail_z3_names_one() {
        let release = tree("release", &[("libexec/entail/z3", "")]);
        let exe = release.join("bin/entail");
        let bundled = release.join("libexec/entail/z3");
        let set = Some(std::ffi::OsString::from("/opt/z3"));
        assert_eq!(solver(set, Some(&exe)), PathBuf::from("/opt/z3"));
        // An empty `ENTAIL_Z3` counts as unset.
        let empty = Some(std::ffi::OsString::new());
        assert_eq!(solver(empty, Some(&exe)), bundled);
        assert_eq!(solver(None, Some(&exe)), bundled);
        // A build from source has no z3 beside it, and a folder named z3
        // is not the program.
        let built = release.join("target/release/entail");
        assert_eq!(solver(None, Some(&built)), PathBuf::from("z3"));
        std::fs::create_dir_all(release.join("target/libexec/entail/z3")).unwrap();
        assert_eq!(solver(None, Some(&built)), PathBuf::from("z3"));
        assert_eq!(solver(None, Some(Path::new("/"))), PathBuf::from("z3"));
        assert_eq!(solver(None, None), PathBuf::from("z3"));
    }

    const TOML: (&str, &str) = (
        "entail.toml",
        "[project]\nbase_iri = \"https://example.com/t#\"\n",
    );

    /// Runs `entail check` in `cwd` on `files`, returning its human report.
    fn human(cwd: &Path, files: &[&str]) -> (ExitCode, String) {
        let files: Vec<PathBuf> = files.iter().map(PathBuf::from).collect();
        let mut err = Vec::new();
        let code = check(cwd, &files, Format::Human, &mut Vec::new(), &mut err, false);
        (code, String::from_utf8(err).unwrap())
    }

    /// Runs `entail check --format json` in `cwd` on `files`.
    fn json(cwd: &Path, files: &[&str]) -> (ExitCode, serde_json::Value) {
        let files: Vec<PathBuf> = files.iter().map(PathBuf::from).collect();
        let mut out = Vec::new();
        let code = check(cwd, &files, Format::Json, &mut out, &mut Vec::new(), false);
        let json = if out.is_empty() {
            serde_json::Value::Null
        } else {
            serde_json::from_slice(&out).unwrap()
        };
        (code, json)
    }

    /// Each file's path with the messages of its diagnostics, or its error.
    fn summary(json: &serde_json::Value) -> Vec<(String, Vec<String>)> {
        let entries = json["files"].as_array().unwrap();
        entries
            .iter()
            .map(|f| {
                let messages = match f.get("diagnostics") {
                    Some(d) => d
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|d| d["message"].to_string())
                        .collect(),
                    None => Vec::from([format!("error: {}", f["error"].as_str().unwrap())]),
                };
                (f["path"].as_str().unwrap().to_string(), messages)
            })
            .collect()
    }

    fn entry(path: &str, messages: &[&str]) -> (String, Vec<String>) {
        let quoted = messages.iter().map(|m| serde_json::json!(m).to_string());
        (path.to_string(), quoted.collect())
    }

    /// Runs `entail verify` in `cwd` with `solver` and `format`, returning
    /// its standard output and error.
    fn verified<S: Solver>(cwd: &Path, format: Format, solver: &mut S) -> (ExitCode, String, String)
    where
        S::Error: std::fmt::Display,
    {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut io = Io {
            out: &mut out,
            err: &mut err,
            color: false,
        };
        let code = verify(cwd, format, 3, &mut io, solver);
        let text = |bytes| String::from_utf8(bytes).unwrap();
        (code, text(out), text(err))
    }

    /// A project with one ontology file and a spec holding `reqs`.
    fn verify_tree(name: &str, toml: &str, reqs: &str) -> PathBuf {
        let spec = format!("import t\nsubject T\n{reqs}");
        tree(
            name,
            &[
                ("entail.toml", &format!("{}{toml}", TOML.1)),
                (
                    "ontology/t.onto.entail",
                    "object T {\n  mode = On | Off\n  on e()\n  on f()\n  x()\n  has d?: D\n}\nobject D {}",
                ),
                ("specs/a.spec.entail", &spec),
            ],
        )
    }

    /// A solver that fails every check.
    struct Broken;

    impl Solver for Broken {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<entail_verify::Answer, &'static str> {
            Err("no z3")
        }
    }

    #[test]
    fn verify_reports_conflicts_and_a_line_per_product() {
        let reqs = "requirement A { when e the T shall x }\nrequirement B { the T shall not x }";
        let dir = verify_tree("verify-human", "", reqs);
        let mut z3 = entail_z3::Z3::on_path();
        let (code, out, err) = verified(&dir.join("specs"), Format::Human, &mut z3);
        assert_eq!((code, out.as_str()), (ExitCode::FAILURE, ""));
        assert!(
            err.contains("Error: `A` and `B` conflict on `T.e`"),
            "{err}"
        );
        assert!(err.contains("Note 1: from any state"), "{err}");
        assert!(err.contains("Note 2: in every product"), "{err}");
        let last = err.lines().last().unwrap();
        assert_eq!(last, "the product with every component: a conflict");
        // Without `B`, it passes, and a listed product is named.
        let toml = "[products]\nbasic = []\n";
        let dir = verify_tree(
            "verify-clean",
            toml,
            "requirement A { when e the T shall x }",
        );
        let (code, _, err) = verified(&dir, Format::Human, &mut z3);
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(
            err,
            "product `basic`: no conflict, for runs of any length\n"
        );
    }

    #[test]
    fn verify_prints_one_json_document() {
        let reqs = "requirement A { when e the T shall x }\nrequirement B { the T shall not x }\n\
                    requirement C { while T is On when f the T shall be Off }\n\
                    invariant G { the T shall be Off }";
        let dir = verify_tree("verify-json", "", reqs);
        let (code, out, err) = verified(&dir, Format::Json, &mut entail_z3::Z3::on_path());
        assert_eq!((code, err.as_str()), (ExitCode::FAILURE, ""));
        let json: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(
            json["products"],
            serde_json::json!([
                {"name": null, "components": ["D"], "pins": {}, "conflict": "found"}
            ])
        );
        let file = &json["files"][0];
        assert_eq!(file["path"], "specs/a.spec.entail");
        let findings = file["findings"].as_array().unwrap();
        let kinds: Vec<(&str, &str)> = findings
            .iter()
            .map(|f| {
                (
                    f["severity"].as_str().unwrap(),
                    f["message"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(
            kinds,
            [
                ("error", "`A` and `B` conflict on `T.e`"),
                ("error", "`C` can never apply"),
            ]
        );
        let conflict = &findings[0];
        assert_eq!(
            (conflict["line"].clone(), conflict["column"].clone()),
            (3.into(), 13.into())
        );
        assert_eq!(conflict["related"][0]["path"], "specs/a.spec.entail");
        assert_eq!(conflict["related"][0]["line"], 4);
        assert_eq!(
            conflict["notes"],
            serde_json::json!(["from the state where T is Off", "in every product"])
        );
        assert_eq!(json.as_object().unwrap().len(), 3);
        assert_eq!(json["slots"], serde_json::json!({}));
        // A warning alone does not fail, and a product with nothing to
        // check asks nothing of the solver.
        let toml = "[products]\nbasic = []\n";
        let dir = verify_tree(
            "verify-warn",
            toml,
            "requirement C { where D when e the T shall x }",
        );
        let (code, out, _) = verified(&dir, Format::Json, &mut Broken);
        assert_eq!(code, ExitCode::SUCCESS);
        let json: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(json["products"][0]["conflict"], "empty");
        let warning = &json["files"][0]["findings"][0];
        assert_eq!(
            (warning["severity"].as_str(), warning["message"].as_str()),
            (Some("warning"), Some("`C` is in no product"))
        );
        let (_, _, err) = verified(&dir, Format::Human, &mut Broken);
        let last = err.lines().last().unwrap();
        assert_eq!(last, "product `basic`: no requirement to check");
    }

    #[test]
    fn diagram_draws_each_listed_product_s_steps_apart() {
        let dir = tree(
            "diagram-products",
            &[
                (
                    "entail.toml",
                    &format!(
                        "{}[products]\nus = [\"T.market = US\"]\neu-d = [\"D\", \
                         \"T.market = EU\"]\n",
                        TOML.1
                    ),
                ),
                (
                    "ontology/t.onto.entail",
                    "object T {\n  mode = On | Off\n  const market = EU | US\n  on e()\n  \
                     on f()\n  on g()\n  has d?: D\n}\n\
                     object D {\n  glow = Dim | Bright\n  on h()\n  has items: I[]\n}\n\
                     object I {\n  lit = Lit | Dark\n  on k()\n}",
                ),
                (
                    "specs/d.spec.entail",
                    "import t\nsubject D\nrequirement E { when h the D shall be Bright }",
                ),
                (
                    "specs/i.spec.entail",
                    "import t\nsubject I\nrequirement G { when k the I shall be Lit }",
                ),
                (
                    "specs/a.spec.entail",
                    "import t\nsubject T\nobject D\n\
                     requirement A { when e the T shall be Off }\n\
                     requirement B { where D when f the T shall be On }\n\
                     requirement C { where T is EU when g the T shall be On }",
                ),
            ],
        );
        let mut z3 = entail_z3::Z3::on_path();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut io = Io {
            out: &mut out,
            err: &mut err,
            color: false,
        };
        let code = diagram(&dir, Path::new("d"), Some((&mut z3, 2)), &mut io);
        let (out, err) = (
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        );
        assert_eq!((code, err.as_str()), (ExitCode::SUCCESS, ""));
        // Each product in turn, sorted by name, with only the subjects it
        // has: `us` lacks `D`, and so the `I`s that `D` holds.
        let written: Vec<&str> = out.lines().filter(|l| l.contains(".steps.")).collect();
        assert_eq!(
            written,
            [
                "d/D.eu-d.steps.d2",
                "d/I.eu-d.steps.d2",
                "d/T.eu-d.steps.d2",
                "d/T.us.steps.d2",
            ]
        );
        let read = |name: &str| std::fs::read_to_string(dir.join("d").join(name)).unwrap();
        // Only `eu-d` has `D` and starts in `EU`, so only it turns `T` On.
        let us = read("T.us.steps.d2");
        assert!(us.contains("  \"On\" -> \"Off\": \"e (A)\"\n"), "{us}");
        assert!(!us.contains("\"Off\" -> \"On\""), "{us}");
        let eu = read("T.eu-d.steps.d2");
        assert!(
            eu.contains("  \"Off\" -> \"On\": \"f (B)\\ng (C)\"\n"),
            "{eu}"
        );
        let items = read("I.eu-d.steps.d2");
        assert!(
            items.contains("  \"Dark\" -> \"Lit\": \"k (G)\"\n"),
            "{items}"
        );
        assert!(!dir.join("d/D.us.steps.d2").exists());
        assert!(!dir.join("d/I.us.steps.d2").exists());
    }

    #[test]
    fn diagram_writes_the_ontology_and_each_subject_s_states_once_checked() {
        let dir = verify_tree(
            "diagram",
            "",
            "requirement A { when e the T shall be Off }\nrequirement B { when f the T shall x }",
        );
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut io = Io {
            out: &mut out,
            err: &mut err,
            color: false,
        };
        let code = diagram(
            &dir,
            Path::new("drawn/d2"),
            None::<(&mut Broken, usize)>,
            &mut io,
        );
        let (out, err) = (
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        );
        assert_eq!((code, err.as_str()), (ExitCode::SUCCESS, ""));
        assert_eq!(out, "drawn/d2/ontology.d2\ndrawn/d2/T.states.d2\n");
        let ontology = std::fs::read_to_string(dir.join("drawn/d2/ontology.d2")).unwrap();
        assert!(
            ontology.contains("\"T\" <-> \"D\": \"d?\" {class: optional}"),
            "{ontology}"
        );
        let states = std::fs::read_to_string(dir.join("drawn/d2/T.states.d2")).unwrap();
        assert!(
            states.contains("  \"On\" -> \"Off\": \"e\\nA\"\n"),
            "{states}"
        );

        // With z3, only the moves a step can make: `e` turns `T` Off, and
        // nothing turns it On.
        let mut z3 = entail_z3::Z3::on_path();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut io = Io {
            out: &mut out,
            err: &mut err,
            color: false,
        };
        let code = diagram(&dir, Path::new("solved"), Some((&mut z3, 2)), &mut io);
        let (out, err) = (
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        );
        assert_eq!((code, err.as_str()), (ExitCode::SUCCESS, ""));
        assert!(
            out.ends_with("solved/T.states.d2\nsolved/T.steps.d2\n"),
            "{out}"
        );
        let steps = std::fs::read_to_string(dir.join("solved/T.steps.d2")).unwrap();
        assert!(
            steps.contains("  \"On\" -> \"Off\": \"e (A)\"\n"),
            "{steps}"
        );
        assert!(!steps.contains("\"Off\" -> \"On\""), "{steps}");
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut io = Io {
            out: &mut out,
            err: &mut err,
            color: false,
        };
        let code = diagram(&dir, Path::new("broken"), Some((&mut Broken, 2)), &mut io);
        let err = String::from_utf8(err).unwrap();
        assert_eq!(
            (code, err.as_str()),
            (ExitCode::FAILURE, "error: cannot draw: no z3\n")
        );
        assert!(!dir.join("broken").exists());

        let bad = verify_tree("diagram-bad", "", "requirement A { the T shall not q }");
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut io = Io {
            out: &mut out,
            err: &mut err,
            color: false,
        };
        let code = diagram(
            &bad,
            Path::new("drawn"),
            None::<(&mut Broken, usize)>,
            &mut io,
        );
        let err = String::from_utf8(err).unwrap();
        assert_eq!(code, ExitCode::FAILURE);
        assert!(err.contains("`q` is not an action of `T`"), "{err}");
        assert!(
            err.ends_with("error: fix these problems before drawing\n"),
            "{err}"
        );
        assert!(!bad.join("drawn").exists());
    }

    #[test]
    fn verify_checks_first_and_needs_a_project() {
        let dir = verify_tree("verify-bad", "", "requirement A { the T shall not q }");
        for format in [Format::Human, Format::Json] {
            let (code, out, err) = verified(&dir, format, &mut Broken);
            assert_eq!(code, ExitCode::FAILURE);
            assert!(
                err.ends_with("error: fix these problems before verifying\n"),
                "{err}"
            );
            // The check's own report, and nothing from the solver.
            let reported = match format {
                Format::Human => err.contains("`q` is not an action of `T`"),
                Format::Json => out.contains("`q` is not an action of `T`"),
            };
            assert!(reported, "{out}{err}");
        }
        let loose = tree("verify-loose", &[("a.spec.entail", "")]);
        let (code, _, err) = verified(&loose, Format::Human, &mut Broken);
        assert_eq!(code, ExitCode::FAILURE);
        assert!(
            err.contains("`entail verify` checks a whole project"),
            "{err}"
        );
        let empty = tree("verify-empty", &[TOML]);
        let (code, _, err) = verified(&empty, Format::Human, &mut Broken);
        assert_eq!(code, ExitCode::FAILURE);
        assert!(
            err.starts_with("error: there are no `.entail` files"),
            "{err}"
        );
        let dir = verify_tree(
            "verify-broken",
            "",
            "requirement A { when e the T shall x }",
        );
        let (code, _, err) = verified(&dir, Format::Human, &mut Broken);
        assert_eq!(
            (code, err.as_str()),
            (ExitCode::FAILURE, "error: cannot verify: no z3\n")
        );
    }

    #[test]
    fn check_fails_if_any_file_has_a_problem() {
        let dir = tree(
            "fails",
            &[
                ("h.onto.entail", "object H { x() }"),
                (
                    "good.spec.entail",
                    "import h\nsubject H\nrequirement A { the H shall not x }",
                ),
                ("bad.spec.entail", r#"requirement B { the H "x" }"#),
            ],
        );
        let check = |files: &[&str]| human(&dir, files).0;
        assert_eq!(check(&["good.spec.entail"]), ExitCode::SUCCESS);
        assert_eq!(
            check(&["good.spec.entail", "bad.spec.entail"]),
            ExitCode::FAILURE
        );
        assert_eq!(
            check(&["missing.spec.entail", "good.spec.entail"]),
            ExitCode::FAILURE
        );
        // With no project, there is nothing to check without files.
        assert_eq!(check(&[]), ExitCode::FAILURE);
        assert_eq!(
            json(&dir, &[]),
            (ExitCode::FAILURE, serde_json::Value::Null)
        );
    }

    #[test]
    fn json_reports_every_file_with_lines_and_columns() {
        // The error is on line 4, after a multi-byte `é` in the same span.
        let bad_src = "import h\nsubject H\nrequirement A { the H shall not x }\nrequirement B { the H \"é\" }";
        let dir = tree(
            "json",
            &[
                ("h.onto.entail", "object H { x() }"),
                (
                    "good.spec.entail",
                    "import h\nsubject H\nrequirement C { the H shall not x }",
                ),
                ("bad.spec.entail", bad_src),
            ],
        );
        let (code, json) = json(
            &dir,
            &["good.spec.entail", "bad.spec.entail", "no.spec.entail"],
        );
        assert_eq!(code, ExitCode::FAILURE);
        let entries = json["files"].as_array().unwrap();
        let paths: Vec<&str> = entries
            .iter()
            .map(|f| f["path"].as_str().unwrap())
            .collect();
        assert_eq!(
            paths,
            ["bad.spec.entail", "good.spec.entail", "no.spec.entail"]
        );

        assert_eq!(entries[1]["diagnostics"], serde_json::json!([]), "{json}");
        let diagnostics = entries[0]["diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.len(), 1, "{json}");
        let d = &diagnostics[0];
        assert_eq!(d["label"], "expected `shall`");
        assert_eq!(d["span"]["start"], bad_src.find("\"é").unwrap());
        assert_eq!(d["span"]["end"], bad_src.len() - 2);
        // `"é"` is 3 characters but 4 bytes, so a byte column would end at 27.
        let lines_columns = [&d["line"], &d["column"], &d["end_line"], &d["end_column"]];
        assert_eq!(lines_columns, [4, 23, 4, 26]);
        assert_eq!(d["related"], serde_json::json!([]));
        assert!(entries[2]["error"].is_string(), "{json}");
        assert!(entries[2].get("diagnostics").is_none(), "{json}");

        let (code, good) = super::tests::json(&dir, &["good.spec.entail"]);
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(summary(&good), [entry("good.spec.entail", &[])]);

        // A reader that went away fails the run instead of panicking.
        let files = [PathBuf::from("good.spec.entail")];
        assert_eq!(
            check(
                &dir,
                &files,
                Format::Json,
                &mut Closed,
                &mut Vec::new(),
                false
            ),
            ExitCode::FAILURE
        );
    }

    #[test]
    fn checks_the_whole_project_from_any_folder_in_it() {
        let dir = tree(
            "project",
            &[
                TOML,
                (
                    "ontology/devices.onto.entail",
                    "import hvac.sensors\nobject H { x()\ny() }",
                ),
                (
                    "ontology/hvac/sensors.onto.entail",
                    "// sensors\nimport devices",
                ),
                (
                    "specs/a.spec.entail",
                    "import devices\nsubject H\nrequirement A-1 { the H shall not x }",
                ),
                (
                    "specs/b/b.spec.entail",
                    "import devices\nsubject H\nrequirement A-1 { the H shall not y }",
                ),
                ("specs/old.entail", ""),
                (
                    "other/c.spec.entail",
                    "requirement A-1 { the H shall not z }",
                ),
            ],
        );
        let cycle = |a: &str, b: &str| format!("import cycle: `{a}` already depends on `{b}`");
        let expected = [
            entry(
                "ontology/devices.onto.entail",
                &[&cycle("hvac.sensors", "devices")],
            ),
            // The cycle is reported once, at its first file.
            entry("ontology/hvac/sensors.onto.entail", &[]),
            entry("specs/a.spec.entail", &[]),
            entry("specs/b/b.spec.entail", &["duplicate requirement ID `A-1`"]),
            entry(
                "specs/old.entail",
                &["`old.entail` does not say whether it holds definitions or requirements"],
            ),
        ];
        let (code, report) = json(&dir, &[]);
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(summary(&report), expected);
        let related = &report["files"][3]["diagnostics"][0]["related"];
        assert_eq!(
            related,
            &serde_json::json!([{
                "path": "specs/a.spec.entail",
                "label": "first used here",
                "span": {"start": 37, "end": 40},
                "line": 3, "column": 13, "end_line": 3, "end_column": 16,
            }])
        );
        // From a folder inside, paths are shown from there.
        let (_, inner) = json(&dir.join("specs/b"), &[]);
        let paths: Vec<String> = summary(&inner).into_iter().map(|(p, _)| p).collect();
        let expected = [
            "../../ontology/devices.onto.entail",
            "../../ontology/hvac/sensors.onto.entail",
            "../a.spec.entail",
            "../old.entail",
            "b.spec.entail",
        ];
        assert_eq!(paths, expected);
    }

    #[test]
    fn reports_only_on_the_files_named_in_any_order() {
        let dir = tree(
            "named",
            &[
                TOML,
                ("ontology/devices.onto.entail", "import missing"),
                (
                    "ontology/hvac/sensors.onto.entail",
                    "import devices\nobject H { x()\ny() }",
                ),
                (
                    "specs/a.spec.entail",
                    "import hvac.sensors\nsubject H\nrequirement A-1 { the H shall not x }",
                ),
                (
                    "specs/b.spec.entail",
                    "import hvac.sensors\nsubject H\nrequirement A-1 { the H shall not y }",
                ),
            ],
        );
        let (code, report) = json(&dir, &["specs/a.spec.entail"]);
        // `devices`, loaded through `hvac.sensors`, has a problem, but only
        // the named file is reported on.
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(summary(&report), [entry("specs/a.spec.entail", &[])]);
        let both = ["specs/b.spec.entail", "specs/a.spec.entail"];
        let (code, report) = json(&dir, &both);
        assert_eq!(code, ExitCode::FAILURE);
        let expected = [
            entry("specs/a.spec.entail", &[]),
            entry("specs/b.spec.entail", &["duplicate requirement ID `A-1`"]),
        ];
        assert_eq!(summary(&report), expected);
        let (_, reversed) = json(&dir, &[both[1], both[0], both[1]]);
        assert_eq!(summary(&reversed), expected);
        let (_, report) = json(&dir, &["ontology/devices.onto.entail"]);
        let missing = "cannot find module `missing`";
        assert_eq!(
            summary(&report),
            [entry("ontology/devices.onto.entail", &[missing])]
        );
    }

    #[test]
    fn naming_any_file_in_an_import_cycle_reports_the_cycle() {
        let dir = tree(
            "cycle",
            &[
                TOML,
                ("ontology/aa.onto.entail", "import b"),
                ("ontology/b.onto.entail", "import aa"),
            ],
        );
        // `aa` comes first, so the whole project reports the cycle there.
        let (code, report) = json(&dir, &[]);
        assert_eq!(code, ExitCode::FAILURE);
        let at_a = entry(
            "ontology/aa.onto.entail",
            &["import cycle: `b` already depends on `aa`"],
        );
        assert_eq!(
            summary(&report),
            [at_a, entry("ontology/b.onto.entail", &[])]
        );
        // Named alone, `b` is told, though `aa` is loaded and comes first.
        let (code, report) = json(&dir, &["ontology/b.onto.entail"]);
        assert_eq!(code, ExitCode::FAILURE);
        let at_b = entry(
            "ontology/b.onto.entail",
            &["import cycle: `aa` already depends on `b`"],
        );
        assert_eq!(summary(&report), [at_b]);
    }

    #[test]
    fn outside_a_project_modules_resolve_in_the_named_files_folder() {
        let dir = tree(
            "outside",
            &[
                ("one/devices.onto.entail", ""),
                (
                    "one/hvac/sensors.onto.entail",
                    "import devices\nobject H { x() }",
                ),
                (
                    "one/s.spec.entail",
                    "import hvac.sensors\nsubject H\nrequirement A { the H shall not x }",
                ),
                (
                    "two/t.spec.entail",
                    "import devices\nsubject H\nrequirement A { the H shall not x }",
                ),
            ],
        );
        let (code, report) = json(&dir, &["two/t.spec.entail", "one/s.spec.entail"]);
        assert_eq!(code, ExitCode::FAILURE);
        // Each folder is checked apart, so the IDs do not clash.
        assert_eq!(
            summary(&report),
            [
                entry("one/s.spec.entail", &[]),
                entry("two/t.spec.entail", &["cannot find module `devices`"]),
            ]
        );
    }

    #[test]
    fn a_problem_in_entail_toml_is_its_only_entry() {
        let dir = tree(
            "bad-toml",
            &[
                (
                    "entail.toml",
                    "[project]\nbase_iri = \"https://example.com/t\"\n",
                ),
                ("specs/a.spec.entail", "requirement A { }"),
            ],
        );
        let (code, report) = json(&dir.join("specs"), &["a.spec.entail"]);
        assert_eq!(code, ExitCode::FAILURE);
        let message = "`base_iri` must end in `#` or `/`, so that names can follow it";
        assert_eq!(summary(&report), [entry("../entail.toml", &[message])]);
        let d = &report["files"][0]["diagnostics"][0];
        assert_eq!([&d["line"], &d["column"]], [2, 12]);
        let (code, report) = human(&dir, &[]);
        assert_eq!(code, ExitCode::FAILURE);
        assert!(report.contains("entail.toml:2:12"), "{report}");
    }

    #[test]
    fn each_component_a_product_lists_must_be_defined() {
        let toml = "[project]\nbase_iri = \"https://example.com/t#\"\n\
                    [products]\nfull = [\"Display\", \"Dispaly\", \"Reading\", \"T\"]\n\
                    basic = []\n";
        let dir = tree(
            "products",
            &[
                ("entail.toml", toml),
                (
                    "ontology/t.onto.entail",
                    "object T { has display?: Display }\nobject Display { blink() }\nenum Reading = R",
                ),
                (
                    "specs/a.spec.entail",
                    "import t\nsubject Display\nrequirement A { the Display shall not blink }",
                ),
            ],
        );
        let (code, report) = json(&dir, &[]);
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(
            summary(&report),
            [
                entry(
                    "entail.toml",
                    &[
                        "product `full` lists `Dispaly`, which the ontology does not define",
                        "product `full` lists `Reading`, which is an enum, not an optional component",
                        "product `full` lists `T`, which is not an optional component, so every product has it",
                    ]
                ),
                entry("ontology/t.onto.entail", &[]),
                entry("specs/a.spec.entail", &[]),
            ]
        );
        let d = &report["files"][0]["diagnostics"][0];
        assert_eq!([&d["line"], &d["column"]], [4, 20]);
        assert_eq!(
            d["label"],
            "list an optional component, one marked `has name?:` in its owner"
        );
        // A named file loads only what it imports, so products go unchecked.
        let (code, report) = json(&dir, &["specs/a.spec.entail"]);
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(summary(&report), [entry("specs/a.spec.entail", &[])]);
        // Products that list only components pass.
        let fixed = toml.replace(", \"Dispaly\", \"Reading\", \"T\"", "");
        std::fs::write(dir.join("entail.toml"), fixed).unwrap();
        let (code, report) = json(&dir, &[]);
        assert_eq!(code, ExitCode::SUCCESS, "{report}");
        assert_eq!(summary(&report)[0], entry("entail.toml", &[]));
    }

    #[test]
    fn human_output_reports_related_labels_in_other_files() {
        // ariadne panics on a label whose file it cannot find, so this shows
        // every label's file is known.
        let dir = tree(
            "human",
            &[
                TOML,
                ("ontology/aa.onto.entail", "import b"),
                ("ontology/b.onto.entail", "import aa"),
                ("ontology/h.onto.entail", "object H { x() }"),
                (
                    "specs/s.spec.entail",
                    "import h\nsubject H\nrequirement A { the H shall not x }",
                ),
                (
                    "specs/t.spec.entail",
                    "import h\nsubject H\nrequirement A { the H shall not x }\nrequirement A { the H shall not x }",
                ),
                ("specs/x.entail", ""),
            ],
        );
        let (code, report) = human(&dir, &[]);
        assert_eq!(code, ExitCode::FAILURE);
        // Each report's message, then the files it shows, in order. A report
        // opens with the file the problem is in, wherever its labels are.
        let outline: Vec<&str> = report
            .lines()
            .filter(|line| line.starts_with("Error:") || line.contains("─[ "))
            .map(str::trim)
            .collect();
        assert_eq!(
            outline,
            [
                "Error: import cycle: `b` already depends on `aa`",
                "╭─[ ontology/aa.onto.entail:1:1 ]",
                "├─[ ontology/b.onto.entail:1:1 ]",
                "Error: duplicate requirement ID `A`",
                "╭─[ specs/t.spec.entail:3:13 ]",
                "├─[ specs/s.spec.entail:3:13 ]",
                "Error: duplicate requirement ID `A`",
                "╭─[ specs/t.spec.entail:4:13 ]",
                "├─[ specs/s.spec.entail:3:13 ]",
                "Error: `x.entail` does not say whether it holds definitions or requirements",
                "╭─[ specs/x.entail:1:1 ]",
            ],
            "{report}"
        );
        assert!(report.contains("╰── first used here"), "{report}");
        let (code, report) = human(&dir, &["missing.spec.entail"]);
        assert_eq!(code, ExitCode::FAILURE);
        assert!(
            report.starts_with("error: cannot read missing.spec.entail: "),
            "{report}"
        );
        let (code, report) = human(&tree("no-project", &[]), &[]);
        assert_eq!(code, ExitCode::FAILURE);
        assert!(
            report.starts_with("error: there is no `entail.toml` in "),
            "{report}"
        );
    }

    #[test]
    fn naming_a_file_reports_the_clashes_the_project_check_does() {
        let dir = tree(
            "clash",
            &[
                TOML,
                ("ontology/aa.onto.entail", "object X { go() }"),
                ("ontology/b.onto.entail", "import aa\nobject X {}"),
                (
                    "specs/a.spec.entail",
                    "import aa\nsubject X\nrequirement A { the X shall not go }",
                ),
                (
                    "specs/b.spec.entail",
                    "import aa\nsubject X\nrequirement A { the X shall not go }",
                ),
            ],
        );
        let clash = "`X` is already defined as an object";
        let duplicate = "duplicate requirement ID `A`";
        let (_, all) = json(&dir, &[]);
        let expected = [
            entry("ontology/aa.onto.entail", &[]),
            entry("ontology/b.onto.entail", &[clash]),
            entry("specs/a.spec.entail", &[]),
            entry("specs/b.spec.entail", &[duplicate]),
        ];
        assert_eq!(summary(&all), expected);
        // b names its clash with a whether or not a is named too.
        let (code, report) = json(&dir, &["ontology/b.onto.entail"]);
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(
            summary(&report),
            [entry("ontology/b.onto.entail", &[clash])]
        );
        // However the files are spelled or ordered, b keeps the duplicate.
        let (_, report) = json(&dir, &["specs/a.spec.entail", "./specs/b.spec.entail"]);
        assert_eq!(
            summary(&report),
            [
                entry("./specs/b.spec.entail", &[duplicate]),
                entry("specs/a.spec.entail", &[]),
            ]
        );
    }

    #[test]
    fn a_named_file_belongs_to_the_project_above_it() {
        let dir = tree(
            "file-project",
            &[
                ("p/entail.toml", TOML.1),
                ("p/ontology/devices.onto.entail", "object Device { go() }"),
                (
                    "p/specs/s.spec.entail",
                    "import devices\nsubject Device\nrequirement A { the Device shall not go }",
                ),
                ("p/specs/x.onto.entail", ""),
                ("p/ontology/hvac.fan.onto.entail", ""),
            ],
        );
        let (code, report) = json(
            &dir,
            &[
                "p/specs/s.spec.entail",
                "p/specs/x.onto.entail",
                "p/ontology/hvac.fan.onto.entail",
            ],
        );
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(
            summary(&report),
            [
                entry(
                    "p/ontology/hvac.fan.onto.entail",
                    &["no import can name `hvac.fan.onto.entail`"]
                ),
                entry("p/specs/s.spec.entail", &[]),
                entry(
                    "p/specs/x.onto.entail",
                    &["`x.onto.entail` is not in an ontology folder, so no import can name it"]
                ),
            ]
        );
    }

    #[test]
    fn a_problem_in_entail_toml_can_point_at_another_line_of_it() {
        let dir = tree(
            "overlap",
            &[
                (
                    "entail.toml",
                    "[project]\nbase_iri = \"x:#\"\n[paths]\nontology = [\"o\", \"o/p\"]\n",
                ),
                ("o/p/x", ""),
            ],
        );
        let (_, report) = json(&dir, &[]);
        let related = &report["files"][0]["diagnostics"][0]["related"][0];
        assert_eq!(related["path"], "entail.toml", "{report}");
        assert_eq!([&related["line"], &related["column"]], [4, 13]);
    }

    #[test]
    fn a_project_with_no_files_fails() {
        let dir = tree("empty", &[TOML]);
        let (code, report) = human(&dir, &[]);
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(
            report,
            "error: there are no `.entail` files in the folders entail.toml lists\n"
        );
    }

    #[test]
    fn a_folder_that_cannot_be_read_fails_the_check() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tree("shut", &[TOML, ("specs/shut/a.spec.entail", "")]);
        let shut = dir.join("specs/shut");
        std::fs::set_permissions(&shut, std::fs::Permissions::from_mode(0o000)).unwrap();
        let (code, report) = json(&dir, &[]);
        std::fs::set_permissions(&shut, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(code, ExitCode::FAILURE);
        let entries = report["files"].as_array().unwrap();
        assert_eq!(entries.len(), 1, "{report}");
        assert_eq!(entries[0]["path"], "specs/shut");
        assert!(entries[0]["error"].is_string(), "{report}");
    }

    /// A writer whose reader has gone, like stdout piped to `head`.
    struct Closed;

    impl Write for Closed {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::ErrorKind::BrokenPipe.into())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
}
