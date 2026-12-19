//! The `entail` command-line tool.

// clap turns doc comments into `--help` text, so every command and argument
// must have one. `cargo clippy -- -Dwarnings` fails on a missing doc comment.
#![warn(clippy::missing_docs_in_private_items)]

use std::io::{IsTerminal, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use ariadne::{Color, Config, IndexType, Label, Report, ReportKind, Source};
use clap::{Parser, Subcommand, ValueEnum};
use entail_dsl::{Diagnostic, Span};
use serde::Serialize;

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
    /// Parse and check spec files, printing every problem found.
    Check {
        /// How to print the problems.
        #[arg(long, value_enum, default_value_t = Format::Human)]
        format: Format,
        /// Spec files to check.
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
}

/// The ways `entail check` can print its results.
#[derive(Clone, Copy, ValueEnum)]
enum Format {
    /// A readable report on standard error, with the source of each problem.
    Human,
    /// One JSON document on standard output, with an entry for each file.
    /// Spans are byte offsets. Lines and columns count from 1, columns in
    /// characters, and only `\n` ends a line. `end_column` is just past the
    /// span's last character.
    Json,
}

/// The JSON output of `entail check --format json`.
#[derive(Serialize)]
struct JsonReport {
    /// One entry per file, in the order they were given.
    files: Vec<JsonFile>,
}

/// One file's entry in [`JsonReport`].
#[derive(Serialize)]
struct JsonFile {
    /// The path as given on the command line.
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
    /// The line the span starts on.
    line: usize,
    /// The column the span starts at.
    column: usize,
    /// The line the span ends on.
    end_line: usize,
    /// The column just after the span's last character.
    end_column: usize,
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Check { files, format } => {
            let mut stdout = std::io::BufWriter::new(std::io::stdout().lock());
            check(&files, format, &mut stdout)
        }
    }
}

/// Checks each file, printing its diagnostics in `format`; JSON goes to `out`.
/// Fails if any file has a diagnostic or cannot be read.
fn check(files: &[PathBuf], format: Format, out: &mut impl Write) -> ExitCode {
    let mut failed = false;
    let mut report = JsonReport { files: Vec::new() };
    for path in files {
        let name = path.display().to_string();
        let src = match std::fs::read_to_string(path) {
            Ok(src) => src,
            Err(error) => {
                failed = true;
                match format {
                    Format::Human => eprintln!("error: cannot read {name}: {error}"),
                    Format::Json => report.files.push(JsonFile {
                        path: name,
                        outcome: JsonOutcome::Error(error.to_string()),
                    }),
                }
                continue;
            }
        };
        let diagnostics = entail_check::check_source(&src);
        failed |= !diagnostics.is_empty();
        match format {
            Format::Human => {
                // Colour only a terminal, and index the source once per file.
                let config = Config::new()
                    .with_index_type(IndexType::Byte)
                    .with_color(std::io::stderr().is_terminal());
                let mut source = (name.as_str(), Source::from(&src));
                for diagnostic in diagnostics {
                    // Each file is checked alone, so every related span is in it.
                    // ariadne starts a new group, headed by the wrong line,
                    // for a label above the one before it, so order by place.
                    let order = |span: &Span| i32::try_from(span.start).unwrap_or(i32::MAX);
                    let related = diagnostic.related.iter().map(|r| {
                        Label::new((name.as_str(), r.span.clone()))
                            .with_message(&r.label)
                            .with_color(Color::Blue)
                            .with_order(order(&r.span))
                    });
                    Report::build(ReportKind::Error, (name.as_str(), diagnostic.span.clone()))
                        .with_config(config)
                        .with_message(&diagnostic.message)
                        .with_label(
                            Label::new((name.as_str(), diagnostic.span.clone()))
                                .with_message(&diagnostic.label)
                                .with_color(Color::Red)
                                .with_order(order(&diagnostic.span)),
                        )
                        .with_labels(related)
                        .finish()
                        .eprint(&mut source)
                        .expect("write to stderr");
                }
            }
            Format::Json => {
                let located = diagnostics.into_iter().map(|d| locate(&src, d)).collect();
                report.files.push(JsonFile {
                    path: name,
                    outcome: JsonOutcome::Diagnostics(located),
                });
            }
        }
    }
    if let Format::Json = format
        && let Err(error) = write_json(out, &report)
    {
        // Such as a broken pipe when the reader, like `head`, exits early.
        eprintln!("error: cannot write the report: {error}");
        return ExitCode::FAILURE;
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// Writes `report` to `out` as pretty JSON with a final newline, and flushes.
fn write_json(out: &mut impl Write, report: &JsonReport) -> std::io::Result<()> {
    serde_json::to_writer_pretty(&mut *out, report)?;
    writeln!(out)?;
    out.flush()
}

/// Adds the line and column of both ends of `diagnostic`'s span in `src`.
fn locate(src: &str, diagnostic: Diagnostic) -> JsonDiagnostic {
    let (line, column) = position(src, diagnostic.span.start);
    let (end_line, end_column) = position(src, diagnostic.span.end);
    JsonDiagnostic {
        diagnostic,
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
mod tests {
    use super::*;

    /// Writes `src` to a fresh file in the temp directory.
    fn spec_file(name: &str, src: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("{}-{name}", std::process::id()));
        std::fs::write(&path, src).unwrap();
        path
    }

    #[test]
    fn check_fails_if_any_file_has_a_problem() {
        let good = spec_file("good.entail", r#"req A { the H shall "x" }"#);
        let bad = spec_file("bad.entail", r#"req A { the H "x" }"#);
        let missing = std::env::temp_dir().join("entail-no-such-file.entail");
        let check = |files: &[PathBuf]| check(files, Format::Human, &mut Vec::new());
        assert_eq!(check(std::slice::from_ref(&good)), ExitCode::SUCCESS);
        assert_eq!(check(&[good.clone(), bad]), ExitCode::FAILURE);
        assert_eq!(check(&[missing, good]), ExitCode::FAILURE);
    }

    #[test]
    fn json_reports_every_file_with_lines_and_columns() {
        let good = spec_file("json-good.entail", r#"req A { the H shall "x" }"#);
        // The error is on line 2, after a multi-byte `é` in the same span.
        let bad_src = "req A { the H shall \"x\" }\nreq B { the H \"é\" }";
        let bad = spec_file("json-bad.entail", bad_src);
        let missing = std::env::temp_dir().join("entail-no-such-file.entail");
        let files = [good.clone(), bad.clone(), missing.clone()];

        let mut out = Vec::new();
        assert_eq!(check(&files, Format::Json, &mut out), ExitCode::FAILURE);
        let json: serde_json::Value = serde_json::from_slice(&out).unwrap();
        let entries = json["files"].as_array().unwrap();
        let paths: Vec<&str> = entries
            .iter()
            .map(|f| f["path"].as_str().unwrap())
            .collect();
        let expected: Vec<String> = files.iter().map(|f| f.display().to_string()).collect();
        assert_eq!(paths, expected);

        assert_eq!(entries[0]["diagnostics"], serde_json::json!([]), "{json}");
        let diagnostics = entries[1]["diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.len(), 1, "{json}");
        let d = &diagnostics[0];
        assert_eq!(d["label"], "expected `shall`");
        assert_eq!(d["span"]["start"], bad_src.find("\"é").unwrap());
        assert_eq!(d["span"]["end"], bad_src.len() - 2);
        // `"é"` is 3 characters but 4 bytes, so a byte column would end at 19.
        let lines_columns = [&d["line"], &d["column"], &d["end_line"], &d["end_column"]];
        assert_eq!(lines_columns, [2, 15, 2, 18]);
        assert!(entries[2]["error"].is_string(), "{json}");
        assert!(entries[2].get("diagnostics").is_none(), "{json}");

        let mut out = Vec::new();
        assert_eq!(
            check(std::slice::from_ref(&good), Format::Json, &mut out),
            ExitCode::SUCCESS
        );
        assert!(!out.is_empty());

        // A reader that went away fails the run instead of panicking.
        assert_eq!(check(&[good], Format::Json, &mut Closed), ExitCode::FAILURE);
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
