//! The `entail` command-line tool.

// clap turns doc comments into `--help` text, so every command and argument
// must have one. `cargo clippy -- -Dwarnings` fails on a missing doc comment.
#![warn(clippy::missing_docs_in_private_items)]

use std::io::IsTerminal;
use std::path::PathBuf;
use std::process::ExitCode;

use ariadne::{Color, Config, IndexType, Label, Report, ReportKind, Source};
use clap::{Parser, Subcommand};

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
        /// Spec files to check.
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Check { files } => check(&files),
    }
}

/// Checks each file, printing its diagnostics. Fails if any file has a
/// diagnostic or cannot be read.
fn check(files: &[PathBuf]) -> ExitCode {
    let mut failed = false;
    for path in files {
        let name = path.display().to_string();
        let src = match std::fs::read_to_string(path) {
            Ok(src) => src,
            Err(error) => {
                eprintln!("error: cannot read {name}: {error}");
                failed = true;
                continue;
            }
        };
        let diagnostics = entail_check::check_source(&src);
        failed |= !diagnostics.is_empty();
        // Colour only a terminal, and index the source once per file.
        let config = Config::new()
            .with_index_type(IndexType::Byte)
            .with_color(std::io::stderr().is_terminal());
        let mut source = (name.as_str(), Source::from(&src));
        for diagnostic in diagnostics {
            Report::build(ReportKind::Error, (name.as_str(), diagnostic.span.clone()))
                .with_config(config)
                .with_message(&diagnostic.message)
                .with_label(
                    Label::new((name.as_str(), diagnostic.span))
                        .with_message(&diagnostic.label)
                        .with_color(Color::Red),
                )
                .finish()
                .eprint(&mut source)
                .expect("write to stderr");
        }
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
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
        assert_eq!(check(std::slice::from_ref(&good)), ExitCode::SUCCESS);
        assert_eq!(check(&[good.clone(), bad]), ExitCode::FAILURE);
        assert_eq!(check(&[missing, good]), ExitCode::FAILURE);
    }
}
