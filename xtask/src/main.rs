//! Project checks for entail, run as `cargo xtask <command>`.
//!
//! This file only runs git and cargo. The rules live in `ratchet.rs` and
//! `guard.rs`, which have the tests.

mod guard;
mod ratchet;

use std::path::Path;
use std::process::{Command, ExitCode};

use clap::{Parser, Subcommand};

/// The committed list of mutants that no test catches yet.
const BASELINE: &str = "mutants-baseline.txt";

/// cargo-mutants' configuration file.
const MUTANTS_CONFIG: &str = ".cargo/mutants.toml";

/// Where cargo-mutants writes the results of a run.
const OUTCOMES: &str = "mutants.out/outcomes.json";

/// Project checks for entail.
#[derive(Parser)]
struct Cli {
    /// The check to run.
    #[command(subcommand)]
    task: Task,
}

/// The checks.
#[derive(Subcommand)]
enum Task {
    /// Run every mutant and compare the survivors with mutants-baseline.txt.
    Mutants,
    /// Fail if the mutation gate is looser than at the merge base, unless a
    /// commit since then has a `Ratchet-Exemption: <reason>` trailer.
    Guard {
        /// The branch to compare with.
        #[arg(default_value = "origin/main")]
        base: String,
    },
    /// Report test coverage per file. Never fails on low coverage.
    Coverage,
}

fn main() -> ExitCode {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is in the workspace");
    std::env::set_current_dir(root).expect("enter the workspace root");
    let result = match Cli::parse().task {
        Task::Mutants => mutants(),
        Task::Guard { base } => guard(&base),
        Task::Coverage => coverage(),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Runs cargo-mutants on the workspace and applies the ratchet.
fn mutants() -> Result<(), String> {
    let status = Command::new("cargo")
        .args(["mutants", "--workspace"])
        .status()
        .map_err(|e| format!("cannot run cargo mutants: {e}"))?;
    // 2 means mutants were missed and 3 that some timed out; the ratchet
    // decides whether those are acceptable.
    match status.code() {
        Some(0 | 2 | 3) => {}
        Some(4) => return Err("the tests fail without any mutation; fix them first".into()),
        _ => return Err(format!("cargo mutants failed: {status}")),
    }
    let json =
        std::fs::read_to_string(OUTCOMES).map_err(|e| format!("cannot read {OUTCOMES}: {e}"))?;
    let run = ratchet::parse_outcomes(&json)?;
    let baseline = ratchet::parse_baseline(&std::fs::read_to_string(BASELINE).unwrap_or_default());

    for name in &run.timeouts {
        println!("timed out (counted as caught): {name}");
    }
    let new = ratchet::difference(&run.survivors, &baseline);
    let gone = ratchet::difference(&baseline, &run.survivors);
    if !new.is_empty() {
        eprintln!(
            "\nNew survivors. Add a test that catches each one; diffs are in mutants.out/diff/:"
        );
        new.iter().for_each(|key| eprintln!("  {key}"));
    }
    if !gone.is_empty() {
        eprintln!("\nNo longer survive. Delete these lines from {BASELINE}:");
        gone.iter().for_each(|key| eprintln!("  {key}"));
    }
    let survivors: usize = run.survivors.values().sum();
    if new.is_empty() && gone.is_empty() {
        println!(
            "{} mutants tested; {survivors} survive, all listed in {BASELINE}",
            run.tested
        );
        Ok(())
    } else {
        Err(format!("{BASELINE} does not match this run"))
    }
}

/// Compares the gate at HEAD with the merge base of `base` and HEAD.
fn guard(base: &str) -> Result<(), String> {
    let merge_base = git(&["merge-base", base, "HEAD"])?.trim().to_owned();
    let range = format!("{merge_base}..HEAD");
    let messages = git(&["log", "--format=%B%x00", &range])?
        .split('\0')
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let problems = guard::check(&snapshot(&merge_base)?, &snapshot("HEAD")?, &messages);
    if problems.is_empty() {
        println!("The mutation gate is no looser than at {base}.");
        return Ok(());
    }
    problems.iter().for_each(|problem| eprintln!("  {problem}"));
    Err("the mutation gate got looser".into())
}

/// Reads the files the guard compares at `rev`.
fn snapshot(rev: &str) -> Result<guard::Snapshot, String> {
    let show = |path: &str| git(&["show", &format!("{rev}:{path}")]).unwrap_or_default();
    let sources = git(&["ls-tree", "-r", "--name-only", rev])?
        .lines()
        .filter(|path| path.ends_with(".rs"))
        .map(|path| (path.to_owned(), show(path)))
        .collect();
    Ok(guard::Snapshot {
        baseline: show(BASELINE),
        mutants_config: show(MUTANTS_CONFIG),
        sources,
    })
}

/// Runs cargo-llvm-cov, writes lcov and HTML reports, and prints a summary.
fn coverage() -> Result<(), String> {
    cargo(&["llvm-cov", "--workspace", "--no-report"])?;
    std::fs::create_dir_all("target/llvm-cov")
        .map_err(|e| format!("cannot create target/llvm-cov: {e}"))?;
    // This file only runs tools, so it is left out like it is from mutation.
    let report = [
        "llvm-cov",
        "report",
        "--ignore-filename-regex",
        r"xtask/src/main\.rs",
    ];
    for format in [
        &["--lcov", "--output-path", "target/llvm-cov/lcov.info"][..],
        &["--html"],
        &["--summary-only"],
    ] {
        cargo(&[&report[..], format].concat())?;
    }
    println!("\nReports: target/llvm-cov/lcov.info and target/llvm-cov/html/index.html");
    Ok(())
}

/// Runs a cargo command, passing its output through.
fn cargo(args: &[&str]) -> Result<(), String> {
    let status = Command::new("cargo")
        .args(args)
        .status()
        .map_err(|e| format!("cannot run cargo: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("cargo {} failed: {status}", args.join(" ")))
    }
}

/// Runs git and returns its standard output.
fn git(args: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .args(args)
        .stderr(std::process::Stdio::null())
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !output.status.success() {
        return Err(format!("git {} failed", args.join(" ")));
    }
    String::from_utf8(output.stdout)
        .map_err(|_| format!("git {} printed non-UTF-8", args.join(" ")))
}
