//! Project checks for entail, run as `cargo xtask <command>`.
//!
//! This file only runs git and cargo and reads the files they name. The
//! rules live in `ratchet.rs`, `guard.rs`, `exemptions.rs`, and `arch.rs`,
//! which have the tests.

mod arch;
mod exemptions;
mod guard;
mod ratchet;

use std::collections::HashMap;
use std::path::Path;
use std::process::{Command, ExitCode};

use clap::{Parser, Subcommand};

use guard::BASELINE;

/// The cargo-mutants version the baseline was made with. Keep equal to the
/// version `.agents/setup` installs; upgrading it can add mutants.
const CARGO_MUTANTS_VERSION: &str = "27.1.0";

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
    /// Run the mutants and compare the survivors with mutants-baseline.txt.
    Mutants {
        /// Run only the mutants in code changed since the merge base with
        /// this branch. New survivors still fail; stale baseline lines are
        /// left to a full run.
        #[arg(long, value_name = "BASE")]
        in_diff: Option<String>,
    },
    /// Fail if a commit since the merge base loosens the mutation gate
    /// without its own `Ratchet-Exemption: <reason>` trailer.
    Guard {
        /// The branch to compare with.
        #[arg(default_value = "origin/main")]
        base: String,
        /// Check every commit since the ratchet began, ignoring `base`.
        #[arg(long)]
        all: bool,
    },
    /// Report test coverage per file. Never fails on low coverage.
    Coverage,
    /// Fail if the crates break the hexagonal layers: core crates under
    /// libs/ must stay no_std and depend only on core crates and allowlisted
    /// crates.io packages; adapters and apps do the I/O.
    Arch,
}

fn main() -> ExitCode {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is in the workspace");
    std::env::set_current_dir(root).expect("enter the workspace root");
    let result = match Cli::parse().task {
        Task::Mutants { in_diff } => mutants(in_diff.as_deref()),
        Task::Guard { base, all } => guard(&base, all),
        Task::Coverage => coverage(),
        Task::Arch => arch(),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Runs cargo-mutants on the workspace, or with `in_diff` only on code changed
/// since the merge base with that branch, and applies the ratchet.
fn mutants(in_diff: Option<&str>) -> Result<(), String> {
    let version = Command::new("cargo")
        .args(["mutants", "--version"])
        .output()
        .map_err(|e| format!("cannot run cargo mutants: {e}"))?;
    ratchet::check_version(
        &String::from_utf8_lossy(&version.stdout),
        CARGO_MUTANTS_VERSION,
    )?;
    let metadata = Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .output()
        .map_err(|e| format!("cannot run cargo metadata: {e}"))?;
    let root =
        std::env::current_dir().map_err(|e| format!("cannot read the current directory: {e}"))?;
    let manifests: Vec<String> = git(&["ls-files", "-z", "--", "Cargo.toml", "*/Cargo.toml"])?
        .split('\0')
        .filter(|path| !path.is_empty())
        .map(str::to_owned)
        .collect();
    let outside = ratchet::packages_outside_workspace(
        &String::from_utf8_lossy(&metadata.stdout),
        &root.to_string_lossy(),
        &manifests,
    )?;
    if !outside.is_empty() {
        return Err(format!(
            "these packages are not workspace members, so their mutants would not run: {}",
            outside.join(", ")
        ));
    }
    // An earlier run's results must never stand in for this one's.
    for old in ["mutants.out", "mutants.out.old"] {
        if Path::new(old).exists() {
            std::fs::remove_dir_all(old).map_err(|e| format!("cannot remove {old}: {e}"))?;
        }
    }
    let mut args = vec!["mutants".to_owned(), "--workspace".to_owned()];
    if let Some(base) = in_diff {
        let commit = format!("{base}^{{commit}}");
        if git(&["rev-parse", "--verify", "--quiet", &commit]).is_err() {
            return Err(format!(
                "cannot find {base} to compare with; run `git fetch origin` first"
            ));
        }
        let merge_base = git(&["merge-base", base, "HEAD"])?;
        // Plain text, whatever the user's diff settings or .gitattributes say.
        let diff = git(&[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--text",
            "--no-color",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            merge_base.trim(),
            "HEAD",
        ])?;
        std::fs::create_dir_all("target").map_err(|e| format!("cannot create target: {e}"))?;
        std::fs::write("target/mutants.diff", diff)
            .map_err(|e| format!("cannot write target/mutants.diff: {e}"))?;
        args.extend(["--in-diff".to_owned(), "target/mutants.diff".to_owned()]);
        // cargo-mutants writes no results when the diff has no mutants, so
        // ask it first; a run that then writes no results fails below.
        let list = Command::new("cargo")
            .args(&args)
            .arg("--list")
            .output()
            .map_err(|e| format!("cannot run cargo mutants: {e}"))?;
        if !list.status.success() {
            return Err(format!("cargo mutants --list failed: {}", list.status));
        }
        if ratchet::count_listed(&String::from_utf8_lossy(&list.stdout)) == 0 {
            println!("The changes since {base} have no mutants to test.");
            return Ok(());
        }
    }
    let status = Command::new("cargo")
        .args(&args)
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
    let gone = ratchet::stale(&baseline, &run.survivors, in_diff.is_none());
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

/// Checks each commit after the merge base with `base`, or with `all`, each
/// commit since the one that added the baseline, then the reasons at HEAD.
fn guard(base: &str, all: bool) -> Result<(), String> {
    let exclude = if all {
        let added = git(&["log", "--diff-filter=A", "--format=%H", "--", BASELINE])?;
        let first = added
            .lines()
            .last()
            .ok_or(format!("no commit adds {BASELINE}"))?
            .to_owned();
        parents(&first)?
    } else {
        vec![git(&["merge-base", base, "HEAD"])?.trim().to_owned()]
    };
    let mut range = vec!["rev-list", "--reverse", "--topo-order", "HEAD", "--not"];
    range.extend(exclude.iter().map(String::as_str));
    let commits = git(&range)?;

    let mut blobs = HashMap::new();
    let mut snapshots = HashMap::new();
    let mut problems = Vec::new();
    for commit in commits.lines() {
        let parent_revs = parents(commit)?;
        for rev in parent_revs.iter().map(String::as_str).chain([commit]) {
            if !snapshots.contains_key(rev) {
                snapshots.insert(rev.to_owned(), snapshot(rev, &mut blobs)?);
            }
        }
        let parent_snapshots: Vec<_> = parent_revs
            .iter()
            .map(|rev| snapshots.remove(rev).unwrap())
            .collect();
        let message = git(&["log", "-1", "--format=%B", commit])?;
        let found = guard::check_commit(&parent_snapshots, &snapshots[commit], &message);
        problems.extend(
            found
                .into_iter()
                .map(|problem| format!("{}: {problem}", &commit[..8])),
        );
        snapshots.extend(parent_revs.into_iter().zip(parent_snapshots));
    }
    problems.extend(guard::tree_problems(&snapshot("HEAD", &mut blobs)?));

    let checked = commits.lines().count();
    if problems.is_empty() {
        println!("Commits checked: {checked}. None loosens the mutation gate without a reason.");
        return Ok(());
    }
    problems.iter().for_each(|problem| eprintln!("  {problem}"));
    Err("the mutation gate got looser".into())
}

/// The parents of a commit.
fn parents(commit: &str) -> Result<Vec<String>, String> {
    let line = git(&["rev-list", "--parents", "-n", "1", commit])?;
    Ok(line.split_whitespace().skip(1).map(str::to_owned).collect())
}

/// Reads the files the guard compares at `rev`, caching blobs by ID.
fn snapshot(rev: &str, blobs: &mut HashMap<String, String>) -> Result<guard::Snapshot, String> {
    let tree = git(&["ls-tree", "-r", "-z", "--full-tree", rev])?;
    guard::snapshot_from(&tree, |id| {
        if let Some(blob) = blobs.get(id) {
            return Ok(blob.clone());
        }
        let blob = git(&["cat-file", "blob", id])?;
        blobs.insert(id.to_owned(), blob.clone());
        Ok(blob)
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

/// Checks the resolved crate graph, then every file rustc compiles for each
/// core library, as its dep-info lists them. The rules live in `arch.rs`.
fn arch() -> Result<(), String> {
    // All features, so an optional dependency or file cannot hide.
    let metadata = output(&[
        "metadata",
        "--format-version",
        "1",
        "--all-features",
        "--locked",
    ])?;
    let cargo_home = std::env::var("CARGO_HOME")
        .or_else(|_| std::env::var("HOME").map(|home| format!("{home}/.cargo")))
        .map_err(|_| "cannot find the cargo home: set CARGO_HOME or HOME")?;
    let graph = arch::check_graph(&metadata, &format!("{cargo_home}/registry/src"))?;
    let mut problems = graph.problems;
    let mut files = 0;
    if !graph.core.is_empty() {
        let mut check = vec!["check", "--quiet", "--locked", "--all-features", "--lib"];
        check.extend(["--message-format", "json"]);
        graph
            .core
            .iter()
            .for_each(|p| check.extend(["-p", &p.name]));
        let messages = output(&check)?;
        let root = std::fs::canonicalize(".")
            .map_err(|e| format!("cannot find the workspace root: {e}"))?;
        // The real path, after symlinks, relative to the root, and the text.
        let read = |path: &str| {
            let real =
                std::fs::canonicalize(path).map_err(|e| format!("cannot find {path}: {e}"))?;
            let src =
                std::fs::read_to_string(&real).map_err(|e| format!("cannot read {path}: {e}"))?;
            let shown = real.strip_prefix(&root).unwrap_or(&real);
            Ok((shown.to_string_lossy().into_owned(), src))
        };
        let dep_infos = arch::dep_info_files(&messages, &graph.core)?;
        for (package, dep_info) in graph.core.iter().zip(dep_infos) {
            let listed = std::fs::read_to_string(&dep_info)
                .map_err(|e| format!("cannot read {dep_info}: {e}"))?;
            let (found, count) = arch::check_dep_info(&package.dir, &dep_info, &listed, read)?;
            problems.extend(found);
            files += count;
        }
    }
    if problems.is_empty() {
        println!(
            "Core crates: {}, files compiled: {files}. Every crate follows the hexagonal layers.",
            graph.core.len()
        );
        return Ok(());
    }
    problems.iter().for_each(|problem| eprintln!("  {problem}"));
    Err("the crates break the hexagonal layers in AGENTS.md".into())
}

/// Runs a cargo command and returns its standard output; its errors go to
/// the terminal.
fn output(args: &[&str]) -> Result<String, String> {
    let output = Command::new("cargo")
        .args(args)
        .stderr(std::process::Stdio::inherit())
        .output()
        .map_err(|e| format!("cannot run cargo: {e}"))?;
    if !output.status.success() {
        return Err(format!("cargo {} failed: {}", args[0], output.status));
    }
    String::from_utf8(output.stdout).map_err(|_| format!("cargo {} printed non-UTF-8", args[0]))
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
