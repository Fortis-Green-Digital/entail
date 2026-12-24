# entail

entail checks project requirements written in its DSL, which follows the EARS patterns (`when`, `while`, `if … then`, `where`, and ubiquitous) and adds timings from NASA's FRET, such as `within 1 s`, `every 10 s`, and `until Reset`. Later stages will turn the DSL into an RDF/OWL ontology, verify it with Z3, and generate types. Today the `entail check` command parses a project's spec and ontology files and reports every problem it finds.

```text
// examples/ontology/thermostat.onto.entail
import devices
class Thermostat : Device "Wall-mounted controller"
event ReadingArrives
action log(Reading)

// examples/specs/thermostat.spec.entail
import thermostat
req THERM-002 { when ReadingArrives the Thermostat shall log Reading within 1 s }
```

A project is a folder with an `entail.toml`, ontology files ending in `.onto.entail`, and spec files ending in `.spec.entail`. [examples/](examples) is a small one, with a requirement for each pattern and timing. [examples/foresight/](examples/foresight) is another, whose four requirements only a system that knew the next events could meet; `entail verify` there shows how it reports them.

A response is an action, such as `shall log Reading`, or a state, such as `shall be Off`. A timing after it says when: `immediately`, `eventually`, `within d`, `after d`, `before Event`, and, for actions, `every d`, or, for states, `always`, `for d`, and `until Event`. `shall not` means never. A `while` state can say how long it has held: `while Thermostat is Heating for 30 min`. A duration is a whole number and `ms`, `s`, `min`, or `h`, such as `500 ms`. The verifier counts time in ticks, each the longest length that divides every duration; set `[time] event_gap = "300 ms"` in `entail.toml` to say how close together one event can occur, and the tick fits into it twice.

A state group's values exclude each other, and the system sets them unless the group starts with `input`, as in `input state Health of Device = Healthy | Faulted`, for a state the environment sets. A requirement cannot say the system `shall be`, or `shall not be`, in an input state.

To see `.entail` files in colour, with `entail check`'s problems as you type and go-to-definition, in VS Code or a JetBrains IDE, install [editors/entail/](editors/entail). `entail lsp` is the language server behind it.

For the design decisions, layout, and the rules the checks enforce, read [AGENTS.md](AGENTS.md).

## Prerequisites

- **Git.**
- **rustup.** Install it from [rustup.rs](https://rustup.rs). `rust-toolchain.toml` pins Rust 1.99.1 with clippy, rustfmt, and llvm-tools, and cargo installs that toolchain the first time you run it in this repository.
- **A C and C++ compiler.** `cargo test --workspace` builds the fuzz crate, which compiles libFuzzer from C++. On macOS, install the Xcode Command Line Tools (`xcode-select --install`). On Debian or Ubuntu, install `build-essential`.
- **Cargo tools at the pinned versions.** `cargo xtask mutants` refuses any cargo-mutants version other than 27.1.0, because another version produces a different set of mutants.

```sh
cargo install --locked cargo-mutants --version 27.1.0   # mutation ratchet (required for push)
cargo install --locked cargo-llvm-cov --version 0.9.4   # coverage report
cargo install --locked cargo-fuzz --version 0.13.2      # fuzzing
```

Amp orbs run `.agents/setup` instead, which installs the same versions.

## Quickstart

```sh
git clone <repository-url> entail && cd entail
git config core.hooksPath .githooks   # run the checks before every push
cargo build --workspace
(cd examples && cargo run -p entail -- check)
```

`entail check` with no files checks every file in the project around the current folder; with files, it checks those and the modules they import. It prints nothing and exits 0 when everything is valid. Otherwise it prints each problem against the source and exits 1. Add `--format json` for machine-readable output.

`entail verify` checks the whole project, then uses z3 (on `PATH`) to look for requirements that conflict in each product and for requirements that can never apply in any product that has them. Every conflict it reports is real. When z3 cannot settle a product within `--timeout` seconds (60 by default, 0 for no limit), it says no conflict was found but none proven. It asks whether a requirement can apply only in products with no conflict found. In those products it then uses Kind 2 (on `PATH`) to check realizability: whether a system that reacts to each event as it comes can meet every requirement, in runs of any length. That catches requirements only a system that knew the next events could meet, and shows a run where a system gets stuck. It exits 1 on a conflict, on requirements no reactive system can meet, or on a requirement that can never apply. Add `--format json` for machine-readable output.

## Running the checks

The pre-push hook runs the first five checks below and the mutation run on changed code. Run them yourself to find problems before you push.

| Check | Command | What it does |
| --- | --- | --- |
| Format | `cargo fmt --check` | Fails on unformatted code; `cargo fmt` fixes it |
| Lint | `cargo clippy --all-targets -- -Dwarnings` | Fails on any clippy warning |
| Tests | `cargo test --workspace` | Unit tests, plus a replay of the committed fuzz seeds |
| Commit guard | `cargo xtask guard` | Requires a `Ratchet-Exemption:` trailer on commits that loosen the mutation gate |
| Architecture | `cargo xtask arch` | Keeps the core crates `no_std` and their dependencies inside the allowlist |
| Mutations (changed code) | `cargo xtask mutants --in-diff origin/main` | Fails if a test misses a new mutant |
| Mutations (all) | `cargo xtask mutants` | The full run, about 8 minutes; also catches stale lines in `mutants-baseline.txt` |
| Coverage | `cargo xtask coverage` | Prints a per-file table and writes HTML to `target/llvm-cov/`; reports only |

`cargo xtask guard` and the in-diff mutation run compare against `origin/main`, so run `git fetch origin` first.

## Fuzzing

The `check_file` target runs every check on random spec files. This 60-second run keeps its corpus in a scratch folder, which libFuzzer will not create, and reads the committed seeds without changing them:

```sh
mkdir -p /tmp/entail-fuzz
cargo fuzz run -s none check_file /tmp/entail-fuzz fuzz/seeds/check_file -- \
  -dict=fuzz/check_file.dict -timeout=10 -rss_limit_mb=256 -max_total_time=60
```

`-s none` builds without a sanitizer, so the pinned stable toolchain is enough. libFuzzer prints three `__sanitizer_*` warnings at startup; they are harmless. A finding lands in `fuzz/artifacts/check_file/`. AGENTS.md describes how to minimise it, fix it, and add it to the seeds.
