# entail

entail checks project requirements written in its DSL, which follows the EARS patterns (`when`, `while`, `if … then`, `where`, and ubiquitous). `entail check` parses a project's spec and ontology files and reports every problem it finds, and `entail verify` proves with Z3 that the requirements can all be met. Later stages will turn the DSL into an RDF/OWL ontology and generate types.

```text
// examples/thermostat/ontology/thermostat.onto.entail
import devices
#[description = "Wall-mounted controller"]
object Thermostat {
  health: Health
  on reading()
  log(Message)
  has display?: Display
}

// examples/thermostat/specs/thermostat.spec.entail
import thermostat
subject Thermostat
#[note = "to the audit log, within 1 s"]
requirement THERM-002 { when reading, the Thermostat shall log a Reading }
```

A project is a folder with an `entail.toml`, ontology files ending in `.onto.entail`, and spec files ending in `.spec.entail`. [examples/thermostat/](examples/thermostat) is a small one, with a requirement for each pattern. An ontology file defines objects, which list their states, actions, events, and components, and enums of values, which `enum Message.Error = …` can refine into kinds; a spec file names the one object its requirements are about, its `subject`.

A response is an action, such as `shall log a Reading`, or a state, such as `shall be Off`. Requirements are read one step at a time, like one request to a web app: the state before an event, exactly one event, the system's actions, and the state after it. A requirement with a `when` or `if` trigger reads its `while` states before the event, and its response in that event's step, so `while Session is LoggedOut when login the Session shall be LoggedIn` is a state change. An `invariant` has no trigger and a state response, and every state meets it; an action needs a trigger, unless it is `shall not`. A state keeps its value through a step unless a requirement that applies in the step, one the step's event triggers with its `while` states met and in a product with its optional components, sets it, so an order stays `Paid` until something ships it.

entail does not check timings. Write one in a note above the requirement, as in `#[note = "within 1 s"]`; `within`, `every`, and the other time words are reserved, and the checker points at a timing anywhere else in a requirement, while still checking the rest of it. A state group's values exclude each other, and the system sets them all: a state the environment changes, such as a device's health, is an event and a requirement that records it.

To see `.entail` files in colour, with `entail check`'s problems as you type and go-to-definition, in VS Code or a JetBrains IDE, install [editors/entail/](editors/entail). `entail lsp` is the language server behind it.

The user documentation lives in [site/](site), and the developer portal, on how entail is built, in [portal/](portal). Both are websites built from Markdown with Node 22.23.4 or later; `npm ci && npm run dev` in either folder previews it.

For the design decisions, layout, and the rules the checks enforce, read [AGENTS.md](AGENTS.md).

## Install

On macOS 13 or later or on Linux, this installs the latest release, with the z3 5.5.0 that `entail verify` runs, into `~/.local`:

```sh
curl -fsSL https://github.com/Fortis-Green-Digital/entail/releases/latest/download/install.sh | sh
```

`--version 0.1.1` installs a given release. To use entail from another project and its coding agents, pin a version in that project's setup script, as [Other projects](site/src/content/docs/tools/projects.md) describes. The rest of this README is for working on entail itself.

## Prerequisites

You need Git, rustup, a C and C++ compiler, the cargo tools cargo-mutants, cargo-llvm-cov, and cargo-fuzz, and the z3 5.5.0 solver. [SETUP.md](SETUP.md) installs them on Linux and macOS at the pinned versions. Amp orbs run `.agents/setup` instead, which installs the same versions.

## Quickstart

```sh
git clone <repository-url> entail && cd entail
git config core.hooksPath .githooks   # run the checks before every push
cargo build --workspace
(cd examples/thermostat && cargo run -p entail -- check)
(cd examples/thermostat && cargo run --release -p entail -- verify)
```

`entail check` with no files checks every file in the project around the current folder; with files, it checks those and the modules they import. It prints nothing and exits 0 when everything is valid. Otherwise it prints each problem against the source and exits 1. Add `--format json` for machine-readable output.

`entail verify` checks the whole project, then uses z3 (on `PATH`) in each product to ask whether some state meets every invariant, and whether, from every such state, the system can answer each event. Together they prove the requirements can be met however long a run goes. Any state that meets the invariants counts as reachable, so every conflict it reports is real: change a requirement, or add an invariant that rules out the state it names. It also reports requirements that can never apply in any product that has them. When z3 cannot settle a question within `--timeout` seconds (60 by default, 0 for no limit), it says no conflict was found but none proven. It exits 1 on a conflict or on a requirement that can never apply. Add `--format json` for machine-readable output.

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

## Licence and contributions

entail is open source under the [MIT licence](LICENSE). Issues are welcome, but pull requests are not accepted; [CONTRIBUTING.md](CONTRIBUTING.md) says why.
