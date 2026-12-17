# entail

entail specifies, validates, and records project specifications. Authors write
requirements in the entail DSL, which follows the EARS patterns (ubiquitous,
`when`, `while`, `if … then`, `where`). Every check runs on the DSL. Later
stages turn it into an RDF/OWL ontology, verify it with Z3, and generate types
for TypeScript, Rust, and Java.

## Layout

The tree is organised by product area, not by language.

```text
apps/cli/       `entail` binary: `entail check <files>`, printed with ariadne
apps/server/    axum HTTP server: POST /check returns {"diagnostics": [...]}
libs/dsl/       logos lexer, chumsky parser, spanned AST, Diagnostic
libs/check/     check_source(): parse + checks; the CLI and server both call it
xtask/          `cargo xtask`: the mutation ratchet, its guard, and coverage
examples/       sample specs
```

Planned packages: `libs/ears` (EARS printer, then a prose EARS importer into
the DSL), `libs/ontology` (AST → RDF/OWL), `libs/verify` (AST → SMT-LIB, z3 as
a pinned binary), `libs/codegen` (type emitters).

## Decisions

- **Rust** for the core. TypeScript only for a web UI, if one is needed.
- **Cargo builds everything.** For a Rust-only workspace it covers building,
  testing, linting, mutation testing, and coverage, so there is no second
  build system. Declare dependency versions once in the root
  `[workspace.dependencies]`; crates use `.workspace = true`.
- **Rust 1.99.1**, pinned in `rust-toolchain.toml` only.
- **The DSL is the only format logic runs on.** Prose EARS comes in through
  an importer and goes out through a printer. DSL clauses may be formal or
  quoted prose, so the importer never has to guess meaning.
- **Parser:** logos lexes, chumsky parses, ariadne renders. Every
  requirement and name carries a span: byte offsets into the UTF-8 source.
  A malformed `req { … }` block yields a diagnostic and parsing continues
  with the next one. Recovery skips flat to the next `}` or `req`, never by
  balancing braces, so a broken block cannot swallow later ones. Keep
  recovery iterative; recursive recovery made memory grow with each `{`. No
  lossless tree (rowan) until an LSP or formatter is a goal.
- **Diagnostics are the product.** `message` says what is wrong and `label`
  says what was expected at the span. Write them for spec authors, not for
  parser developers.
- **CLI help text comes from doc comments.** clap's derive turns `///` on
  commands and arguments into `--help` output, so write help there, not in
  `about = "..."` or `help = "..."` attributes. `apps/cli` enables
  `clippy::missing_docs_in_private_items`, so clippy fails when any item in
  that crate, including every command and argument, has no doc comment. The
  lint cannot reject an `about` or `help` attribute; that part is review.
- **Tests** are inline `#[cfg(test)]` modules. Each mutant is tested only
  against its own package's tests, so a library's tests must catch its
  mutants; tests in the CLI or server that call it do not count.
- **Mutation testing is the ratchet; coverage only reports.** cargo-mutants
  runs every mutant on every push. `mutants-baseline.txt` lists the mutants
  no test catches yet, as `<file>: <description>` without line and column,
  and may only shrink. `cargo xtask mutants` fails on a survivor that is not
  listed and on a listed line that no longer survives, so delete the line
  when your test kills it. It also fails unless cargo-mutants is exactly the
  pinned version and every tracked package is a workspace member, because
  either change alters which mutants exist. When a full run takes over 3
  minutes, switch the hook to `cargo mutants --in-diff` and run the full set
  on a schedule.
- **Each commit that loosens the gate says why.** `cargo xtask guard` compares
  every commit since the merge base on `origin/main` with its parent. A commit
  loosens the gate when `mutants-baseline.txt` gains a line, when it adds an
  exemption, or when it changes anything under `xtask/`, `.githooks/`, or
  `.cargo/`, which decide how mutants run. Such a commit needs its own
  `Ratchet-Exemption: <reason>` trailer; a trailer on another commit in the
  push does not count. Gate files are compared by blob, and may not be
  symlinks.
- **An exemption is any code cargo-mutants will not mutate.** In 27.1.0 that
  is code marked `mutants::skip` (also inside `cfg_attr`, with or without a
  leading `::`), functions with an attribute whose last path segment is
  `test`, `unsafe` functions, methods named `new`, whole `impl Default`
  blocks, `macro_rules!` bodies, and `include!`. `#[path]` on a module also
  counts, because it can load a file the guard does not read.
  `mutants::exclude_re` attributes count too; cargo-mutants honours them from
  the release after 27.1.0. None of these count inside `#[cfg(test)]` code or
  a package's own `tests/`, `benches/`, or `examples/`, which are never
  mutated. Each exemption is keyed by its package and the item it marks, so
  moving code within a package is free but swapping which function is
  skipped, or moving it to another package, is not. Every exemption needs a
  `// mutants: <reason>` comment on its line or the line above. Upgrade
  cargo-mutants (pinned in `.agents/setup` and `xtask/src/main.rs`) in its
  own commit with the trailer, because new versions add mutants.
- **Code inside macro calls is not mutated, and nothing flags it.** The
  arguments to `println!`, `vec!`, `assert!`, and every other macro call are
  invisible to cargo-mutants. Keep logic out of macro arguments: compute the
  value in a `let` first.
- **No CI yet.** `.githooks/pre-push` runs fmt, clippy, tests, the guard, and
  the mutation run. It refuses to run with uncommitted changes or untracked
  files, and refuses a push of any commit other than HEAD, because HEAD is
  what it tests. `.agents/setup` sets `core.hooksPath` in orbs; in any other
  clone, run `git config core.hooksPath .githooks` once. `--no-verify` skips
  the hook, Amp-hosted repositories have no server-side hooks, and the guard
  is built from the code it checks, so a commit can switch it off. An Amp
  schedule therefore checks `origin/main` every night at 02:00 London time:
  it runs `cargo xtask guard --all` and the full mutation run, and separately
  checks with plain git, not the repository's code, that every commit
  changing `xtask/`, `.githooks/`, or `.cargo/` has a trailer. It notifies
  the owner of any failure or new exemption. Approval of a trailer's reason
  is left to review once the project has a second contributor. The server
  runs in an Amp orb as a supervised service.
- **Estimate in agent time.** Give estimates as the agent's working time, kept
  apart from review and waiting on people, as a range with what drives its
  upper end. Base them on how long similar work in this repository took, from
  commit times and tool run lengths, not on how long a person would need.
  Record the actual time beside the estimate when the work lands.

## Commands

```sh
cargo build --workspace
cargo test --workspace
cargo fmt --check                       # cargo fmt to fix
cargo clippy --all-targets -- -Dwarnings
cargo xtask mutants                     # mutation run + baseline check (~80 s)
cargo xtask guard                       # commits since origin/main; --all for all history
cargo xtask coverage                    # per-file table, lcov + HTML in target/llvm-cov/
cargo run -p entail -- check examples/thermostat.entail
```

In an orb, run the server with:

```sh
cargo build --release -p entail-server
amp orb service start entail-server --command "$PWD/target/release/entail-server" --portal
```

The server listens on `$PORT` (default 8080). `POST /check` takes spec source
up to 1 MB; a body that is too large or not UTF-8 gets `{"error": "..."}`
with status 413 or 400.
