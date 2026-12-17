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
- **Cargo builds everything.** Bazel was removed: it duplicated what Cargo
  does for a Rust-only workspace and made mutation testing depend on a
  third-party rule. Declare dependency versions once in the root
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
  when your test kills it. When a full run takes over 3 minutes, switch the
  hook to `cargo mutants --in-diff` and run the full set on a schedule.
- **Loosening the gate needs a reason in history.** `cargo xtask guard` fails
  when, compared with the merge base on `origin/main`, `mutants-baseline.txt`
  gained a line, Rust sources gained a `mutants::skip` or
  `mutants::exclude_re` attribute, or `.cargo/mutants.toml` changed, unless a
  commit in the push has a `Ratchet-Exemption: <reason>` trailer. Every such
  attribute also needs a `// mutants: <reason>` comment on its line or the
  line above. Upgrade cargo-mutants (pinned in `.agents/setup`) in its own
  commit with the trailer, because new versions add mutants.
- **No CI yet.** `.githooks/pre-push` runs fmt, clippy, tests, the guard, and
  the mutation run; `.agents/setup` sets `core.hooksPath`. `--no-verify`
  skips it, so the hook is a default, not a guarantee. The server runs in an
  Amp orb as a supervised service.

## Commands

```sh
cargo build --workspace
cargo test --workspace
cargo fmt --check                       # cargo fmt to fix
cargo clippy --all-targets -- -Dwarnings
cargo xtask mutants                     # mutation run + baseline check (~50 s)
cargo xtask guard                       # gate no looser than origin/main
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
