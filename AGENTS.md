# entail

entail specifies, validates, and records project specifications. Authors write
requirements in the entail DSL, which follows the EARS patterns (ubiquitous,
`when`, `while`, `if … then`, `where`). Every check runs on the DSL. Later
stages turn it into an RDF/OWL ontology, verify it with Z3, and generate types
for TypeScript, Rust, and Java.

## Layout

The tree is organised by product area, not by language. A package declares its
language in its own `BUILD.bazel`, so code in a new language goes next to the
code it relates to.

```text
apps/cli/       `entail` binary: `entail check <files>`, printed with ariadne
apps/server/    axum HTTP server: POST /check returns {"diagnostics": [...]}
libs/dsl/       logos lexer, chumsky parser, spanned AST, Diagnostic
libs/check/     check_source(): parse + checks; the CLI and server both call it
examples/       sample specs
```

Planned packages: `libs/ears` (EARS printer, then a prose EARS importer into
the DSL), `libs/ontology` (AST → RDF/OWL), `libs/verify` (AST → SMT-LIB, z3 as
a pinned binary), `libs/codegen` (type emitters).

## Decisions

- **Rust** for the core. TypeScript only for a web UI, if one is needed.
- **Bazel 9 with bzlmod** (`MODULE.bazel`), pinned in `.bazelversion` and run
  through Bazelisk. `rules_rust` provides the toolchain.
- **Cargo is the source of truth for dependencies.** crate_universe reads
  `Cargo.toml` and `Cargo.lock`, so `cargo` and rust-analyzer work as usual.
  Declare versions once in the root `[workspace.dependencies]`. BUILD files
  use `all_crate_deps()` for third-party crates and name workspace crates
  (`//libs/dsl`) explicitly.
- **Rust 1.99.1**, pinned in both `MODULE.bazel` and `rust-toolchain.toml`.
  Keep them equal. rules_rust 0.75 ships checksums for this version only.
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
- **Lint and format use rules_rust's clippy and rustfmt.** aspect_rules_lint
  was tried and dropped: under Bazel 9 its rules_go dependency fails to load,
  and it pulls in JVM and Node rule sets. Revisit it when a second language
  arrives.
- **CLI help text comes from doc comments.** clap's derive turns `///` on
  commands and arguments into `--help` output, so write help there, not in
  `about = "..."` or `help = "..."` attributes. `apps/cli` enables
  `clippy::missing_docs_in_private_items`, so `--config=lint` fails when any
  item in that crate, including every command and argument, has no doc
  comment. The lint cannot reject an `about` or `help` attribute; that part
  is review.
- **Versions live in two places for binaries.** rules_rust does not read
  `Cargo.toml`, so a `rust_binary` that prints its version sets `version` in
  `BUILD.bazel` to match `Cargo.toml`.
- **Tests** are inline `#[cfg(test)]` modules, run by `rust_test`.
- **No deployment or CI yet.** The server runs in an Amp orb as a supervised
  service. `.agents/setup` installs Bazelisk and the pinned Rust toolchain
  in new orbs. `.bazelignore` keeps `.amp/` and `target/` out of `//...`.

## Commands

```sh
bazel build //...                 # build everything
bazel test //...                  # tests, including //:rustfmt_test
bazel build --config=lint //...   # clippy, warnings are errors
bazel run @rules_rust//:rustfmt   # format all Rust targets
bazel-bin/apps/cli/entail check examples/thermostat.entail
```

`cargo test`, `cargo fmt`, and `cargo clippy --all-targets -- -Dwarnings`
also work and use the same toolchain, including rustfmt. After changing dependencies, run `cargo update -w` and then
`bazel build //...`. Add new Rust targets to `//:rustfmt_test` in the root
`BUILD.bazel`.

In an orb, run the server with:

```sh
bazel build //apps/server
amp orb service start entail-server --command "$PWD/bazel-bin/apps/server/server" --portal
```

The server listens on `$PORT` (default 8080). `POST /check` takes spec source
up to 1 MB; a body that is too large or not UTF-8 gets `{"error": "..."}`
with status 413 or 400.
