---
title: Architecture
description: How the entail workspace is laid out and why its core cannot do I/O.
---

entail is a Rust workspace organised by product area. It follows hexagonal layers, by directory, and `cargo xtask arch` enforces them.

| Directory | Role |
| --- | --- |
| `libs/dsl` | The lexer (logos), parser (chumsky), spanned syntax tree, and diagnostics. |
| `libs/check` | `check_project()`: parsing and every check across files, with a link from each name to its definition. |
| `libs/verify` | Formalising a requirement over one step, with each value as its leaves; the slots that hold each kind's instances; the evaluator; the SMT encoding; the contradiction, conflict, vacuity, and move searches; and `project::verify`, which asks them for every product of a whole project and words what they find, for the CLI and the playground. |
| `libs/diagram` | D2 text of the ontology, and of how each subject's state groups change: from the requirements as `formalize` reads them, or from what `can_move` in `libs/verify` asks the solver; and `project::diagrams`, which draws every diagram of a whole project, for the CLI and the playground. |
| `adapters/settings` | `entail.toml` read from its text: toml's errors and the `[project]` and `[products]` checks, in authors' words, for the CLI and both WebAssembly modules. It reads no files; it is an adapter because the `toml` crate needs `std`, which the core cannot use. The CLI adds the checks that need the disk: that each folder `[paths]` lists exists, and that ontology folders do not overlap. |
| `adapters/z3` | The Solver port, implemented by running `z3 -in`. |
| `apps/cli` | The `entail` binary: reads files, wires the adapters to the core, and prints with ariadne. Also `entail lsp`, and `entail diagram`, which writes `libs/diagram`'s text to files. |
| `apps/web` | `entail check` as WebAssembly for the site's online editor: a project in as JSON, each file's diagnostics and links out, with no file access. |
| `apps/play` | `entail verify` and `entail diagram` as WebAssembly for the playground: a project in as JSON, findings and each product's summary, or each diagram's D2 text, out. It imports one function, `solve`, through which the page's z3 answers each query, and reuses `entail-z3`'s input and answer parsing. |
| `xtask` | `cargo xtask`: the mutation ratchet, its guard, the architecture check, and coverage. |
| `fuzz` | The `check_file` fuzz target. |
| `editors/entail` | The TextMate grammar and the VS Code and JetBrains clients. |
| `site` | The user documentation. |
| `portal` | This developer portal. |

## The core does no I/O

Crates under `libs/` are the core. They are `#![no_std]` and `#![forbid(unsafe_code)]`, so they cannot touch files, the network, processes, the environment, threads, or the clock. They take data and return data. When the core needs an answer from outside, such as a solver's verdict, it defines a port as a trait, and an adapter implements it.

`cargo xtask arch` reads the resolved crate graph and every file rustc compiles for the core, and fails if a core crate depends on anything outside a short allowlist, has a build script, or names `std` outside its tests.

## The CLI owns I/O

The CLI asks the core what a file imports, reads those modules, and repeats. It then passes every file to the core sorted by real path, so which of two clashing items is flagged never depends on which files you named.
