---
title: Command line
description: The entail check, verify, and lsp commands, their options, and exit codes.
---

```text
entail <COMMAND>

Commands:
  check   Parse and check spec and ontology files, printing every problem found
  verify  Look for conflicts between requirements, and for requirements that can never apply, with the z3 solver
  lsp     Run a language server on standard input and output, for editors
```

`entail help <command>` and `entail <command> --help` print the full help.

## entail check

```text
entail check [--format human|json] [FILES]...
```

Without files, checks every file in the project: the folders `entail.toml` lists, which is looked for in the current folder and then in each parent. With files, each ending in `.onto.entail` or `.spec.entail`, checks those and reports only on them, after loading every module they import.

| Option | Default | Meaning |
| --- | --- | --- |
| `--format human` | yes | A readable report on standard error, with the source of each problem. |
| `--format json` | | One JSON document on standard output. See [JSON output](/reference/json/). |

Exits 0 when everything is valid, and 1 when it finds a problem.

## entail verify

```text
entail verify [--format human|json] [--timeout SECONDS] [--slots N]
```

Verifies the whole project around the current folder, after checking it as `entail check` does; it stops if that finds a problem. Runs Z3 5.5.0: the program `ENTAIL_Z3` names, else the one a release installed beside entail, else `z3` on `PATH`; see [Install](/start/install/#which-z3-verify-runs). [What verify checks](/verify/overview/) explains its questions.

| Option | Default | Meaning |
| --- | --- | --- |
| `--format human` | yes | A readable report on standard error. |
| `--format json` | | One JSON document on standard output. See [JSON output](/reference/json/#entail-verify). |
| `--timeout SECONDS` | `60` | The most seconds Z3 may take over one query, after which the question counts as undecided. `0` means no limit. |
| `--slots N` | `3` | The most instances of each kind, an object a list holds, that a check covers: every tree up to that many is checked. See [Trees and slots](/verify/trees/). |

Exits 1 on a conflict, a contradiction, or a requirement that can never apply. If the project fails `entail check`, it prints the check's report instead and exits 1.

## entail lsp

```text
entail lsp
```

Runs a language server on standard input and output. Editors start it; see [Editor support](/tools/editors/). It publishes `entail check`'s diagnostics for each open file's project and answers go-to-definition.
