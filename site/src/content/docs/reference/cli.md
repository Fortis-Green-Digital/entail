---
title: Command line
description: The entail check, verify, diagram, and lsp commands, their options, and exit codes.
---

```text
entail <COMMAND>

Commands:
  check    Parse and check spec and ontology files, printing every problem found
  verify   Look for conflicts between requirements, and for requirements that can never apply, with the z3 solver
  diagram  Write D2 diagrams of the project around the current directory
  lsp      Run a language server on standard input and output, for editors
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

## entail diagram

```text
entail diagram [--out FOLDER] [--solve] [--timeout SECONDS] [--slots N]
```

Writes [D2](https://d2lang.com) diagrams of the whole project around the current folder, after checking it as `entail check` does; it stops if that finds a problem. It prints the path of each file it writes:

- `ontology.d2`, a class diagram of the objects, enums, and unions. A diamond marks a component or an owning list, a dashed line an optional component or a reference list, and a finely dashed line a state group's enum or an action's argument.
- `<Subject>.states.d2` for each subject whose states a requirement names, with a box for each state group. Each requirement with a trigger and a `shall be` response draws an arrow from each value its `while` clause allows to each value it sets. The arrow is labelled with the trigger, the other conditions in brackets, and the requirement's ID. A value stands for the kinds below it, as `entail verify` reads it. Invariants are listed below the boxes.

An arrow shows what one requirement allows, not what the others let happen: `LIFT-012` draws `OutOfService` to `Busy` even though `LIFT-002` never sends an unavailable car. A value with no arrow out keeps its value through every step.

With `--solve`, it also writes a diagram that Z3 draws for each product, with the product's components and pins, as `entail verify` checks it: `<Subject>.<product>.steps.d2` for each product `[products]` lists, or `<Subject>.steps.d2` for the product with every optional component when it lists none. A product draws only the subjects it has, and a requirement it leaves out draws nothing there. An arrow appears only when some step can make that move while every requirement holds, starting from any state that meets the invariants. Each line of its label is an event that can start such a step, or `no event`, followed by the requirements that set the state in the step Z3 found. A value that no state meeting the invariants can hold is faded and dashed. A move Z3 could not decide ends in `?`, and an arrow with only such moves is dashed. In the lifts example, the `OutOfService` to `Busy` arrow disappears, and `Idle` to `Busy` appears on every event and with none, because nothing stops the dispatcher sending an idle car unprompted.

| Option | Default | Meaning |
| --- | --- | --- |
| `--out FOLDER` | `diagrams` | The folder to write into, created if needed. Files already there are overwritten. |
| `--solve` | | Also write the `.steps.d2` diagrams, with Z3. |
| `--timeout SECONDS` | `60` | With `--solve`, the most seconds Z3 may take over one move, after which it counts as undecided. `0` means no limit. |
| `--slots N` | `3` | With `--solve`, the most instances of each kind a step may hold. |

Render a file with `d2 diagrams/ontology.d2`, which writes an SVG beside it. [Diagrams](/tools/diagrams/) shows each kind and how to read it. Exits 1 if the project fails `entail check`, a file cannot be written, or Z3 cannot be run.

## entail lsp

```text
entail lsp
```

Runs a language server on standard input and output. Editors start it; see [Editor support](/tools/editors/). It publishes `entail check`'s diagnostics for each open file's project and answers go-to-definition.
