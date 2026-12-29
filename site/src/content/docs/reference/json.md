---
title: JSON output
description: The JSON documents entail check and entail verify print with --format json.
---

With `--format json`, both commands print one JSON document on standard output, for tools and CI.

## Diagnostics

Every diagnostic has these fields:

| Field | Meaning |
| --- | --- |
| `message` | What is wrong. |
| `label` | What was expected at the span. |
| `span` | Byte offsets into the UTF-8 source. |
| `line`, `column` | Where the span starts, counted from 1. |
| `end_line`, `end_column` | Where it ends. `end_column` is just past the span's last character. |
| `related` | Other places, in any file, that explain it, such as where an ID was first used. Always present, often empty. Each has its own `path`, `label`, `span`, and line and column fields. |

Columns count characters, not bytes, and only `\n` ends a line.

## entail check

```json
{
  "files": [
    {
      "path": "specs/bad.spec.entail",
      "diagnostics": [
        {
          "message": "`reding` is not an event of this file's subject",
          "label": "declare it with `on reding()` in the subject's block, or write `Owner.reding` for another object's event or action",
          "span": { "start": 162, "end": 168 },
          "line": 5, "column": 30, "end_line": 5, "end_column": 36,
          "related": [
            {
              "path": "ontology/thermostat.onto.entail",
              "label": "the object is defined here",
              "span": { "start": 709, "end": 719 },
              "line": 15, "column": 8, "end_line": 15, "end_column": 18
            }
          ]
        }
      ]
    }
  ]
}
```

This is the second of the three diagnostics for the quickstart's `specs/bad.spec.entail`, shown alone. `files` has an entry for each file reported on, sorted by path: its `path`, and its `diagnostics` or a read `error`.

## entail verify

```json
{
  "slots": {},
  "products": [
    { "name": "basic", "components": [], "pins": { "Thermostat.market": "US" }, "conflict": "found" },
    { "name": "eu", "components": [], "pins": { "Thermostat.market": "EU" }, "conflict": "found" },
    { "name": "with-display", "components": ["Display"], "pins": {}, "conflict": "found" }
  ],
  "files": [
    {
      "path": "specs/extra.spec.entail",
      "findings": [
        {
          "severity": "error",
          "message": "`THERM-030` and `THERM-011` conflict on `Thermostat.reset`",
          "label": "change one of these, or add an invariant that rules out this state, so that the system can answer `Thermostat.reset`",
          "span": { "start": 49, "end": 58 },
          "line": 3, "column": 13, "end_line": 3, "end_column": 22,
          "related": [
            {
              "path": "specs/thermostat.spec.entail",
              "label": "conflicts with it",
              "span": { "start": 2319, "end": 2328 },
              "line": 53, "column": 13, "end_line": 53, "end_column": 22
            }
          ],
          "notes": [
            "from the state where Thermostat is Healthy, Thermostat is Idle and Thermostat is On",
            "in products `basic`, `eu`, `with-display`"
          ]
        }
      ]
    },
    {
      "path": "specs/thermostat.spec.entail",
      "findings": [
        {
          "severity": "warning",
          "message": "`THERM-012` was not checked for whether it can apply",
          "label": "it could not be checked in `basic`, `eu`, `with-display`, because of the conflict there; resolve it and verify again",
          "span": { "start": 2383, "end": 2392 },
          "line": 54, "column": 13, "end_line": 54, "end_column": 22,
          "related": [],
          "notes": []
        }
      ]
    }
  ]
}
```

This is the whole output after adding `requirement THERM-030 { when reset the Thermostat shall be Off }` to the example, in `specs/extra.spec.entail`, after `import thermostat` and `subject Thermostat`.

| Field | Meaning |
| --- | --- |
| `slots` | The most instances of each kind each check covers, by the kind's name, such as `{ "File": 3, "Folder": 3 }` for the drive. Empty with no lists. |
| `products[].name` | The product's name, or `null` for the one product with every optional component. |
| `products[].components` | Its optional components, sorted. |
| `products[].pins` | Each `const` group it pins, as `Owner.group`, with its value. |
| `products[].conflict` | `"none"`, `"found"`, `"unknown"` when none was found but none proven, or `"empty"` when it has no requirement to check. |
| `files` | Each file with findings, sorted by path. |
| `files[].findings` | Diagnostics as above, plus `severity` (`"error"` or `"warning"`) and `notes`, such as the state a conflict starts from, where each instance sits and which one receives the event, the value of each product setting it starts from, and each state that keeps its value because no requirement sets it. |

A conflict's message names its event, as in "`A` and `B` conflict on `E`"; invariants that no state meets "contradict".

If the project fails `entail check`, `entail verify --format json` prints the check's document instead.
