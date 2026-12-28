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
          "message": "`ReadingArive` is not defined",
          "label": "expected an event",
          "span": { "start": 141, "end": 153 },
          "line": 5, "column": 22, "end_line": 5, "end_column": 34,
          "related": []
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
  "products": [
    { "name": "basic", "features": [], "conflict": "found" },
    { "name": "with-display", "features": ["Display"], "conflict": "found" }
  ],
  "files": [
    {
      "path": "specs/extra.spec.entail",
      "findings": [
        {
          "severity": "error",
          "message": "`THERM-030` and `THERM-011` conflict on `Reset`",
          "label": "change one of these, or add an invariant that rules out this state, so that the system can answer `Reset`",
          "span": { "start": 22, "end": 31 },
          "line": 2, "column": 5, "end_line": 2, "end_column": 14,
          "related": [
            {
              "path": "specs/thermostat.spec.entail",
              "label": "conflicts with it",
              "span": { "start": 2318, "end": 2327 },
              "line": 54, "column": 5, "end_line": 54, "end_column": 14
            }
          ],
          "notes": [
            "from the state where Thermostat is Healthy, Thermostat is Idle and Thermostat is On",
            "in products `basic`, `with-display`"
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
          "label": "it could not be checked in `basic`, `with-display`, because of the conflict there; resolve it and verify again",
          "span": { "start": 2374, "end": 2383 },
          "line": 55, "column": 5, "end_line": 55, "end_column": 14,
          "related": [],
          "notes": []
        }
      ]
    }
  ]
}
```

This is the whole output after adding `requirement THERM-030 { when Reset the Thermostat shall be Off }` to the example, in `specs/extra.spec.entail`.

| Field | Meaning |
| --- | --- |
| `products[].name` | The product's name, or `null` for the one product with every feature. |
| `products[].features` | Its features, sorted. |
| `products[].conflict` | `"none"`, `"found"`, `"unknown"` when none was found but none proven, or `"empty"` when it has no requirement to check. |
| `files` | Each file with findings, sorted by path. |
| `files[].findings` | Diagnostics as above, plus `severity` (`"error"` or `"warning"`) and `notes`, such as the state a conflict starts from and each state that keeps its value because no requirement sets it. |

A conflict's message names its event, as in "`A` and `B` conflict on `E`"; invariants that no state meets "contradict".

If the project fails `entail check`, `entail verify --format json` prints the check's document instead.
