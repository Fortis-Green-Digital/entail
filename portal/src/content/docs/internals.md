---
title: How entail works
description: How the parser recovers from errors, and how entail verify shrinks and double-checks each conflict it reports.
---

These internals decide what users see: how many problems one run reports, and why every conflict entail reports is real. The user documentation's "What verify checks" and "Conflicts" pages describe the results; this page describes how entail gets them.

## The parser recovers item by item

A file is a flat list of items, each starting with its own keyword: `import`, `requirement`, `invariant`, `class`, `action`, `state`, `event`, or `feature`, or with `#` for an attribute, which the pass after parsing attaches to the next requirement. A malformed item gives a diagnostic, and parsing continues with the next item.

Recovery skips flat to the next `}` or item keyword, never by balancing braces, so a broken block never swallows the ones after it. It stays iterative, because recursive recovery made memory grow with each `{`.

## Verify shrinks each conflict

When Z3 finds a conflict, `entail verify` shrinks it before reporting it. Pinned to the same state and event, it drops each requirement in turn and keeps it out if the rest still conflict. When Z3 cannot decide whether a requirement is needed, entail keeps it and adds a note:

```text
the solver could not decide whether `THERM-011` is needed
```

Then it frees each state group in turn. A finding names the groups whose value the frame rule kept and so blocked the step, as in:

```text
`Thermostat` keeps `Heating`, because no requirement that applies from this state sets it on `SensorFault`
```

Contradictions shrink the same way, dropping each invariant in turn.

## Verify double-checks each conflict

Before reporting a conflict, entail checks the step Z3 found against its own evaluator, `evaluate` in `libs/verify`. The step must keep one value per state group, meet the invariants, and hold only its event. Then entail asks Z3 again, pinned to that state and event, for any behaviour that meets every requirement, and that query must find none.

The SMT encoding itself is tested against `evaluate`, never ported from another formula. Its tests enumerate every step over two groups, two events, an action, and a feature, and compare each requirement of a pool. `conflict`'s tests compare it with a brute-force search over the same steps.
