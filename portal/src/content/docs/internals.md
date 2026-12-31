---
title: How entail works
description: How the parser recovers from errors, how entail verify reads values, instances, and memberships, and how it shrinks and double-checks each conflict it reports.
---

These internals decide what users see: how many problems one run reports, what a proof covers, and why every conflict entail reports is real. The user documentation's "What verify checks" and "Conflicts" pages describe the results; this page describes how entail gets them.

## The parser recovers item by item

A file is a flat list of items, each starting with its own keyword: `import`, `requirement`, `invariant`, `object`, `enum`, `union`, or `subject`, or with `#` for an attribute, which the pass after parsing attaches to the item after it. A malformed item gives a diagnostic, and parsing continues with the next item.

Recovery skips flat to the next `}`, item keyword, or `#`, never by balancing braces, so a broken block never swallows the ones after it. An object's block is one item, and its properties sit one level down and never open a block of their own: a broken property skips to the next property start (`#`, `on`, `has`, `input`, `const`, or a name followed by `:`, `?`, `(`, or `=`), the block's `}`, or an item keyword. Recovery stays iterative, because recursive recovery made memory grow with each `{`.

## The parser reads the words that only aid reading

`the`, commas, and `its` leave nothing in the syntax tree but the span of `the`, which `Value`, `Reach`, and `EventName` keep as an `Article` so the check can report `the` before a value: whether an action's argument is a value or an instance depends on the ontology, which the parser cannot see. Where only a value may stand, after `is`, as `and Value`, and after `shall be`, the parser reports `the` itself, with the check's message. `and Idle` after a state, or `and not in denied of the Door`, becomes a second `StateCondition` that copies the subject, its span included, and the check resolves a subject once per span, so a problem with it shows once. The parser refuses the shorthand after a quantifier or a scope, where the second state would be about another instance.

`a` and `an` become a quantifier by clause: `some` in a `while` state and a `shall be` value, `one` before an action's argument, an `add` or `remove` member, or a response's subject. The quantifier takes the span of `a`, and `Article::A` sits at the same span, so `Value::quantifier_word` and `Reach::quantifier_word` give back the word written, and every message that names a quantifier quotes it. A state or membership response refuses `a` before its subject with the message it gives `one`, and a single object refuses it as it refuses any quantifier. Before a trigger's argument the parser keeps `a`, or a quantifier, in `EventName`, and the check refuses it once it knows what the argument names, with a label of `the X` before an instance and "remove `a`" before a value. The rest of the verifier sees only `some` and `one`.

## The checker's walks stay linear

`libs/check` resolves names across every file it is given, then checks the ontology: components form a forest, lists make kinds, a union's objects are all kinds or none, and each scope follows lists that connect its kinds. Every walk is iterative, with memory linear in the input, because deep chains are the fuzzer's easiest way past its bound of 1024 bytes of memory per input byte. A diagnostic that can repeat at every reference names only text written at that reference, so many references cannot make the output grow with the square of the input.

## Verify reads only what can happen

`formalize` turns each checked requirement into facts over one step, and the rest of the verifier sees only those facts:

- **Leaves.** Only the most specific values happen, so a value with kinds below it becomes the `or` of its leaves (`Kinds`, `kinds()`), and a response says how many it needs.
- **Pins.** The CLI applies a product's pins before encoding: each pinned `const` group keeps only the leaves its value covers, and a requirement whose `where` keeps none is not in the product.
- **Instances.** A kind's instances sit in numbered slots, `Folder 1` up, fixed for the step: each is absent, or present in a list of its parent. Every quantifier, scope, one-value check, and frame covers present slots only. A kind that holds itself numbers its slots parents first, so `Folder 2` may sit in `Folder 1` but not the other way round, which rules out cycles. `--slots` sets how many slots each kind gets. [Slots and trees](/slots/) explains the layout and its encoding.
- **Memberships.** A user's membership of a reference list is a state of the user, `in allowed of Door` or `not in allowed of Door`, with one two-valued group per list. The frame rule, the one-value check, binding, and quantifiers treat it as they treat any state. A scope over the list reads membership in the pre-state, or at each tick for an invariant.

## Verify shrinks each conflict

When Z3 finds a conflict, `entail verify` shrinks it before reporting it. Pinned to the same state and event, it drops each requirement in turn and keeps it out if the rest still conflict. When Z3 cannot decide whether a requirement is needed, entail keeps it and adds a note:

```text
the solver could not decide whether `THERM-011` is needed
```

Then it frees each state group in turn, per instance. A finding names the groups whose value the frame rule kept and so blocked the step, as in:

```text
`Thermostat` keeps `Heating`, because no requirement that applies from this state sets it on `Thermostat.sensorFault`
```

Contradictions shrink the same way, dropping each invariant in turn. With kinds, `contradiction` asks twice: over every tree, and with an instance of each kind the product can hold, because no instances meet every invariant about them.

## Verify double-checks each conflict

Before reporting a conflict, entail checks the step Z3 found against its own evaluator, `evaluate` in `libs/verify`. The step must keep one value per state group, meet the invariants, and hold only its event. Then entail asks Z3 again, pinned to that state and event, for any behaviour that meets every requirement, and that query must find none.

The SMT encoding itself is tested against `evaluate`, never ported from another formula. Each test universe enumerates every step over a small model and compares each requirement of a pool:

| Universe | Covers |
| --- | --- |
| Two groups | Two state groups, two events, an action, and a component. |
| Values with kinds | Five leaves at each tick and an action done with three kinds of one value, so `one` differs from "some but not each". |
| Trees | Two folder slots, each absent or in one of two lists, with scopes, events a folder receives, and per-instance frames. |
| Cars | A dispatcher that sends cars, for actions that take an instance and actions that trigger requirements. |
| Memberships | Two users on a door's two reference lists at both ticks, with scopes over a list. |

`conflict`'s tests compare it with a brute-force search over the same steps. The brute-force solver tries every assignment of a query's constants, so the membership universe gives it only one list.
