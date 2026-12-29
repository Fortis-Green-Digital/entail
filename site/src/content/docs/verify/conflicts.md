---
title: Conflicts
description: Contradictions, conflicts on an event, states that keep their value, and requirements that can never apply, with how to fix each.
---

`entail verify` reports invariants that contradict, conflicts on an event, and requirements that can never apply, plus a few warnings. A contradiction or a conflict names the smallest set of requirements involved, so you know which to change.

## Invariants that contradict

When no state meets every invariant, no run can start. entail drops each invariant in turn to find a smallest set that still contradicts:

```entail
invariant THERM-031 { the Thermostat shall be Off }
invariant THERM-032 { the Thermostat shall be On }
```

```text
Error: `THERM-031` and `THERM-032` contradict
   ╭─[ specs/extra.spec.entail:3:11 ]
   │
 3 │ invariant THERM-031 { the Thermostat shall be Off }
   │           ────┬────
   │               ╰────── change one of these, so that some state meets them all
 4 │ invariant THERM-032 { the Thermostat shall be On }
   │           ────┬────
   │               ╰────── contradicts it
   │
   │ Note: in products `basic`, `eu`, `with-display`
───╯
```

Every other requirement then gets a warning that it was not checked for whether it can apply, since no run can start.

With lists, entail asks twice: over every tree, and with at least one instance of each kind the product can hold. Two invariants such as `each Folder shall be ReadOnly` and `each Folder shall be Writable` are both met by a drive with no folders, so only the second question finds that they contradict.

## Conflicts on an event

A conflict is a state that meets the invariants and an event from it that the system cannot answer: every choice of actions and next state breaks some requirement. The state and the event are the environment's; the actions and the next state are the system's.

```entail
requirement THERM-011 { when reset the Thermostat shall be On }
requirement THERM-030 { when reset the Thermostat shall be Off }
```

```text
Error: `THERM-030` and `THERM-011` conflict on `Thermostat.reset`
    ╭─[ specs/extra.spec.entail:3:13 ]
    │
  3 │ requirement THERM-030 { when reset the Thermostat shall be Off }
    │             ────┬────
    │                 ╰────── change one of these, or add an invariant that rules out this state, so that the system can answer `Thermostat.reset`
    │
    ├─[ specs/thermostat.spec.entail:53:13 ]
    │
 53 │ requirement THERM-011 { when reset the Thermostat shall be On }
    │             ────┬────
    │                 ╰────── conflicts with it
    │
    │ Note 1: from the state where Thermostat is Healthy, Thermostat is Idle and Thermostat is On
    │
    │ Note 2: in products `basic`, `eu`, `with-display`
────╯
```

A conflict names its event as `Owner.name`. With lists, more notes say where each instance sits and which one receives the event, and a note names the value of a product setting the conflict starts from. [Lists and instances](/guides/instances/#verify-checks-every-tree-up-to-a-size) shows one.

The first note is the state the conflict starts from. When a requirement only conflicts with another in some states, you can fix it by adding an invariant that rules that state out, instead of changing either requirement.

A conflict names only the requirements it needs: take any one out, and the rest can answer the event. When Z3 cannot decide whether a requirement is needed, entail keeps it and adds a note: "the solver could not decide whether `THERM-011` is needed".

## States that keep their value

A state keeps its value through a step unless a requirement that applies in the step sets it. A conflict caused by that names the state:

```text
Error: `THERM-001` and `THERM-005` conflict on `Thermostat.sensorFault`
    ╭─[ specs/thermostat.spec.entail:11:11 ]
    │
 11 │ invariant THERM-001 { while Thermostat is Off the Thermostat shall be Idle }
    │           ────┬────
    │               ╰────── change one of these, or add an invariant that rules out this state, so that the system can answer `Thermostat.sensorFault`
    │
 32 │ requirement THERM-005 { when sensorFault the Thermostat shall be Off }
    │             ────┬────
    │                 ╰────── conflicts with it
    │
    │ Note 1: from the state where Thermostat is Healthy, Thermostat is Heating and Thermostat is On
    │
    │ Note 2: in products `basic`, `eu`, `with-display`
    │
    │ Note 3: `Thermostat` keeps `Heating`, because no requirement that applies from this state sets it on `Thermostat.sensorFault`
────╯
```

The fix is usually a requirement that sets the state on that event, here `when sensorFault the Thermostat shall be Idle`. The same goes for each instance of a kind, and for who is on a reference list, as in "`User 2` keeps `in allowed of Door`". [Steps and state](/guides/steps/#states-keep-their-value) explains the rule.

## Requirements that can never apply

A requirement applies in a step when its event happens, its `while` states held before it, and the product meets its `where` conditions. In each product, Z3 asks whether each requirement can apply in some step, from a state that meets the invariants, in which every requirement holds. If not, it holds only vacuously: its `while` states may never hold together, or the invariants rule them out.

```entail
requirement THERM-033 { while Thermostat is Off and Thermostat is Heating when reset the Thermostat shall log Reading }
```

```text
Error: `THERM-033` can never apply
   ╭─[ specs/extra.spec.entail:3:13 ]
   │
 3 │ requirement THERM-033 { while Thermostat is Off and Thermostat is Heating when reset the Thermostat shall log Reading }
   │             ────┬────
   │                 ╰────── it should apply in some step that meets the others, from a state that meets every invariant; check its `while` states, trigger, and `where` components
───╯
```

A requirement that can never apply in any product that has it fails `entail verify`.

A conflict can keep a requirement from being asked: in a product whose invariants contradict, or when its own event conflicts there and Z3 finds it cannot apply, since the conflict may be why. entail then warns that it was not checked, unless the requirement is part of the conflict:

```text
Warning: `THERM-012` was not checked for whether it can apply
    ╭─[ specs/thermostat.spec.entail:54:13 ]
    │
 54 │ requirement THERM-012 { when reset the Thermostat shall be Healthy }
    │             ────┬────
    │                 ╰────── it could not be checked in `basic`, `eu`, `with-display`, because of the conflict there; resolve it and verify again
────╯
```

When Z3 could not decide a conflict check whose conflict would also keep a requirement from applying, the `can never apply` error adds a note:

```text
wherever it was asked, the solver could not decide a conflict check whose conflict would also keep it from applying
```

## Warnings

Warnings do not fail `entail verify`. Each names one requirement and says what to do:

| Warning | When | What to do |
| --- | --- | --- |
| `was not checked for whether it can apply` | A conflict in each product that has it kept it from being asked, as above. | Resolve the conflict and verify again. |
| `can never apply where it could be checked` | It can never apply in the products where it was asked, and a conflict kept it from being asked in the others. | Resolve the conflict; it may then apply there. |
| `may never apply` | Z3 could not decide whether it can ever apply within `--timeout`. | Verify again with a longer `--timeout`. |
| `is in no product` | No product in `[products]` has all its `where` components and pins that meet its `where` states, so nothing checks it. | List such a product. See [Products](/guides/products/#requirements-in-no-product). |
| `no conflict found, but none proven` (in the product summary) | Z3 could not settle a contradiction or conflict question within `--timeout`. | Verify again with a longer `--timeout`. |

