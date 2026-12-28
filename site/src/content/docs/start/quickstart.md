---
title: Quickstart
description: Check and verify the example thermostat project, then break it on purpose.
---

The repository's `examples/` folder is a small project with a requirement for each EARS pattern. This page runs entail on it.

## Look at the project

```text
examples/
├── entail.toml
├── ontology/
│   ├── devices.onto.entail
│   └── thermostat.onto.entail
└── specs/
    └── thermostat.spec.entail
```

`entail.toml` marks the project. Ontology files, ending in `.onto.entail`, define terms. Spec files, ending in `.spec.entail`, hold requirements. Here is the `thermostat` module:

```entail
// The module `thermostat`, which builds on `devices`.
import devices

class Thermostat : Device "Wall-mounted controller"
class Message
class Reading : Message
class Error : Message
state Mode of Thermostat = Idle | Heating
state Power of Thermostat = On | Off
event ReadingArrives
event SensorFault
event Reset
feature Display
action log(Reading)
action show(Message)
action heat
action shut-down
```

And some of the spec's requirements:

```entail
import devices
import thermostat

// Ubiquitous. With no trigger, this is an invariant: every state meets it.
invariant THERM-001 { while Thermostat is Off the Thermostat shall be Idle }

// Event-driven, with an unchecked note.
#[note = "to the audit log"]
requirement THERM-002 { when ReadingArrives the Thermostat shall log Reading }

// A fault turns the Thermostat Off, and so Idle too.
requirement THERM-005 { when SensorFault the Thermostat shall be Off }
requirement THERM-006 { when SensorFault the Thermostat shall be Idle }
```

## Check it

```sh
cd examples/thermostat
entail check
```

`entail check` with no files checks every file in the project. It prints nothing and exits 0, because the example is valid.

## Break the language

Add a spec file with three mistakes, `specs/bad.spec.entail`:

```entail
import devices
import thermostat

requirement THERM-020 { when ReadingArrives where Display the Thermostat shall show Reading }
requirement THERM-021 { when ReadingArive the Thermostat shall log Reading }
#[note = "log every reading"]
requirement THERM-022 { when ReadingArrives the Thermostat shall }
```

`entail check` now exits 1 and prints each one:

```text
Error: conditions go in the order `where`, `while`, then `when` or `if`
   ╭─[ specs/bad.spec.entail:4:37 ]
   │
 4 │ req THERM-020 { when ReadingArrives where Display the Thermostat shall show Reading }
   │                 ──┬─                ──┬──
   │                   ╰──────────────────────── the `when` clause
   │                                       │
   │                                       ╰──── move this `where` clause before `when`
───╯
Error: `ReadingArive` is not defined
   ╭─[ specs/bad.spec.entail:5:22 ]
   │
 5 │ req THERM-021 { when ReadingArive the Thermostat shall log Reading }
   │                      ──────┬─────
   │                            ╰─────── expected an event
───╯
Error: a requirement must name its action
   ╭─[ specs/bad.spec.entail:6:58 ]
   │
 6 │ req THERM-022 { when ReadingArrives the Thermostat shall "log every reading" }
   │                                                          ─────────┬─────────
   │                                                                   ╰─────────── expected action name; a quoted note may follow it
───╯
```

Delete the file before you go on.

## Verify it

```sh
entail verify
```

`entail verify` checks the project first, then asks Z3 about each product. The example passes in both of its products:

```text
product `basic`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length
```

## Break the spec

Delete `THERM-006` from `specs/thermostat.spec.entail` and verify again:

```text
Error: `THERM-001` and `THERM-005` conflict on `SensorFault`
    ╭─[ specs/thermostat.spec.entail:11:5 ]
    │
 11 │ req THERM-001 { while Thermostat is Off the Thermostat shall be Idle }
    │     ────┬────
    │         ╰────── change one of these, or add an invariant that rules out this state, so that the system can answer `SensorFault`
    │
 32 │ req THERM-005 { when SensorFault the Thermostat shall be Off }
    │     ────┬────
    │         ╰────── conflicts with it
    │
    │ Note 1: from the state where Thermostat is Healthy, Thermostat is Heating and Thermostat is On
    │
    │ Note 2: in products `basic`, `with-display`
    │
    │ Note 3: `Thermostat` keeps `Heating`, because no requirement that applies from this state sets it on `SensorFault`
────╯
Warning: `THERM-009` was not checked for whether it can apply
    ╭─[ specs/thermostat.spec.entail:41:5 ]
    │
 41 │ req THERM-009 {
    │     ────┬────
    │         ╰────── it could not be checked in `with-display`, because of the conflict there; resolve it and verify again
────╯
product `basic`: a conflict
product `with-display`: a conflict
```

`entail verify` exits 1. A fault while the thermostat is Heating turns it Off. Nothing on `SensorFault` changes its Mode any more, so it stays Heating, and Off while Heating breaks the invariant `THERM-001`. Putting `THERM-006` back fixes it. The warning says entail could not ask whether `THERM-009`, which `SensorFault` also triggers, can apply in `with-display`, because of the conflict there. [Conflicts](/verify/conflicts/) explains each kind of finding and how to fix it.
