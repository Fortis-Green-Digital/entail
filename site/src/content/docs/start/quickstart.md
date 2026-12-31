---
title: Quickstart
description: Check and verify the example thermostat project, then break it on purpose.
---

The repository's `examples/thermostat/` folder is a small project with a requirement for each EARS pattern. This page runs entail on it.

## Look at the project

```text
examples/thermostat/
├── entail.toml
├── ontology/
│   ├── devices.onto.entail
│   └── thermostat.onto.entail
└── specs/
    ├── display.spec.entail
    └── thermostat.spec.entail
```

`entail.toml` marks the project and lists the products that ship. Ontology files, ending in `.onto.entail`, define terms. Spec files, ending in `.spec.entail`, hold requirements. Here is the `thermostat` module:

```entail
// The module `thermostat`, which builds on `devices`.
import devices

enum Message = Reading | Error
enum Message.Error = SensorError

#[description = "Wall-mounted controller"]
object Thermostat {
  health: Health
  mode = Idle | Heating
  power = On | Off
  const market = EU | US
  on reading()
  on sensorFault()
  on reset()
  log(Message)
  heat()
  shutDown()
  has display?: Display
}

object Display {
  show(Message)
}
```

Each property's shape says what it is. `health: Health` and `mode = Idle | Heating` are state groups, `on reading()` is an event the thermostat receives, `log(Message)` is an action, and `has display?: Display` is a component that only some products ship. [Ontology](/guides/ontology/) explains each one.

And some of the spec's requirements:

```entail
import thermostat
subject Thermostat

// Ubiquitous. An invariant has no trigger: every state meets it.
invariant THERM-001 { while the Thermostat is Off, the Thermostat shall be Idle }

// Event-driven, with an unchecked note in an attribute.
#[note = "to the audit log, within 1 s"]
requirement THERM-002 { when reading, the Thermostat shall log a Reading }

// A fault turns the Thermostat Off, and so Idle too.
requirement THERM-005 { when sensorFault, the Thermostat shall be Off }
requirement THERM-006 { when sensorFault, the Thermostat shall be Idle }
```

`subject Thermostat` says which object the file's requirements are about. A short trigger such as `when reading` names one of its events.

## Check it

```sh
cd examples/thermostat
entail check
```

`entail check` with no files checks every file in the project. It prints nothing and exits 0, because the example is valid.

## Break the language

Add a spec file with three mistakes, `specs/bad.spec.entail`:

```entail
import thermostat
subject Thermostat

requirement THERM-020 { when reading where Thermostat is EU the Thermostat shall log Reading }
requirement THERM-021 { when reding the Thermostat shall log Reading }
requirement THERM-022 { when reading the Thermostat shall "log every reading" }
```

`entail check` now exits 1 and prints each one:

```text
Error: conditions go in the order `where`, `while`, then `when` or `if`
   ╭─[ specs/bad.spec.entail:4:38 ]
   │
 4 │ requirement THERM-020 { when reading where Thermostat is EU the Thermostat shall log Reading }
   │                         ──┬─         ──┬──
   │                           ╰───────────────── the `when` clause
   │                                        │
   │                                        ╰──── move this `where` clause before `when`
───╯
Error: `reding` is not an event of this file's subject
    ╭─[ specs/bad.spec.entail:5:30 ]
    │
  5 │ requirement THERM-021 { when reding the Thermostat shall log Reading }
    │                              ───┬──
    │                                 ╰──── declare it with `on reding()` in the subject's block, or write `Owner.reding` for another object's event or action
    │
    ├─[ ontology/thermostat.onto.entail:15:6 ]
    │
 15 │ object Thermostat {
    │        ─────┬────
    │             ╰────── the object is defined here
────╯
Error: a requirement must name its action
   ╭─[ specs/bad.spec.entail:6:59 ]
   │
 6 │ requirement THERM-022 { when reading the Thermostat shall "log every reading" }
   │                                                           ─────────┬─────────
   │                                                                    ╰─────────── expected action name; a note goes in `#[note = "…"]` above the requirement
───╯
```

Delete the file before you go on.

## Verify it

```sh
entail verify
```

`entail verify` checks the project first, then asks Z3 about each product. The example passes in all three of its products:

```text
product `basic`: no conflict, for runs of any length
product `eu`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length
```

## Break the spec

Delete `THERM-006` from `specs/thermostat.spec.entail` and verify again:

```text
Warning: `THERM-009` was not checked for whether it can apply
    ╭─[ specs/display.spec.entail:14:13 ]
    │
 14 │ requirement THERM-009 {
    │             ────┬────
    │                 ╰────── it could not be checked in `with-display`, because of the conflict there; resolve it and verify again
────╯
Error: `THERM-001` and `THERM-005` conflict on `Thermostat.sensorFault`
    ╭─[ specs/thermostat.spec.entail:11:11 ]
    │
 11 │ invariant THERM-001 { while the Thermostat is Off, the Thermostat shall be Idle }
    │           ────┬────
    │               ╰────── change one of these, or add an invariant that rules out this state, so that the system can answer `Thermostat.sensorFault`
    │
 33 │ requirement THERM-005 { when sensorFault, the Thermostat shall be Off }
    │             ────┬────
    │                 ╰────── conflicts with it
    │
    │ Note 1: from the state where Thermostat is Healthy, Thermostat is Heating and Thermostat is On
    │
    │ Note 2: in products `basic`, `eu`, `with-display`
    │
    │ Note 3: `Thermostat` keeps `Heating`, because no requirement that applies from this state sets it on `Thermostat.sensorFault`
────╯
product `basic`: a conflict
product `eu`: a conflict
product `with-display`: a conflict
```

`entail verify` exits 1. A fault while the thermostat is Heating turns it Off. Nothing on `sensorFault` changes its mode any more, so it stays Heating, and Off while Heating breaks the invariant `THERM-001`. Putting `THERM-006` back fixes it. The warning says entail could not ask whether `THERM-009`, which `sensorFault` also triggers, can apply in `with-display`, because of the conflict there. [Conflicts](/verify/conflicts/) explains each kind of finding and how to fix it.

## More examples

The `examples/` folder has three more projects, which [Lists and instances](/guides/instances/) walks through:

- `drive/`: a shared drive of folders and files, which folders hold to any depth.
- `lifts/`: a bank of lift cars, where the dispatcher chooses which car answers a call.
- `access/`: a door with lists of the users it allows and denies.
