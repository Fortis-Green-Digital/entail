---
title: Ontology
description: Define the objects, states, events, actions, components, and enums that requirements name.
---

Every term a requirement names comes from an ontology file, ending in `.onto.entail`. An ontology file is a flat list of definitions, each starting with its own keyword: `object`, `enum`, or `union`, with attributes such as `#[description = "…"]` above them.

```entail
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
  log(Message)
  heat()
  has display?: Display
}

object Display {
  show(Message)
}
```

## Objects

`object Name { … }` defines an object and lists its properties, one per line. Each property's shape says what it is:

| Property | Form | Meaning |
| --- | --- | --- |
| State group | `mode = Idle \| Heating` | Values that exclude each other. The object holds exactly one at every moment. |
| State group of an enum | `health: Health` | The same, with the values an enum defines. |
| Product setting | `const market = EU \| US` | A state group that each product decides. No requirement sets it. |
| Event | `on reading()` | Something the environment does to the object. |
| Action | `heat()`, `log(Message)` | Something the object does, with at most one value or object. |
| Component | `has display: Display` | Another object that this one has. `has display?: Display` makes it optional. |
| List | `has items: Item[]`, `allowed: User[]` | Any number of instances. See [Lists and instances](/guides/instances/). |

Property names are scoped by their object, so `Door` and `Valve` may both have a `mode`. A value must be unique among one object's state groups, so that `while Door is Open` names one group.

## Enums

`enum Name = A | B | …` defines a set of values that state groups and actions can use, such as `enum Health = Healthy | Faulted` in the module `devices`.

### Kinds of a value

`enum Message.Error = SensorError | PowerLost` says that `SensorError` and `PowerLost` are kinds of the value `Error`. They become values of `Message` too. A refinement sits in its enum's own file, as an object's properties sit in its one block.

Only the most specific values happen: a state holds one of them, and an action is done with one. So a value with kinds stands for any of them. `while Thermostat is Faulted` holds in any kind of `Faulted`, and `shall not show Error` forbids every kind of error. A response that asks for a value with kinds must say how many:

```entail
requirement THERM-009 {
  while the Thermostat is Heating and Healthy,
  when Thermostat.sensorFault,
  the Display shall show some Error
}
```

`some Error` lets the system pick at least one, `each Error` asks for every kind, and `one Error` or `an Error` for exactly one. `shall be` takes only `some` or `a`, which mean the same there, since a state holds one value. A requirement written with `some` stays true when someone adds another kind of error. [How many a requirement means](/guides/requirements/#how-many-a-requirement-means) compares the words everywhere they may stand.

## Events and actions

An event, `on reading()`, belongs to the object that receives it. A requirement in that object's spec names it short, as in `when reading`. One in another object's spec names its owner too, as in `when Thermostat.reading`.

An action belongs to the object that does it. `log(Message)` takes one value of `Message`, so a requirement must name one, as in `shall log a Reading`. An action can also take an object, as in `send(Car)`, which [Lists and instances](/guides/instances/#actions-that-take-an-instance) covers. A requirement may only make its file's subject act, so `the Thermostat shall show Reading` is an error:

```text
Error: `show` is not an action of `Thermostat`
    ╭─[ specs/extra.spec.entail:3:59 ]
    │
  3 │ requirement THERM-034 { when reading the Thermostat shall show Reading }
    │                                                           ──┬─
    │                                                             ╰─── expected an action declared in the subject's block
    │
    ├─[ ontology/thermostat.onto.entail:15:6 ]
    │
 15 │ object Thermostat {
    │        ─────┬────
    │             ╰────── the subject is defined here
────╯
```

### Who sets a state

The system sets every state, except a `const` one. To record a change the system doesn't make, such as a sensor failing, add an event and a requirement that sets the state when it occurs:

```entail
requirement THERM-007 { when sensorFault, the Thermostat shall be Faulted }
```

## Components

`has display: Display` says the thermostat has a display. An object is a component of at most one owner, and never of itself. `has display?: Display` makes it optional: only some products ship it, and a requirement about it applies only in those. An object is optional when it, or an owner above it, is an optional component. [Products](/guides/products/) explains how to list them.

## One namespace

Objects, enums, and unions share one namespace across the whole project, so each name is defined once. Properties are scoped by their object, and values by their enum or state group.
