---
title: Requirements
description: The EARS patterns in entail, the order of their clauses, and what a response can be.
---

A requirement is `requirement`, an ID, and a body in braces. The body has optional conditions, then `the Subject shall` and a response. A note for readers goes in a `#[note = "…"]` attribute above it.

```entail
#[note = "to the audit log"]
requirement THERM-002 { when reading the Thermostat shall log Reading }
```

A rule that holds in every state is written `invariant` instead. IDs must be unique across the project. Requirements and invariants live in spec files, never in ontology files.

## A spec file names its subject

A spec file imports the modules it needs, then names one subject and the other objects its requirements read:

```entail
import thermostat
subject Display
object Thermostat
```

The subject is the only object the file's requirements make do or be something. Naming an object brings its states, events, and actions with it, so `while Thermostat is Healthy` needs no import of the enum `Health`. A short trigger, `when reading`, names an event of the subject. Another object's event names its owner, as in `when Thermostat.reading`.

## The EARS patterns

Each pattern but the ubiquitous one adds one kind of condition. The example project has one requirement for each.

| Pattern | Condition | Example |
| --- | --- | --- |
| Ubiquitous | no trigger, written as an `invariant` | `invariant THERM-001 { while Thermostat is Off the Thermostat shall be Idle }` |
| Event-driven | `when event` | `when reading the Thermostat shall log Reading` |
| State-driven | `while Subject is Value` | `while Thermostat is On and Thermostat is Idle when reading the Thermostat shall be Heating` |
| Unwanted behaviour | `if event then` | `if sensorFault then the Thermostat shall shut-down` |
| Optional feature | `where Component`, or `where Subject is Value` for a `const` state | `where Thermostat is EU when sensorFault the Thermostat shall log some Error` |

:::note
`when` and `if … then` are equivalent: entail treats them the same way. Use `when` for ordinary events and `if … then` for unwanted behaviour, such as faults. It reads more naturally and follows EARS.
:::

## Combining conditions

A complex requirement combines conditions in a fixed order: `where`, then `while`, then one `when` or `if … then`. Join several conditions of one kind with `and`.

```entail
requirement THERM-009 {
  while Thermostat is Heating and Thermostat is Healthy
  when Thermostat.sensorFault
  the Display shall show some Error
}
```

The parser accepts conditions in any order and then tells you what is wrong, so a misplaced `when` gets a message about the order instead of a list of tokens.

## Optional objects need `where`

A requirement that names an optional component, or an object below one, applies only in products that have it, and must say so with `where`:

```entail
requirement THERM-016 { where Display when reset the Thermostat shall log Reading }
```

The file's subject counts as named in `where`, so every requirement in `display.spec.entail`, whose subject is `Display`, applies only in products with a display. [Products](/guides/products/) explains both kinds of `where`.

## Responses

A response is an action or a state of the subject.

- **An action** happens in the step of the event that triggers it: `shall log Reading`, `shall heat`. An action needs a `when` or `if` trigger, unless it is `shall not`. If the action takes a value, the requirement must name one of the right enum; if it takes none, the requirement must not name one.
- **A state** is the state after the step: `shall be Off`. With a trigger, it is a state change. An invariant's state holds in every state.

A value with kinds below it needs `some`, `each`, or `one`, as in `shall show some Error`. [Ontology](/guides/ontology/#kinds-of-a-value) explains why.

`shall not` forbids the response, and takes no quantifier: `shall not show Error` forbids every kind of error. An action under `shall not` needs no trigger: it is then forbidden in every step whose state before the event meets the `while` conditions.

```entail
requirement THERM-010 { while Thermostat is Off the Thermostat shall not heat }
```

Requirements about instances of a list, such as each file in a folder, and about who is on a list, such as `shall add the User to allowed`, are covered in [Lists and instances](/guides/instances/). [Steps and state](/guides/steps/) explains when each part of a requirement is read.

## Notes

A note for readers goes in `#[note = "…"]` above the requirement. entail does not check it, so it cannot stand in for a term: `shall "log every reading"` is an error that asks for an action, and a quoted note after the response is an error that offers the attribute.

entail does not check timings. A timing such as `within 1 s` is an error whose label suggests moving it into the note, as `#[note = "within 1 s"]`.
