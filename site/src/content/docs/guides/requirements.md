---
title: Requirements
description: The EARS patterns in entail, the order of their clauses, and what a response can be.
---

A requirement is `requirement`, an ID, and a body in braces. The body has optional conditions, then `the System shall` and a response. A note for readers goes in a `#[note = "…"]` attribute above it.

```entail
#[note = "to the audit log"]
requirement THERM-002 { when ReadingArrives the Thermostat shall log Reading }
```

IDs must be unique across the project. A requirement lives in a spec file, never in an ontology file.

## The EARS patterns

Each pattern but the ubiquitous one adds one kind of condition. The example project has one requirement for each.

| Pattern | Condition | Example |
| --- | --- | --- |
| Ubiquitous | no trigger, written as an `invariant` | `the Thermostat shall be On`, or with a state: `while Thermostat is Off the Thermostat shall be Idle` |
| Event-driven | `when Event` | `when ReadingArrives the Thermostat shall log Reading` |
| State-driven | `while Subject is State` | `while Thermostat is On and Thermostat is Idle when ReadingArrives the Thermostat shall be Heating` |
| Unwanted behaviour | `if Event then` | `if SensorFault then the Thermostat shall shut-down` |
| Optional feature | `where Feature` | `where Display when ReadingArrives the Thermostat shall show Reading` |

:::note
`when` and `if … then` are equivalent: entail treats them the same way. Use `when` for ordinary events and `if … then` for unwanted behaviour, such as faults. It reads more naturally and follows EARS.
:::

## Combining conditions

A complex requirement combines conditions in a fixed order: `where`, then `while`, then one `when` or `if … then`. Join several features or several states with `and`.

```entail
requirement THERM-009 {
  where Display
  while Thermostat is Heating and Thermostat is Healthy
  when SensorFault
  the Thermostat shall show Error
}
```

The parser accepts conditions in any order and then tells you what is wrong, so a misplaced `when` gets a message about the order instead of a list of tokens.

## Responses

A response is either an action or a state.

- **An action** happens in the step of the event that triggers it: `shall log Reading`, `shall heat`. An action needs a `when` or `if` trigger, unless it is `shall not`. If the action takes an object in the ontology, the requirement must name it, as that class or a subclass. If it takes none, the requirement must not name one.
- **A state** is the state after the step: `shall be Off`. With a trigger, it is a state change. Without one, it is an invariant that every state meets.

`shall not` forbids the response. An action under `shall not` needs no trigger: it is then forbidden in every step whose state before the event meets the `while` conditions.

```entail
requirement THERM-010 { while Thermostat is Off the Thermostat shall not heat }
```

[Steps and state](/guides/steps/) explains when each part of a requirement is read.

## Notes

A note for readers goes in `#[note = "…"]` above the requirement. entail does not check it, so it cannot stand in for a term: `shall "log every reading"` is an error that asks for an action, and a quoted note after the response is an error that offers the attribute.
