---
title: Requirements
description: The EARS patterns in entail, the order of their clauses, the words that only aid reading, how many a quantifier means, and what a response can be.
---

A requirement is `requirement`, an ID, and a body in braces. The body has optional conditions, then `the Subject shall` and a response. A note for readers goes in a `#[note = "…"]` attribute above it.

```entail
#[note = "to the audit log"]
requirement THERM-002 { when reading, the Thermostat shall log a Reading }
```

A rule that holds in every state is written `invariant` instead. IDs must be unique across the project. Requirements and invariants live in spec files, never in ontology files.

## A spec file names its subject

A spec file imports the modules it needs, then names one subject and the other objects its requirements read:

```entail
import thermostat
subject Display
object Thermostat
```

The subject is the only object the file's requirements make do or be something. Naming an object brings its states, events, and actions with it, so `while the Thermostat is Healthy` needs no import of the enum `Health`. A short trigger, `when reading`, names an event of the subject. Another object's event names its owner, as in `when Thermostat.reading`.

## The EARS patterns

Each pattern but the ubiquitous one adds one kind of condition. The example project has one requirement for each.

| Pattern | Condition | Example |
| --- | --- | --- |
| Ubiquitous | no trigger, written as an `invariant` | `invariant THERM-001 { while the Thermostat is Off, the Thermostat shall be Idle }` |
| Event-driven | `when event` | `when reading, the Thermostat shall log a Reading` |
| State-driven | `while Subject is Value` | `while the Thermostat is On and Idle, when reading, the Thermostat shall be Heating` |
| Unwanted behaviour | `if event then` | `if sensorFault, then the Thermostat shall shutDown` |
| Optional feature | `where Component`, or `where Subject is Value` for a `const` state | `where the Thermostat is EU, when sensorFault, the Thermostat shall log some Error` |

:::note
`when` and `if … then` are equivalent: entail treats them the same way. Use `when` for ordinary events and `if … then` for unwanted behaviour, such as faults. It reads more naturally and follows EARS.
:::

## Combining conditions

A complex requirement combines conditions in a fixed order: `where`, then `while`, then one `when` or `if … then`. Join several conditions of one kind with `and`.

```entail
requirement THERM-009 {
  while the Thermostat is Heating and Healthy,
  when Thermostat.sensorFault,
  the Display shall show some Error
}
```

The parser accepts conditions in any order and then tells you what is wrong, so a misplaced `when` gets a message about the order instead of a list of tokens.

## Some words only help a requirement read as English

`the`, commas, `its`, and a subject left out after `and` change nothing a requirement means. Write them where they help a reader, and leave them out anywhere but before the response's subject, which takes `the`, `a`, or a quantifier:

| Word | Where it may stand | Example |
| --- | --- | --- |
| `the` | Before any object or kind, and required before the response's subject | `when Dispatcher.send the Car, the Car shall be Busy` |
| `,` | After any condition, and before `then` | `if sensorFault, then the Thermostat shall shutDown` |
| `its` | Before the list `add` and `remove` change, which is always the subject's | `the Door shall add the User to its allowed` |
| `and Value` | After a state, for the same subject, and `and not in` after a list | `while the Thermostat is On and Idle`, `while the User is in allowed of the Door and not in denied of the Door` |

`the` marks a thing, so it never stands before a value or an event:

```text
Error: `Reading` is a value, which takes no `the`
    ╭─[ specs/thermostat.spec.entail:56:64 ]
    │
 56 │ requirement THERM-014 { when reading, the Thermostat shall log the Reading }
    │                                                                ─┬─
    │                                                                 ╰─── remove `the`
────╯
```

A comma does not stand in for `then`. `and Idle` repeats only a subject that names one object or the bound instance. After a quantifier or a scope, the second state would be about another instance, though English reads it as the same one, so it is an error:

```text
Error: `and Busy` would not mean the same `Car`
    ╭─[ specs/dispatch.spec.entail:15:48 ]
    │
 15 │ requirement LIFT-004 { while a Car is Idle and Busy, the Dispatcher shall refuse }
    │                                                ──┬─
    │                                                  ╰─── repeat the subject: `and a Car is Busy`
────╯
```

## Optional objects need `where`

A requirement that names an optional component, or an object below one, applies only in products that have it, and must say so with `where`:

```entail
requirement THERM-016 { where the Display, when reset, the Thermostat shall log a Reading }
```

The file's subject counts as named in `where`, so every requirement in `display.spec.entail`, whose subject is `Display`, applies only in products with a display. [Products](/guides/products/) explains both kinds of `where`.

## Responses

A response is an action or a state of the subject.

- **An action** happens in the step of the event that triggers it: `shall log a Reading`, `shall heat`. An action needs a `when` or `if` trigger, unless it is `shall not`. If the action takes a value, the requirement must name one of the right enum; if it takes none, the requirement must not name one.
- **A state** is the state after the step: `shall be Off`. With a trigger, it is a state change. An invariant's state holds in every state.

A value with kinds below it needs `some`, `each`, `one`, or `a`, as in `shall show some Error`. [Ontology](/guides/ontology/#kinds-of-a-value) explains why, and [How many a requirement means](#how-many-a-requirement-means) compares the four.

`shall not` forbids the response, and takes no quantifier: `shall not show Error` forbids every kind of error. An action under `shall not` needs no trigger: it is then forbidden in every step whose state before the event meets the `while` conditions.

```entail
requirement THERM-010 { while the Thermostat is Off, the Thermostat shall not heat }
```

Requirements about instances of a list, such as each file in a folder, and about who is on a list, such as `shall add the User to its allowed`, are covered in [Lists and instances](/guides/instances/). [Steps and state](/guides/steps/) explains when each part of a requirement is read.

## How many a requirement means

A name with no quantifier, or with `the`, is the instance the requirement binds: the one that receives its trigger, or else each instance in turn. `some`, `one`, `each`, and `a` reach other instances, or kinds of a value. What each means depends on where it stands:

| Where | `the` or bare | `a` | `some` | `one` | `each` |
| --- | --- | --- | --- | --- | --- |
| A `while` state: `while a Car is Idle` | the bound instance | at least one | at least one | exactly one | every one, which holds when there are none |
| A scope: `a descendant File of the Folder` | refused, except `the parent` | at least one | at least one | exactly one | every one |
| An action's instance: `shall send a Car` | the bound instance | exactly one | at least one | exactly one | every one |
| An action's value with kinds: `shall show an Error` | refused | exactly one kind | at least one kind | exactly one kind | every kind |
| `shall be` a value with kinds: `shall be a Faulted` | refused | one kind, the system's choice | one kind, the system's choice | refused | refused |
| An action response's subject: `a Car shall ping` | the bound instance | exactly one | at least one | exactly one | every one |
| A state response's subject: `each Car shall be Idle` | the bound instance | refused | refused | refused | every one |
| An `add` or `remove` member | the bound instance | refused | refused | refused | every one |
| A trigger's argument: `when Dispatcher.send the Car` | the instance the action is done with | refused | refused | refused | refused |
| After `shall not` | each bound instance, or every kind | refused | refused | refused | refused |

A single object, such as the thermostat, is one thing, so it takes no quantifier and no `a` anywhere. `an` means what `a` means. Before a value without kinds, `a` changes nothing: `shall log a Reading` logs the reading.

`a` reads as an English reader expects: at least one in a condition, exactly one in a response. The other words keep one meaning everywhere, and that is where requirements go wrong:

- **`some` in a response lets the system do it more than once.** `the Dispatcher shall send some Car` is met by sending two cars. Write `a Car` or `one Car` for one.
- **`one` in a condition means exactly one.** `while one Car is Idle` does not hold when two cars are idle. Write `a Car` or `some Car` for at least one.
- **`each` holds when there are none.** `while each Car is Unavailable` holds in a bank with no cars, as [Trees](/verify/trees/) shows for invariants.
- **`the` without a trigger means each instance in turn.** `the Dispatcher shall not send the Car`, with nothing else naming a car, forbids sending any car, as "shall not send a car" does in English. `while the Car is Busy` before it narrows that to busy cars.
- **`shall show an Error` asks for exactly one kind of error.** Write `some Error` when several may show, which also stays true when someone adds a kind.

Where `a` cannot say which instance it means, its error says what to write instead:

```text
Error: a trigger's argument is the one its action is done with, so it takes no `a`
    ╭─[ specs/car.spec.entail:14:45 ]
    │
 14 │ requirement LIFT-014 { when Dispatcher.send a Car, the Car shall be Busy }
    │                                             ┬
    │                                             ╰── write `the Car`
────╯
```

## Notes

A note for readers goes in `#[note = "…"]` above the requirement. entail does not check it, so it cannot stand in for a term: `shall "log every reading"` is an error that asks for an action, and a quoted note after the response is an error that offers the attribute.

entail does not check timings. A timing such as `within 1 s` is an error whose label suggests moving it into the note, as `#[note = "within 1 s"]`.
