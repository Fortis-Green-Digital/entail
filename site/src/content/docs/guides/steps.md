---
title: Steps and state
description: How entail reads a requirement over one step, and why a state keeps its value unless a requirement sets it.
---

entail reads every requirement as a statement about one step. A step is like one request to a web app:

1. **The state before**: one value of every state group, for every object and every instance of a kind.
2. **Exactly one event**, chosen by the environment.
3. **The system's actions** in answer to it.
4. **The state after**.

Runs are sequences of steps, and the state after one step is the state before the next.

## What each part of a requirement reads

| Part | Reads |
| --- | --- |
| `where Component`, `where Subject is Value` | How the product being verified is built: whether it has the component, and the value of a `const` state. Neither changes during a run, so this is the same in every step. |
| `while Subject is Value` | The state before the event. |
| `when event`, `if event then` | The step's event. |
| `shall action` | The step's actions. |
| `shall be Value` | The state after the event, or both states for an invariant. |

So a triggered requirement with `while` and `shall be` describes a state change:

```entail
requirement THERM-003 {
  while the Thermostat is On and Idle,
  when reading,
  the Thermostat shall be Heating
}
```

A requirement applies in a step when its event is the step's event, its `while` states held before it, and the product meets its `where` conditions. When a `while` state does not hold, the requirement says nothing about that step; the event still happens.

## Invariants

A requirement with no trigger and a state response is an invariant. The state before and the state after every step must meet it:

```entail
invariant THERM-001 { while the Thermostat is Off, the Thermostat shall be Idle }
```

Invariants only constrain states. They never set one.

## States keep their value

Nothing changes unless a requirement says so. A state keeps its value through a step unless a requirement triggered by that step's event sets it, with `shall be` or `shall not be`. This is called the frame rule. entail takes it from Event-B, a formal method for modelling systems as states and the events that change them; [entail and Event-B](/background/event-b/) explains the connection. The frame rule is why the thermostat stays `Faulted` after a `sensorFault` until a `reset` makes it `Healthy` again, and why you do not need a requirement for every state an event leaves alone.

It also means a requirement must say everything an event changes. In the example, a fault turns the thermostat Off:

```entail
requirement THERM-005 { when sensorFault, the Thermostat shall be Off }
requirement THERM-006 { when sensorFault, the Thermostat shall be Idle }
```

Without `THERM-006`, a fault while Heating would leave the thermostat Off and still Heating, which `THERM-001` forbids. `entail verify` reports that as a conflict and names the state that kept its value. See [Conflicts](/verify/conflicts/#states-that-keep-their-value).

## Instances keep their state too

When lists hold instances, such as the folders of a drive, each instance has its own states, and the frame rule holds for each one: `when locked, the Folder shall be ReadOnly` frees the locked folder's access, and every other folder keeps its own. Which instances exist, and where each sits, stays fixed through a step. So does who is on a reference list, unless a requirement adds or removes someone. [Lists and instances](/guides/instances/) explains them.

## Where this model comes from

The model of steps, invariants, and the frame rule comes from Event-B. [entail and Event-B](/background/event-b/) explains what Event-B is and where entail differs from it.
