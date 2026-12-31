---
title: entail and Event-B
description: What Event-B is, what entail's model of steps and state borrows from it, and where the two differ.
---

entail reads requirements with a model taken from Event-B, a formal method for describing systems as states and the events that change them. You don't need to know Event-B to use entail. This page is for readers who know it, or want to see where entail's ideas come from.

## What Event-B is

Event-B is a formal method created by Jean-Raymond Abrial as the successor to his B method. An Event-B model, called a machine, has:

- **variables**, which together make up the state;
- **invariants**, conditions every state must meet;
- **events**, each with a guard, saying when it can happen, and actions, saying how it changes the variables.

For each event, the author proves that it keeps the invariants true. Most work is done in the Rodin platform, which generates these proofs and helps the author discharge them. A model is usually built by refinement: an abstract machine first, then more detailed machines proven to behave like it, down to something close to code.

## What entail borrows

- **One event per step.** Event-B runs one event at a time, and so does entail: every step has exactly one event.
- **Invariants.** A requirement with no trigger and a state response, such as `while the Thermostat is Off, the Thermostat shall be Idle`, is an invariant. Like an Event-B invariant, the states before and after every step must meet it.
- **The frame rule.** In Event-B, a variable that an event's actions don't assign keeps its value. In entail, a state keeps its value unless a requirement that applies in the step sets it.
- **Proof for runs of any length.** Event-B proves that each event keeps the invariants, so they hold however long the system runs. `entail verify` proves the same kind of thing: from every state that meets the invariants, the system can answer every event and land in another such state.

## Side by side

Here is part of the example thermostat in entail:

```entail
invariant THERM-001 { while the Thermostat is Off, the Thermostat shall be Idle }

requirement THERM-003 {
  while the Thermostat is On and Idle,
  when reading,
  the Thermostat shall be Heating
}

requirement THERM-005 { when sensorFault, the Thermostat shall be Off }
requirement THERM-006 { when sensorFault, the Thermostat shall be Idle }
requirement THERM-007 { when sensorFault, the Thermostat shall be Faulted }
```

And roughly the same model in Event-B. Each entail state group becomes a variable, and its values become constants in a context:

```text
CONTEXT ThermostatValues
SETS MODE POWER HEALTH
CONSTANTS Idle Heating On Off Healthy Faulted
AXIOMS
  axm1: partition(MODE, {Idle}, {Heating})
  axm2: partition(POWER, {On}, {Off})
  axm3: partition(HEALTH, {Healthy}, {Faulted})
END

MACHINE Thermostat
SEES ThermostatValues
VARIABLES mode power health
INVARIANTS
  inv1: mode ∈ MODE
  inv2: power ∈ POWER
  inv3: health ∈ HEALTH
  inv4: power = Off ⇒ mode = Idle
EVENTS
  reading ≙
    WHEN
      grd1: power = On ∧ mode = Idle
    THEN
      act1: mode ≔ Heating
    END

  sensorFault ≙
    BEGIN
      act1: power ≔ Off
      act2: mode ≔ Idle
      act3: health ≔ Faulted
    END
END
```

`THERM-001` becomes the invariant `inv4`. The three `sensorFault` requirements become one event with three actions, and `health` keeps its value in `reading` because that event doesn't assign it. A real Event-B machine also needs an `INITIALISATION` event, left out here because nothing in entail corresponds to it.

The `reading` event shows the first difference below. In Event-B, its guard means a reading can't arrive at all unless the thermostat is On and Idle. In entail, a reading can arrive in any state; `THERM-003` just says nothing about the steps where its `while` states don't hold.

## Where they differ

- **A failed `while` doesn't block the event.** In Event-B, an event whose guard is false can't happen. In entail, the environment chooses the event, and a requirement whose `while` states don't hold simply doesn't apply in that step.
- **One good answer is enough.** In Event-B, every state change an event's actions allow must keep the invariants. In entail, the system only needs some state after the step, and some actions, that meet every requirement.
- **Actions are part of the step.** entail's actions, such as `shall log a Reading`, are things the system does in a step. Event-B has no counterpart; its actions are assignments to variables.
- **No refinement.** An entail spec is one level of detail, with nothing to prove it refines.
- **Products.** A `where` clause makes a requirement apply only in products with an optional component or a product setting, and `entail verify` checks each product. Event-B has nothing built in for product lines.
- **Bounded trees.** When lists hold instances, `entail verify` proves its results for every tree up to a fixed number of instances of each kind. An Event-B proof covers carrier sets of any size.
- **Fully automatic proofs.** `entail verify` asks the Z3 solver and needs no help from the author. In Rodin, harder proofs often need the author to guide the prover.
- **Plain-English syntax.** Requirements follow the EARS patterns instead of set-theory notation.

## Further reading

- Jean-Raymond Abrial, *Modeling in Event-B: System and Software Engineering*, Cambridge University Press, 2010.
- The Rodin platform, the main tool for Event-B: [event-b.org](https://www.event-b.org/).
