---
title: Diagrams
description: Draw a project's ontology and how its states change with entail diagram and D2, and read what each diagram promises.
---

`entail diagram` draws a project as [D2](https://d2lang.com) diagrams: a class diagram of its ontology, and for each subject, how its states change. With `--solve`, Z3 redraws the state changes with only the moves that every requirement together allows, which often shows what reading one requirement at a time misses.

The lift car below is the [lifts example](https://github.com/Fortis-Green-Digital/entail/tree/main/examples/lifts), drawn both ways. In the first diagram, each arrow is one requirement read alone, so `LIFT-012` draws `OutOfService` to `Busy`. In the second, Z3 drops that arrow, because `LIFT-002` never sends an unavailable car. It also finds that an idle car can become `Busy` on any event, or with none, because nothing in the spec says the dispatcher sends a car only when a floor calls.

![The lift car's states, each arrow one requirement read alone. OutOfService goes to Busy on Dispatcher.send(Car), LIFT-012.](../../../assets/diagrams/lifts/Car.states.svg)

![The lift car's states as Z3 finds them. OutOfService never goes to Busy, and Idle goes to Busy on arrived, failed, repaired, Floor.called, and with no event, each by LIFT-012.](../../../assets/diagrams/lifts/Car.steps.svg)

## Draw a project

[Install entail](/start/install/) and [D2](https://d2lang.com/tour/install/), then, anywhere in a project:

```sh
entail diagram --solve
d2 diagrams/ontology.d2
```

`entail diagram` checks the project as `entail check` does and stops if that finds a problem. Then it writes the D2 files into `diagrams/`, or the folder `--out` names, and prints each path. `d2` renders one file to an SVG beside it; `d2 --watch` redraws it in a browser as the file changes. D2 0.12.2 rendered the diagrams on this page, and other D2 releases may lay them out differently. `--solve` runs Z3 as [`entail verify`](/verify/overview/) does; without it, entail needs no solver. The [command line reference](/reference/cli/#entail-diagram) lists every option.

## The ontology diagram

`ontology.d2` draws every object as a class, its state groups, components, and lists as fields, and its events, written `on name()`, and actions as methods. Each enum is a box of its values, with a refined value a box of its kinds, and each union a hexagon.

![The drive example's ontology: Drive and Folder each own a list of Items, Item is one of Folder and File, Folder and File point at the Access enum, and File at the Changes enum.](../../../assets/diagrams/drive/ontology.svg)

Each line is labelled with the name of the field or method it comes from, and its style says how one names the other:

| Line | Meaning |
| --- | --- |
| Solid, filled diamond at the owner | A component, `has display: Display` |
| Dashed, filled diamond at the owner | An optional component, `has display?: Display` |
| Solid, hollow diamond at the owner | An owning list, `has items: Item[]` |
| Dashed, no diamond | A reference list, `allowed: User[]` |
| Finely dashed | A state group's enum, or an action's argument |
| Dashed, hollow triangle | From a union to each object it can be |

An object's `#[description]` is a tooltip behind an ⓘ icon, which shows when you open the SVG in a browser and hover over it. The images on this page cannot show it. The thermostat's ontology shows an optional component, `display?`, and an enum whose value `Error` has the kind `SensorError` below it.

![The thermostat example's ontology: Thermostat has an optional Display, its health is typed by the Health enum, and both log and show a Message, whose Error value has the kind SensorError.](../../../assets/diagrams/thermostat/ontology.svg)

## The states diagram

`<Subject>.states.d2` draws one box for each state group of the subject that a requirement names, with its values inside. Each requirement with a trigger and a `shall be`, `add … to`, or `remove … from` response draws an arrow from each value its `while` clause allows for the subject to each value it sets. The arrow's label is the trigger, then any other conditions in brackets, then the requirement's ID. When several requirements draw the same arrow, it carries one label for each.

![The thermostat's states: health, mode, and power, each with an arrow each way, and THERM-001 listed below.](../../../assets/diagrams/thermostat/Thermostat.states.svg)

Read it with the rules [`entail verify`](/guides/steps/) uses:

- A value with no arrow out never changes, because a state keeps its value through a step unless a requirement sets it.
- A value with kinds below it stands for each of them, so `shall be some Faulted` draws an arrow to each kind of `Faulted`.
- `shall not be X` draws arrows to each value other than `X`.
- Invariants never move a state, so they are listed below the boxes instead.
- A reference list is drawn as a group of the member's, such as `allowed of Door` with the values `in allowed of Door` and `not in allowed of Door`.

![The access example's User: granted moves it into allowed of Door while it is not denied, banned moves it out of allowed and into denied, and ACC-010 is listed below.](../../../assets/diagrams/access/User.states.svg)

Each arrow is what one requirement allows on its own, whatever the others say. That makes the diagram quick and solver-free, and it is why the lift car's `OutOfService` to `Busy` arrow is there.

## The steps diagram

With `--solve`, entail also asks Z3, for each pair of values of each group, whether some step can take the subject from one to the other while every requirement holds. Any state that meets the invariants can start the step, as `entail verify` counts every such state as reachable. The answers make `<Subject>.<product>.steps.d2`, one for each product that [`[products]`](/guides/products/) lists, with that product's components and pins, or `<Subject>.steps.d2` for the product with every optional component when it lists none. A product draws only the subjects it has.

![The thermostat's states in the with-display product, as Z3 finds them: each move is labelled with the event that makes it and the requirement that sets the state.](../../../assets/diagrams/thermostat/Thermostat.with-display.steps.svg)

- Each line of an arrow's label is an event that can start such a step, or `no event` for a step that none starts, followed by the requirements that set the group in the step Z3 found.
- A value that no state meeting the invariants can hold is faded and dashed, and no arrow leads to or from it.
- A value Z3 could not decide about within `--timeout` is faded and dashed too, but its arrows are still drawn, since a state may hold it.
- A move Z3 could not decide within `--timeout` ends in `?`, and an arrow with only such moves is dashed.

Two things in a label come from one example step that Z3 found. The requirement IDs come from the one step Z3 found, and another step making the same move might involve others. For a kind with several instances, the move can belong to any instance, so a label may name a requirement that applied to a different instance in the same step.
