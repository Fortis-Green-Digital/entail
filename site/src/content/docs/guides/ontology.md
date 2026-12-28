---
title: Ontology
description: Define the classes, states, events, actions, and features that requirements name.
---

Every term a requirement names comes from an ontology file, ending in `.onto.entail`. An ontology file is a flat list of definitions, each starting with its own keyword.

```entail
import devices

class Thermostat : Device "Wall-mounted controller"
class Message
class Reading : Message
state Mode of Thermostat = Idle | Heating
state Power of Thermostat = On | Off
event ReadingArrives
feature Display
action log(Reading)
action heat
```

## Classes

`class Name` defines a class. `class Name : Super` gives it one superclass, which may come from another module. A class has at most one superclass. A cycle, such as `class A : B` and `class B : A`, is an error.

A class can end with a quoted note, which entail keeps but does not check.

## States

`state Group of Class = Value | Value | …` defines a state group: values that exclude each other. In every state, a subject holds exactly one value of each of its groups.

A class inherits its superclasses' groups. So a `Thermostat`, which is a `Device`, can be `Healthy`, and a subclass may not reuse a group name or value of a class above it. Group names are scoped by class, so `Door` and `Valve` may both have a `Mode`. A value must be unique among its class's groups, so that `while Door is Open` names one group.

### Who sets a state

The system sets every state. To record a change the system doesn't make, such as a sensor failing, add an event and a requirement that sets the state when it occurs:

```entail
requirement THERM-007 { when SensorFault the Thermostat shall be Faulted }
```

## Events

`event Name` defines something the environment does, such as `event SensorFault`. Each step has exactly one event, and events trigger requirements in `when` and `if … then`.

## Actions

`action name` defines something the system does in answer to an event. `action name(Class)` gives it one object: a requirement must then name that class or a subclass, as in `shall log Reading`.

## Features

`feature Name` defines an optional part of a product, such as `feature Display`. A `where` condition makes a requirement apply only in products that have the feature. [Products](/guides/products/) explains how to list them.

## One namespace

Classes, actions, events, and features share one namespace across the whole project, so each name is defined once. State groups and values are scoped by their class.
