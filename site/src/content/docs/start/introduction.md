---
title: Introduction
description: What entail is and what it checks.
---

entail specifies, validates, and records project requirements. You write them in the entail language, which follows the EARS patterns (Easy Approach to Requirements Syntax). entail then checks that every requirement names real terms, and proves that some system could meet them all.

## Why a strict language

A requirement written in prose, such as "the thermostat shall log every reading", leaves the reader to decide what "log" and "reading" mean. In entail, every clause names a formal term from an ontology: the system (`Thermostat`), an action of it (`log`), the value it takes (`Reading`), and an event it receives (`reading`).

```entail
#[note = "to the audit log"]
requirement THERM-002 { when reading, the Thermostat shall log a Reading }
```

The `#[note = "…"]` attribute above it is for people. entail never reads it, so `shall "log every reading"` is an error that asks for an action.

## One step at a time

entail reads each requirement as a statement about one step, like one request to a web app: the state before an event, exactly one event, the system's actions, and the state after it. A state keeps its value through a step unless a requirement changes it. Because every step is checked from every state the invariants allow, a proof covers runs of any length. [Steps and state](/guides/steps/) explains the model.

## What works today

- **`entail check`** parses a project's spec and ontology files and reports every problem, such as an undefined term, a missing import, an action its object does not declare, or conditions in the wrong order.
- **`entail verify`** uses Z3 to prove, for each product, that the invariants can hold together and that the system can answer every event from every state they allow. When lists hold instances, such as the files in a folder, the proof covers every tree up to a fixed size. It also finds requirements that can never apply.
- **`entail lsp`** is a language server that shows `entail check`'s problems in your editor as you type, and jumps to definitions.

## Next steps

[Install entail](/start/install/), then follow the [quickstart](/start/quickstart/) through the example project.
