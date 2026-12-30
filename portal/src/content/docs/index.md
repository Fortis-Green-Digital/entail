---
title: entail developers
description: How entail is built, and how to change it.
---

This portal is for people who work on entail itself. To learn how to write and verify specs with entail, read the user documentation instead: the **User docs** link at the top of every page goes there.

entail is a Rust workspace. Its core checks and verifies specs without any I/O, and a command-line app wires it to files, the terminal, and the Z3 solver.

- [Architecture](/architecture/) lays out the workspace and the rules that keep its core free of I/O.
- [How entail works](/internals/) explains internals that shape what users see, such as how the parser recovers from errors and how `entail verify` shrinks and double-checks a conflict.
- [Slots and trees](/slots/) explains how `entail verify` lays out instances in slots, encodes the tree, and what a proof up to the bound covers.
- [Checks](/checks/) lists what every push must pass: formatting, lints, tests, the mutation ratchet, and the architecture check, plus fuzzing.
- [Editing the sites](/sites/) covers this portal and the user documentation.
- [Releases](/releases/) covers what a release holds and how to publish one.

AGENTS.md, at the root of the repository, records every design decision in full. These pages explain the parts a new contributor needs first.
