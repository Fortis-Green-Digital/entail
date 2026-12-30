---
title: What verify checks
description: The questions entail verify asks about each product, why the answers hold for runs of any length, and how it reports them.
---

`entail verify` checks the whole project as `entail check` does, and stops if that finds a problem. Then, for each product, it asks Z3 three questions.

1. **Can the invariants hold together?** Is there some state that meets every invariant? If not, the invariants contradict.
2. **Can the system answer every event?** For each event that triggers a requirement, is there a state that meets the invariants from which no behaviour of the system meets every requirement? If so, the requirements conflict on that event.
3. **Can each requirement apply?** Is there a step, from a state that meets the invariants, in which the requirement applies and every requirement holds? If not, it holds only vacuously.

[Conflicts](/verify/conflicts/) shows what each finding looks like and how to fix it.

```sh
entail verify                     # runs the Z3 a release installs, or z3 on PATH
entail verify --timeout 30        # give each solver query at most 30 s
entail verify --format json       # one JSON document on stdout
entail verify --slots 2           # every tree of up to 2 instances of each kind
```

## Proofs for runs of any length

The first two questions together are a proof by induction. Some state meets the invariants, so a run can start. From every such state, the system can answer every event and land in another such state. So it can keep going, however long the run.

That is why a passing product reports:

```text
product `basic`: no conflict, for runs of any length
product `eu`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length
```

A product setting that a product leaves open is checked for each of its values, fixed for the whole run.

## Trees up to a fixed size

When lists hold instances, the proof covers every tree of up to `--slots` instances of each kind, three by default: every way they can sit in their lists, and every state each can be in. The summary says so:

```text
the product with every component: no conflict, for runs of any length with up to 3 `File` and 3 `Folder` instances
```

A larger `--slots` covers larger trees and takes longer: the example drive takes about 4 seconds at 3 and about 2 minutes at 4. [Trees and slots](/verify/trees/) explains what the bound covers, how to choose it, and how to read findings about instances.

## Every conflict is real

entail treats every state that meets the invariants as one a run can reach. So a conflict it reports always starts from a state your invariants allow. To fix one, change a requirement, or add an invariant that rules the state out. entail also confirms each conflict a second time before it reports one.

## When Z3 cannot decide

When Z3 cannot settle a question within `--timeout` seconds (60 by default, `0` for no limit), entail warns that no conflict was found but none was proven.

## Exit status

`entail verify` exits 1 on a conflict, a contradiction, or a requirement that can never apply. Warnings alone do not fail it.
