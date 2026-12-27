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
entail verify                     # needs z3 on PATH
entail verify --timeout 30        # give each solver query at most 30 s
entail verify --format json       # one JSON document on stdout
```

## Proofs for runs of any length

The first two questions together are a proof by induction. Some state meets the invariants, so a run can start. From every such state, the system can answer every event and land in another such state. So it can keep going, however long the run.

That is why a passing product reports:

```text
product `basic`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length
```

## Every conflict is real

entail treats every state that meets the invariants as one a run can reach. So a conflict it reports always starts from a state your invariants allow. To fix one, change a requirement, or add an invariant that rules the state out. entail also confirms each conflict a second time before it reports one.

## When Z3 cannot decide

When Z3 cannot settle a question within `--timeout` seconds (60 by default, `0` for no limit), entail warns that no conflict was found but none was proven.

## Exit status

`entail verify` exits 1 on a conflict, a contradiction, or a requirement that can never apply. Warnings alone do not fail it.
