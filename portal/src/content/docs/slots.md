---
title: Slots and trees
description: How entail verify lays out each kind's instances in slots, encodes presence and parents, numbers kinds that hold themselves to rule out cycles, keeps absent slots out of every formula, and asks conflict and contradiction over every tree up to the bound.
---

`entail verify` turns "any number of instances" into a fixed number of slots per kind, `--slots`, three by default, and asks each question over every tree those slots can form. Each slot is absent or sits in one list of one parent, fixed with the pre-state by the environment, and every formula reads a slot's facts only while it is present.

This matters to anyone changing `libs/verify` because the bound is where a proof stops: a change to how slots are laid out or read changes which trees a pass covers. The rest of this page follows a slot from its layout in `slots.rs`, through its atoms and the tree constraints in `smt.rs`, to the conflict and contradiction queries and the per-product layouts in `libs/verify/src/project.rs`. The user docs' "Trees and slots" page covers the same ground from the author's side.

## The layout says where each slot may sit

`slots()` in `libs/verify/src/slots.rs` takes the project's lists from `Kinds`, the optional components, one product's components, and the bound `n`, and returns a `Slots`: for each kind, `n` slots named by `instance()`, `"Folder 1"` up, and for each slot the list of `Parent { owner, list }` it may sit in. An owner is a single object, such as `Drive`, or a slot of a kind, such as `Folder 2`.

It first orders the kinds so that each comes after every other kind that holds it, ignoring a list from a kind to itself. Then, for each kind in that order and each slot `i`, it collects the parents:

| The list's owner | Parents of slot `i` | Example |
| --- | --- | --- |
| The kind itself | The kind's slots before `i`: only lower numbers | `Folder 3` may sit in `Folder 1` or `Folder 2` |
| Another kind, earlier in the order | Every slot of that kind | `File 1` may sit in any folder |
| A single object the product has | The object | `Folder 1` may sit in `Drive` |
| A single object the product lacks | None | A `Button` under an absent `Display` |

The first row is the parents-first numbering. A slot can only sit in a lower-numbered slot of its own kind, so following parents strictly lowers the number and must end at a single object: no tree has a cycle, and the encoding needs no acyclicity constraint. Every tree still has a numbering, because any tree can be numbered parents first, so restricting parents loses no tree. It does not break symmetry: two sibling folders can take slots 1 and 2 or 2 and 3, and both layouts stay in the search.

The numbering applies only to a kind that holds itself. Numbering files against folders, so that `File i` could sit only in folders below `i`, would leave the deepest folder unable to hold a file and drop every tree with a file at the bottom of a full chain. So a kind held by another kind takes every slot of it.

Kinds that hold each other through a cycle of other kinds, such as `Team` holding `Project`s that hold `Team`s, never become ready in the ordering. They would need one numbering shared across the cycle, which `slots()` does not have, so it walks up from a kind left over until it is inside the cycle and returns two of its kinds as an `Err`. The CLI reports it before asking anything:

```text
error: cannot verify `Project` and `Team` yet: each holds the other through a cycle of lists, and `verify` numbers the slots of a kind that holds itself only
```

`slots()` also records, for each slot, whether some parent it may have can itself be present. `Slots::holdable(kind)` is true when any slot of the kind can be. A kind whose only lists sit under a missing component is not holdable, and neither is a kind that only holds itself, since its first slot has no lower slot to sit in.

## A slot is its parent atoms

`Encoding` has one Boolean atom per slot and parent it may have, `Atom::Slot { kind, index, parent }`, printed as `|Folder 2 in Folder 1.items|`. There is no separate presence atom: `placed(kind, i)` is the `or` of the slot's parent atoms, so a slot is present exactly when it sits somewhere, and a slot with no parents in the layout is the constant false.

Slot atoms have no tick. They belong to the environment, like the pre-state and the event: `is_bound` treats them as environment facts, so when the conflict query binds the system's side by `forall`, the tree stays among the declared constants that the solver chooses. `Encoding::trace` reads a model's slot atoms back into `Trace.slots`, one `Option<Parent>` per slot, and `Encoding::value` reads them from a trace, so the encoding and `evaluate` share one representation of a tree.

## The tree constraint keeps the layout a tree

`Encoding::tree(events)` asserts what `evaluate` would otherwise reject as `NotATree` or `NoReceiver`:

- **One place per slot:** at most one of its parent atoms holds.
- **Present parents:** a slot that sits in another slot implies that slot is present. With the numbering, this makes every present slot hang from a single object.
- **Receivers are present:** `Fact::Receives(instance)` at the post-state implies the instance is present and some event of its kind fired.
- **One receiver:** at most one `Receives` holds, across every kind.
- **A kind's event has a receiver:** each event `Owner.name` whose owner is a kind implies some slot of that kind receives it.

Cycles need no constraint, because the layout cannot express one.

## Absent slots are never read

Every place a formula reads a kind's facts is guarded by `placed`, so an absent slot's facts can take any value without changing any answer:

- **Groups.** `holders(group)` gives each slot of a kind with `placed` as its condition, and both `exclusive_at`, the one-value check, and `frame_but`, the frame rule, assert their part only under it. A model may leave an absent slot with no value or two, and `evaluate`'s `mixed` skips absent slots the same way, so such a witness is never a `NotOneValue`.
- **Binding.** `bindings(formal)` gives each slot of the bound kind with `placed`, and also `Receives` when the trigger is that kind's event, so a requirement applies only to present instances, and to the receiver alone when it has one.
- **Quantifiers and scopes.** `reached(reach, …)` pairs each slot with `placed ∧ within`, and `enough` builds `each`, `some`, and `one` over those pairs, so `each` over no present slot holds and `some` fails. Action arguments go through `argued`, which uses the same pairs, so `send a Car` is one action atom per car slot, and only present ones count.
- **Facts about another kind.** `read` drops a fact about a kind other than the binding's, so no formula names a slot it did not reach through one of the above.

Scopes become formulas over the parent atoms in `within`. `child` is the `or` of the slot's atoms whose owner is the scope's start, filtered to the named list if there is one. `parent` is the start's atom whose owner is the slot. `descendant` and `ancestor` read `below(owner)`, which builds, for every slot, the formula that it sits below `owner` at any depth: it starts from false and adds one link per round, as many rounds as there are slots, since no chain is longer. It is built once per owner and cached in `Encoding.below`, which `pin` clears because pinning changes which atoms are constants.

## One conflict query per event

`conflict(formals, groups, components, slots, event, solver)` runs once per event that triggers a requirement, keyed `Owner.name`, not once per slot. For a kind's event such as `Folder.locked`, the query asserts the event and `tree`, which forces exactly one present receiver, and leaves `Receives` free on the environment's side. So the solver picks the tree, the pre-state, and the receiver together, and one finding covers every slot that could receive the event; its receiver note names the slot in the witness.

The witness is checked before anything else: one value per group at the pre-state, the invariants, exactly its event, and `rooted`, which runs the tree checks of `evaluate`. Shrinking then pins the environment's side to the witness with `Check::pinned`. The `Pin` carries `Trace.slots`, so `Encoding::fixed` turns every slot atom into a constant, and every later query, dropping a requirement or freeing a group's frame per present instance, runs on the witness's own tree.

`project::verify` turns the witness into notes in `tree()` in `libs/verify/src/project.rs`: where each present slot sits, naming the list only when its owner has more than one; `with no` for each kind that has no present slot but that the product could hold; and the receiver.

```text
Note 2: with `Folder 1` in `Drive`, `Folder 2` in `Folder 1` and `Folder 3` in `Folder 1`

Note 3: with no `File`

Note 4: `Folder 1` receives the event
```

## Contradiction asks again with instances present

`contradiction` asks whether some step with no event meets every requirement, which only the invariants can fail. Over every tree, the empty tree is always a candidate, and `each` over no instances holds, so invariants such as `each Folder shall be ReadOnly` and `each Folder shall be Writable` pass by having no folders. That would leave them to `vacuity`, which reports the symptom, requirements that can never apply, rather than the cause.

So when the first round finds a state, `contradiction` asks a second round with `inhabited(kind)` asserted for every holdable kind at once: at least one present slot of each. Only holdable kinds are asked for, because a product without the Display cannot hold a Button, and requiring one would report a contradiction with no invariant to blame. When only the second round fails, the result is `Contradiction::Found` with `populated` listing those kinds, shrinking drops each invariant while keeping the same `populated`, and the CLI adds:

```text
Note 1: only a state with no instances meets them: none with some `File` and `Folder` does
```

Because the second round asks for every holdable kind together, invariants that only rule out a state with both a file and a folder present also show up here.

## Each product lays out its own slots

`project::verify` calls `slots()` once per product, with that product's components, so a list on an optional component the product lacks has no parents and its kinds are not holdable. Requirements that name those kinds need the component, so they are not in the product either. Products share one check only when their key, `(members, ruled_out, Slots)`, matches, so two products with the same requirements and pins but different layouts are checked apart.

Each product's summary line names the kinds its layout can hold, from `Checked.slots`, which keeps the kinds `Slots::holdable` allows. A product without the Display covers no buttons, so its line names none:

```text
product `basic`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length with up to 3 `Button` instances
```

`--format json`'s top-level `slots` still comes from the layout with every optional component, `Verified.slots`, so it names every kind of the project.

## A worked example: the scripts for two folders and two files

The user docs' worked example runs `examples/drive` at `--slots 2`, with FS-011 saying `each child Item` instead of `each descendant Item`. These excerpts come from the scripts that run sent z3. To capture your own, put a script named `z3` first on `PATH` that saves its standard input with `tee` and then runs the real z3.

The run sent 25 scripts: two `contradiction` rounds, one `conflict` query for each of the eight events, the queries that shrink the `Folder.locked` finding, and the vacuity checks. The excerpts below come from the `Folder.locked` conflict query.

### Nine slot atoms make the layout

The layout gives `Folder 1` one parent, `Folder 2` two, and each file three, so the script declares nine slot atoms and no presence atoms. Presence is the `or` of a slot's atoms:

```text
(declare-const |Folder 1 in Drive.items| Bool)
(declare-const |Folder 2 in Drive.items| Bool)
(declare-const |Folder 2 in Folder 1.items| Bool)
(define-fun |#43| () Bool (or |Folder 2 in Drive.items| |Folder 2 in Folder 1.items|))
(define-fun |#5| () Bool (or |File 1 in Drive.items| |File 1 in Folder 1.items| |File 1 in Folder 2.items|))
```

`Folder 1` has one parent atom, so its presence is that atom itself. No atom puts `Folder 1` in `Folder 2`, so no cycle is possible.

### The tree constraint keeps it a tree

These are parts of `tree`, all conjoined in one assertion:

```text
(define-fun |#103| () Bool (and |Folder 2 in Drive.items| |Folder 2 in Folder 1.items|))
(define-fun |#104| () Bool (not |#103|))
(define-fun |#105| () Bool (not |Folder 2 in Folder 1.items|))
(define-fun |#106| () Bool (or |Folder 1 in Drive.items| |#105|))
(define-fun |#99| () Bool (or |Folder.fileRequested@1| |Folder.locked@1| |Folder.trashed@1| |Folder.unlocked@1|))
(define-fun |#100| () Bool (and |Folder 1 in Drive.items| |#99|))
(define-fun |#101| () Bool (not |receives Folder 1@1|))
(define-fun |#102| () Bool (or |#100| |#101|))
(define-fun |#132| () Bool (or |receives Folder 1@1| |receives Folder 2@1|))
(define-fun |#135| () Bool (not |Folder.locked@1|))
(define-fun |#136| () Bool (or |#132| |#135|))
```

`#104` gives `Folder 2` one place at most, and `#106` says it sits in `Folder 1` only if `Folder 1` is present. `#102` says `Folder 1` receives an event only when it is present and a folder's event fires. `#136` says `Folder.locked` has a folder that receives it.

### Absent slots are guarded out

The one-value check for `Folder 1`'s access at the pre-state holds when the folder has exactly one value or is absent:

```text
(define-fun |#49| () Bool (and |#46| |#48|))
(define-fun |#50| () Bool (not |Folder 1 in Drive.items|))
(define-fun |#51| () Bool (or |#49| |#50|))
```

FS-003 bound to `Folder 1` reads `a descendant File`. `below("Folder 1")` for `File 1` is its two paths down, a direct child or a child of `Folder 2` inside `Folder 1`, and `reached` adds that `File 1` is present:

```text
(define-fun |#256| () Bool (and |File 1 in Folder 2.items| |Folder 2 in Folder 1.items|))
(define-fun |#257| () Bool (or |File 1 in Folder 1.items| |#256|))
(define-fun |#272| () Bool (and |#5| |#257|))
(define-fun |#274| () Bool (and |File 1=Dirty@0| |#272|))
```

### The system's side is bound by forall

The script asserts the event and rules out the other seven, then says that every behaviour breaks something. The tree, the pre-state, and the receivers are declared constants, so z3 chooses them. The post-state and the actions are bound by `forall`:

```text
(assert |Folder.locked@1|)
(assert |#124|)
(assert |#126|)
(assert |#128|)
(assert |#130|)
(assert |#133|)
(assert |#137|)
(assert |#139|)
(assert (forall ((|File 1=Dirty@1| Bool) (|File 2=Dirty@1| Bool) … (|Folder 1.warn@1| Bool) …)
  …))
(check-sat-using (then qe-light smt))
```

z3's model is the witness the user docs draw: `Folder 2` in `Folder 1`, `File 2` in `Folder 2`, `File 1` absent, and `receives Folder 1@1`.

### Pinning folds the tree away

Shrinking pins the environment's side to that witness, so `Encoding::fixed` turns every slot atom, pre-state fact, and receiver into `true` or `false` while the formulas are built. The shrinking scripts declare no slot atoms. The largest declares 26 constants, all at the post-state. `File 1`, absent in the witness, still has its post-state facts declared, because every constant is, but no formula reads them.

## What the bound proves

`contradiction` and `conflict` together prove, by induction, that every run of any length from a state that meets the invariants can continue, on every tree the layout allows: every tree with at most `n` instances of each kind. Three limits follow from the encoding:

- **Size.** A mistake that needs more than `n` instances of a kind, or a chain longer than `n`, is missed. Writing `each child Item` for FS-011's `each descendant Item` in `examples/drive` passes with `--slots 1` and conflicts from `--slots 2`.
- **A fixed tree.** Slot atoms have no tick, so a run keeps its tree. Join, leave, and move would give them two ticks and a frame of their own, and a move could then break the numbering, so the draft proposal for it checks for cycles at both ticks instead.
- **No cutoff.** An unbounded tree would make per-instance states predicates over an instance sort, and the conflict query's `forall` over the system's facts would quantify over predicates, beyond what z3 decides. Cutoff results for parameterised systems suggest a small bound may prove every size for flat lists read only with `each`, `some`, and the bound instance, but nobody has proved one for entail's rules, and `descendant` and `ancestor` make it harder. So the summary keeps its bound.

Formula size grows with the bound: every kind's facts are copied per slot, each slot has an atom per parent it may have, and `below` adds a round per slot. A kind that holds itself grows fastest, since slot `i` has `i` parents of its own kind. `examples/drive` takes 0.4 s at `--slots 2`, 3.7 s at 3, and about 2 minutes at 4; the flat `examples/lifts` takes 1.7 s at 5.

## Tests compare the encoding with the evaluator

As for the rest of the encoding, the slot formulas are tested against `evaluate`, never against another formula. The trees universe in `smt.rs`, `tree_universe()`, enumerates every step over two folder slots, where `Folder 2` may sit in the `Drive` or in either list of `Folder 1`, with each slot's access at both ticks, the events `Folder.locked` and `Drive.sync` or none, which slots receive it, and which do an action. It includes steps `evaluate` rejects, such as `Folder 2` in an absent `Folder 1`, so `tree` is checked against `rooted` on every step, and the one-value check against `mixed` with an absent slot given no value or two. Every requirement of `tree_pool()` and the frame are compared with `evaluate` on each step. `conflict`'s tests run a brute-force search over the same steps, and the cars and memberships universes do the same for action arguments and reference lists. [How entail works](/internals/#verify-double-checks-each-conflict) lists every universe. `slots.rs`'s own tests cover the layout: parents-first numbering, lists under missing components, holdability, and refusing kinds that hold each other.
