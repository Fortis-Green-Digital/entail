---
title: Trees and slots
description: What entail verify checks when lists hold instances, how --slots sets the bound, how to read the notes about where each instance sits, and what a proof up to the bound does and does not cover.
---

When lists hold instances, `entail verify` checks every tree of up to three instances of each kind, in every state, and `--slots` changes that number. A pass means no run of any length on such a tree can break your requirements. It says nothing about larger trees, so pick a bound at least as large as the deepest nesting your requirements depend on.

This page explains what the bound covers, how verify numbers instances, and how to read the notes a finding gives about them. [Lists and instances](/guides/instances/) explains how to write requirements about instances.

## The summary names the bound

Each product's summary line says how many instances of each kind its check covered:

```text
the product with every component: no conflict, for runs of any length with up to 3 `File` and 3 `Folder` instances
```

That line from `examples/drive` means: for every drive with at most 3 folders and at most 3 files, arranged in any way their lists allow, and in any state that meets the invariants, the system can answer every event, however long the run. Zero counts as "up to", so a drive with no folders, or no files, or nothing at all is covered too.

The bound is per kind, not a total. A drive with 4 files and no folders has fewer than 6 instances but more than 3 files, so it is not covered.

`--slots` sets the bound for every kind at once:

```sh
entail verify --slots 2     # every tree of up to 2 instances of each kind
entail verify --slots 4
```

```text
the product with every component: no conflict, for runs of any length with up to 2 `File` and 2 `Folder` instances
```

`--format json` gives the bound as `slots`, such as `{"File": 2, "Folder": 2}`. A project without lists has no bound, so its summary says only "for runs of any length".

Larger bounds take longer, and nesting makes them grow fastest. On the examples:

| Example | Its lists | At 3 | Larger |
| --- | --- | --- | --- |
| `drive` | Folders that hold folders | 3.7 s | 2 minutes at 4 |
| `lifts` | Cars and floors, side by side | 0.3 s | 1.7 s at 5 |
| `access` | Users, on two reference lists | 0.2 s | 1.9 s at 5 |

## Instances are numbered slots

Instances have no names in a spec, so verify gives each kind a fixed number of numbered slots, `Folder 1`, `Folder 2`, `Folder 3`, and lets each slot be **present**, sitting in one list of a parent, or **absent**. Every tree up to the bound is one choice of which slots are present and where each sits. Where each instance sits is fixed for the whole run: no instance is created, deleted, or moved.

Absent slots are not part of the tree. A requirement never reaches one: not as the instance it binds, not through `each`, `some`, or `one`, not through a scope, and not as an action's argument, so `send a Car` always sends a car that exists. An event always goes to a present instance, and a present instance always sits in a present parent, so every instance hangs from a single object such as the drive. A finding never mentions an absent slot.

So the numbers in a finding carry little meaning. A finding may mention `File 2` and `File 3` and no `File 1`: that tree has two files, and slot 1 was not used. One rule shows in the numbers: a folder sits in the drive or in a folder with a lower number, so `Folder 3` may sit in `Folder 1`, and `Folder 1` never sits in `Folder 3`. That rules out a folder inside itself without leaving out any tree. Files may sit in any folder, whatever its number.

## Reading a finding about instances

Take the FS-011 requirement out of `examples/drive`, and locking a folder breaks the invariant that a read-only folder's items are read-only:

```text
Error: `FS-001` and `FS-010` conflict on `Folder.locked`
   ╭─[ specs/folder.spec.entail:6:13 ]
   │
 6 │ requirement FS-001 { when locked, the Folder shall be ReadOnly }
   │             ───┬──
   │                ╰──── change one of these, or add an invariant that rules out this state, so that the system can answer `Folder.locked`
   │
   ├─[ specs/item.spec.entail:6:11 ]
   │
 6 │ invariant FS-010 { while the Folder is ReadOnly, each child Item of the Folder shall be ReadOnly }
   │           ───┬──
   │              ╰──── conflicts with it
   │
   │ Note 1: from the state where Folder 1 is Writable, Folder 2 is Writable and Folder 3 is Writable
   │
   │ Note 2: with `Folder 1` in `Drive`, `Folder 2` in `Folder 1` and `Folder 3` in `Folder 1`
   │
   │ Note 3: with no `File`
   │
   │ Note 4: `Folder 1` receives the event
   │
   │ Note 5: in every product
───╯
```

Read the notes in order:

1. **The state** lists every present instance's states before the event. Only present instances appear.
2. **The tree** says where each present instance sits. Here the drive holds `Folder 1`, and `Folder 1` holds `Folder 2` and `Folder 3`.
3. **The empty kinds**: "with no `File`" names each kind the tree has no instance of.
4. **The receiver** is the instance the event happens to. `Folder 1` is locked, becomes ReadOnly, and its `Folder 2` and `Folder 3` stay Writable, which FS-010 forbids.
5. **The products** the conflict appears in.

Draw the tree from note 2 when a finding is hard to follow; most of a conflict is visible in it.

A finding appears once per event, not once per instance: verify asks one question per event, `Folder.locked`, and lets the choice of which folder is locked be part of the answer. The receiver note names the one it chose. Any other folder that shows the problem would do as well, so fixing the requirement fixes them all.

The tree note names a list only when the owner has more than one, as in this note from `examples/lifts`, where the dispatcher holds both `cars` and `floors`:

```text
Note 2: with `Floor 1` in `floors` of `Dispatcher`
```

When the frame rule keeps a state that blocks the step, a note names the instance, as in "`File 2` keeps `Writable`, because no requirement that applies from this state sets it on `Folder.locked`". [Conflicts](/verify/conflicts/#states-that-keep-their-value) explains that note.

## Empty lists are checked too

Because "up to three" includes none, verify checks steps where a list is empty. In `examples/lifts`, `LIFT-001` sends an idle car to each call only `while a Car is Idle`. Without that guard, a call to an empty bank has no car to send:

```entail
requirement LIFT-001 { when Floor.called, the Dispatcher shall send a Car }
```

```text
Error: `LIFT-001` conflicts with itself on `Floor.called`
   ╭─[ specs/dispatch.spec.entail:8:13 ]
   │
 8 │ requirement LIFT-001 { when Floor.called, the Dispatcher shall send a Car }
   │             ────┬───
   │                 ╰───── change one of these, or add an invariant that rules out this state, so that the system can answer `Floor.called`
   │
   │ Note 1: from any state
   │
   │ Note 2: with `Floor 1` in `floors` of `Dispatcher`
   │
   │ Note 3: with no `Car`
   │
   │ Note 4: `Floor 1` receives the event
   │
   │ Note 5: in every product
───╯
```

"with no `Car`" names each kind the tree has no instance of. "from any state" means the step starts with no state to list: floors and the dispatcher have no states, and there are no cars. A bank where every car is busy fails the same way, and which of the two verify reports depends on the solver.

### Invariants that only an empty tree meets

Two invariants such as these contradict, but a drive with no folders meets both, since `each` over no folders holds:

```entail
invariant FS-090 { each Folder shall be ReadOnly }
invariant FS-091 { each Folder shall be Writable }
```

So verify asks whether the invariants can hold twice: over every tree, and again over trees with at least one instance of each kind the product can hold. When only the second question fails, the finding says so:

```text
Error: `FS-090` and `FS-091` contradict
    ╭─[ specs/folder.spec.entail:18:11 ]
    │
 18 │ invariant FS-090 { each Folder shall be ReadOnly }
    │           ───┬──
    │              ╰──── change one of these, so that some state meets them all
 19 │ invariant FS-091 { each Folder shall be Writable }
    │           ───┬──
    │              ╰──── contradicts it
    │
    │ Note 1: only a state with no instances meets them: none with some `File` and `Folder` does
    │
    │ Note 2: in every product
────╯
```

## Each product has its own trees

A list on an optional component holds nothing in a product without that component. Give the thermostat's optional Display a list of buttons:

```entail
object Display {
  show(Message)
  has buttons: Button[]
}

object Button {
  light = Lit | Dark
  on press()
}
```

Products `basic` and `eu` ship no Display, so their trees have no buttons, and requirements about buttons are not in them. Only `with-display` has buttons, so only it finds a conflict between `each Button shall be Lit` and `when press the Button shall be Dark`:

```text
   │ Note 2: with `Button 1` in `Display`
   │
   │ Note 3: `Button 1` receives the event
   │
   │ Note 4: in product `with-display`
```

A finding never says "with no `Button`" in a product that cannot hold one, and its summary line names only the kinds it can hold. With the conflict fixed, the products read:

```text
product `basic`: no conflict, for runs of any length
product `eu`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length with up to 3 `Button` instances
```

`--format json` gives the bound of the product with every component as `slots`, so it names `Button` too.

## A worked example: two folders and two files

This example follows one mistake through verify at `--slots 2`, from the slots it lays out to the finding it reports and the fix. It starts from `examples/drive` with one word changed in FS-011, `child` where the example says `descendant`:

```entail
invariant FS-010 { while the Folder is ReadOnly, each child Item of the Folder shall be ReadOnly }
requirement FS-011 { when locked, each child Item of the Folder shall be ReadOnly }
```

FS-010 says a read-only folder's own items are read-only. FS-011 is meant to keep that true when a folder is locked, but it reaches only one level down.

### Step 1: verify lays out four slots

With `--slots 2`, each kind gets two slots. A folder may sit in the drive or in a folder with a lower number, and a file in the drive or in any folder:

| Slot | May sit in |
| --- | --- |
| `Folder 1` | `Drive` |
| `Folder 2` | `Drive` or `Folder 1` |
| `File 1` | `Drive`, `Folder 1`, or `Folder 2` |
| `File 2` | `Drive`, `Folder 1`, or `Folder 2` |

Each slot may also be absent. `Folder 1` may not sit in `Folder 2`, which is what keeps a folder from ending up inside itself.

### Step 2: those slots make 54 trees

The folders can sit in five ways: no folders, `Folder 1` alone, `Folder 2` alone, both in the drive, or `Folder 2` inside `Folder 1`. Each file is then absent, in the drive, or in one of the present folders, which gives 4, 9, 9, 16, and 16 trees, 54 in all. Some have the same shape, such as `Folder 1` alone and `Folder 2` alone, and the empty drive is one of them.

Verify checks every one of the 54, with every state that meets the invariants, in one question per event.

### Step 3: verify asks about `Folder.locked`

For the event `Folder.locked`, verify asks: is there a tree, a state that meets every invariant, and a folder to lock, such that every way the system could answer breaks some requirement? It chooses the folder too, so one question covers locking either one. It finds one:

```text
Error: `FS-010` and `FS-011` conflict on `Folder.locked`
   ╭─[ specs/item.spec.entail:6:11 ]
   │
 6 │ invariant FS-010 { while the Folder is ReadOnly, each child Item of the Folder shall be ReadOnly }
   │           ───┬──
   │              ╰──── change one of these, or add an invariant that rules out this state, so that the system can answer `Folder.locked`
 7 │ requirement FS-011 { when locked, each child Item of the Folder shall be ReadOnly }
   │             ───┬──
   │                ╰──── conflicts with it
   │
   │ Note 1: from the state where File 2 is Writable, File 2 is Dirty, Folder 1 is Writable and Folder 2 is Writable
   │
   │ Note 2: with `File 2` in `Folder 2`, `Folder 1` in `Drive` and `Folder 2` in `Folder 1`
   │
   │ Note 3: `Folder 1` receives the event
   │
   │ Note 4: in every product
   │
   │ Note 5: `File 2` keeps `Writable`, because no requirement that applies from this state sets it on `Folder.locked`
───╯
```

### Step 4: draw the tree from the notes

Note 2 gives the tree, Note 1 the states before the event, and Note 3 the folder that is locked. `File 1` appears in neither, so it is absent:

```text
Drive
└── Folder 1    Writable, receives locked
    └── Folder 2    Writable
        └── File 2    Writable, Dirty
```

The state meets FS-010, since no folder is read-only yet. Now follow the step:

1. FS-011 locks `Folder 1`'s own items, so `Folder 2` becomes ReadOnly.
2. FS-010 must hold after the step, so `Folder 2`'s own items must be ReadOnly too, and that means `File 2`.
3. No requirement sets `File 2` on this step: FS-011 reaches only `Folder 1`'s children, and FS-020 and FS-021 answer a file's own events. So `File 2` keeps Writable, as Note 5 says, and FS-010 breaks.

FS-001, which makes `Folder 1` ReadOnly, is not named. Without it, `Folder 2` still becomes ReadOnly through FS-011, and the same file breaks FS-010, so the conflict needs only FS-010 and FS-011. FS-003 does apply here, because `File 2` is Dirty, but it only asks `Folder 1` to warn, which the system can always do.

### Step 5: the bound decides whether it shows

The tree needs a file two folders below the locked one, so it needs two folder slots. At `--slots 1` no folder can hold a folder, and verify passes:

```text
the product with every component: no conflict, for runs of any length with up to 1 `File` and 1 `Folder` instances
```

### Step 6: fix and verify again

Changing `child` back to `descendant` makes FS-011 set every item below the locked folder, `File 2` included, and verify passes:

```text
the product with every component: no conflict, for runs of any length with up to 2 `File` and 2 `Folder` instances
```

The pass covers all 54 trees, from every state that meets the invariants, for runs of any length. It says nothing about a drive with three folders, which the default `--slots 3` covers.

## What a pass proves

A pass proves that no run of any length, on any tree within the bound, reaches a step the system cannot answer. It does not cover:

- **Larger trees.** A mistake that needs more instances than the bound, or a deeper chain, is missed.
- **Trees that change.** A run keeps the tree it starts with, so creating, deleting, and moving instances is not checked.
- **Timings.** As everywhere in entail.

The first one matters most. In [the worked example](#a-worked-example-two-folders-and-two-files), a mistake in `examples/drive` passes at `--slots 1` and conflicts from `--slots 2`, because it shows only on a file two folders below the one locked.

So choose `--slots` from your requirements: a mistake shows only on a tree that has it. A mistake that needs two instances to differ, as an idle car beside a busy one, needs two slots of that kind. The default of three covers chains three deep and three instances side by side; raise it when a requirement reaches further.

Verify cannot check unbounded trees: with any number of instances, the question it asks Z3 about every behaviour of the system is beyond what Z3 decides.

## Kinds that hold each other

A kind may hold itself, as a folder holds folders. Two kinds that hold each other through their lists, as a team holding projects that hold teams, cannot be verified yet, and verify stops before asking anything:

```text
error: cannot verify `Project` and `Team` yet: each holds the other through a cycle of lists, and `verify` numbers the slots of a kind that holds itself only
```

`entail check` accepts such a project. A union of the two does not help, because each kind still holds the other. To verify it today, merge them into one kind that holds itself, with a state group that says which it is:

```entail
enum Role = TeamUnit | ProjectUnit

object Company { has units: Unit[] }

object Unit {
  role: Role
  status = Active | Closed
  has units: Unit[]
  on close()
}
```

```text
the product with every component: no conflict, for runs of any length with up to 3 `Unit` instances
```
