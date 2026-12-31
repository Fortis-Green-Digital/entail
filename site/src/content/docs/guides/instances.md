---
title: Lists and instances
description: Lists that hold any number of instances, how requirements reach them, actions that take one, and reference lists such as an allow list.
---

A thermostat is one thing, but a drive holds any number of folders and files, and a lift bank any number of cars. A list property holds instances like these. Each object a list holds is a kind: it has any number of unnamed instances, each with its own states.

## Lists make kinds

`has items: Item[]` says that the drive owns any number of items. The `examples/drive` project holds folders and files, and a folder may hold folders to any depth:

```entail
enum Access = Writable | ReadOnly
enum Changes = Clean | Dirty

union Item = Folder | File

#[description = "A shared drive"]
object Drive {
  has items: Item[]
}

object Folder {
  access: Access
  has items: Item[]
  on locked()
  on unlocked()
  on fileRequested()
  on trashed()
  warn()
  createFile()
  delete()
}

object File {
  access: Access
  changes: Changes
  on edited()
  on saved()
  on dropped()
  on trashed()
  backup()
  moveTo(Folder)
  delete()
}
```

A run keeps the tree it starts with, so `createFile`, `delete`, and `moveTo` are actions like `backup`: a requirement can say the system does them, and the folders and files stay where they were. `verify` does not check what holds after a move, such as whether a file moved into a read-only folder is read-only.

`union Item = Folder | File` is a choice between objects: an item is a folder or a file. A union lists objects only, all of them kinds or none. An object may sit in several unions.

A list marked `has` owns what it holds. Each instance sits in exactly one owning list, so the instances form a tree under single objects such as the drive. A kind may hold itself through a list, as a folder does, but it has no components and no `const` group, and is never also a component.

## A requirement binds one instance

A bare kind in a requirement is the one instance the requirement is about:

```entail
import filesystem
subject File

requirement FS-020 { while the File is Writable, when edited, the File shall be Dirty }
```

The trigger `edited` is a file's event, so the requirement binds the file that receives it, and `File` means that file throughout. Without such a trigger, a requirement binds the first bare kind it names and holds for each instance in turn. It binds only one, so a second bare kind is an error:

```text
Error: `File` would bind a second instance
    ╭─[ specs/folder.spec.entail:22:28 ]
    │
 22 │ requirement FS-030 { while File is Dirty when locked the Folder shall warn }
    │                            ──┬─               ───┬──
    │                              ╰──────────────────────── a requirement binds one instance; write `each File` or `some File`
    │                                                  │
    │                                                  ╰──── the trigger binds the instance that receives it, or that its action is done with
────╯
```

## Quantifiers and scopes reach the others

`each`, `some`, `one`, and `a` reach other instances, and a scope says where they are, from the bound instance or from a single object. [How many a requirement means](/guides/requirements/#how-many-a-requirement-means) says what each word means where it stands:

| Scope | Reaches |
| --- | --- |
| `each child Item of the Folder` | The items in the folder's own lists. |
| `each items Item of the Folder` | The items in its list named `items`. Name the list when the folder has two lists of that kind. |
| `a descendant File of the Folder` | Files in its lists, their lists, and so on. |
| `the parent Folder of the File` | The folder that holds the file. An instance has one parent, so `parent` takes no quantifier. |
| `each ancestor Folder of the Folder` | Its parent, that one's parent, and so on. |

```entail
import filesystem
subject Folder
object File

requirement FS-001 { when locked, the Folder shall be ReadOnly }

// A folder inside a read-only one stays read-only.
requirement FS-002 {
  while each ancestor Folder of the Folder is Writable,
  when unlocked,
  the Folder shall be Writable
}

#[note = "unsaved changes"]
requirement FS-003 { while a descendant File of the Folder is Dirty, when locked, the Folder shall warn }
```

A state response over instances takes the bound instance or `each`, as in `when locked, each descendant Item of the Folder shall be ReadOnly`. `some`, `one`, and `a` are errors there, because which instances change would be the system's guess.

## Verify checks every tree up to a size

`entail verify` cannot check every possible drive, so it checks every tree of up to three instances of each kind: every way three folders and three files can sit, none included, and every state each can be in. `--slots` changes the size, and the summary names it:

```text
the product with every component: no conflict, for runs of any length with up to 3 `File` and 3 `Folder` instances
```

Findings number instances `Folder 1` up, and notes say where each sits and which one received the event. [Trees and slots](/verify/trees/) explains how to read them, how to choose `--slots`, and what a pass within the bound does not prove.

## Actions that take an instance

An action may take an object, so a requirement can leave the choice of which instance to the system. In `examples/lifts`, the dispatcher sends one idle car to each call:

```entail
object Dispatcher {
  has cars: Car[]
  has floors: Floor[]
  send(Car)
  refuse()
}
```

```entail
import lifts
subject Dispatcher
object Car
object Floor

requirement LIFT-001 { while a Car is Idle, when Floor.called, the Dispatcher shall send a Car }

// Busy and out-of-service cars alike, through the refinement of `Unavailable`.
requirement LIFT-002 { while the Car is Unavailable, the Dispatcher shall not send the Car }
```

`a Car` reads as English does: in the `while` state, at least one car is idle, and in the response, the dispatcher sends exactly one car, whichever it picks. `send some Car` would also let it send two. LIFT-002 binds the car it names, so it holds for each car in turn and forbids sending any unavailable one.

What being sent does to a car is the car's business, so the car's own spec says it. Another object's action can trigger a requirement in the same step, and binds the instance it is done with:

```entail
requirement LIFT-012 { when Dispatcher.send the Car, the Car shall be Busy }
```

## Reference lists pick from instances owned elsewhere

A list without `has` owns nothing. It picks from instances an owning list holds somewhere else, and who is on it is state that changes from step to step. In `examples/access`, the site owns its users, and the door keeps two lists of them:

```entail
#[description = "A building's users and its door"]
object Site {
  has users: User[]
  has door: Door
}

object Door {
  allowed: User[]
  denied: User[]
  open()
}

object User {
  on granted()
  on banned()
  on badged()
}
```

The same user can be on both lists at once, and that is the state an access policy must rule out. Requirements read and set membership like any state:

| Form | Means |
| --- | --- |
| `while the User is in allowed of the Door` | The user is on the list before the step. |
| `while the User is not in denied of the Door` | The user is not on it before the step. |
| `the Door shall add the User to its allowed` | The user is on it after the step. |
| `the Door shall remove the User from its allowed` | The user is not on it after the step. |
| `each allowed User of the Door` | Every user on the list, as a scope. |

The list's owner changes it, so these responses go in the owner's spec. `add` and `remove` say what holds after the step, whether or not it held before, and take the bound user or `each`. `shall not add` is an error whose label offers `shall remove`. In the first version, a reference list belongs to a single object, never to a kind.

```entail
requirement ACC-002 { when User.banned, the Door shall add the User to its denied }

#[note = "No user is allowed and denied at once"]
invariant ACC-010 {
  while the User is in denied of the Door,
  the Door shall remove the User from its allowed
}
```

A user's membership keeps its value unless a requirement names it. The example's `ACC-003` removes a banned user from `allowed`. Without it, banning an allowed user leaves them on both lists:

```text
Error: `ACC-002` and `ACC-010` conflict on `User.banned`
    ╭─[ specs/door.spec.entail:12:13 ]
    │
 12 │ requirement ACC-002 { when User.banned, the Door shall add the User to its denied }
    │             ───┬───
    │                ╰───── change one of these, or add an invariant that rules out this state, so that the system can answer `User.banned`
    │
 28 │ invariant ACC-010 {
    │           ───┬───
    │              ╰───── conflicts with it
    │
    │ Note 1: from the state where User 2 is in allowed of Door and User 2 is not in denied of Door
    │
    │ Note 2: with `User 2` in `Site`
    │
    │ Note 3: `User 2` receives the event
    │
    │ Note 4: in every product
    │
    │ Note 5: `User 2` keeps `in allowed of Door`, because no requirement that applies from this state sets it on `User.banned`
────╯
```
