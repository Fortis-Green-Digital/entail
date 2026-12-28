---
title: Language
description: The entail language's items, requirement grammar, names, and reserved keywords.
---

An entail file is a flat list of items. Each starts with its own keyword, and a requirement or invariant may have attributes above it. A `//` comment runs to the end of its line.

## Items

| Item | Form | Allowed in |
| --- | --- | --- |
| Import | `import a.b.c` | both |
| Requirement | `requirement ID { … }` | `.spec.entail` |
| Invariant | `invariant ID { … }`, with no `when` or `if` and a `shall be` response | `.spec.entail` |
| Class | `class Name` or `class Name : Super`, then an optional `"note"` | `.onto.entail` |
| State group | `state Group of Class = Value \| Value …` | `.onto.entail` |
| Event | `event Name` | `.onto.entail` |
| Feature | `feature Name` | `.onto.entail` |
| Action | `action name` or `action name(Class)` | `.onto.entail` |

## Requirements

```text
Attribute*
(requirement | invariant) ID {
  (where Feature (and Feature)*)?
  (while State (and State)*)?
  (when Event | if Event then)?
  the System shall not? (action Object? | be Value)
}

State = the? Subject is Value
Attribute = #[Key = "text" (, Key = "text")*]
```

An attribute holds text entail does not check. The keys are `note`, for a reader's note such as `#[note = "within 1 s"]`, and `description`; each key appears once per item. A requirement answers a trigger, or forbids an action with `shall not`; a rule with no trigger and a `shall be` response is an `invariant`, which holds in every state.

The parser accepts conditions in any order and number, then reports what is wrong with them, so you get a message about the order instead of a list of tokens. [Requirements](/guides/requirements/) and [Steps and state](/guides/steps/) explain what each part means.

## Names

A name starts with a letter and continues with letters, digits, `_`, and `-`, so `shut-down` and `THERM-001` are names. A module path joins names with `.`.

## Reserved keywords

These words are keywords, so none can be a name. Some are reserved for later versions, so that adding a feature never turns a name a spec already uses into a keyword.

```text
import  requirement  invariant  class  action  state  event  feature  input
the  shall  be  not  is  of  and  or
when  while  if  then  where
within  every  after  between  before  for  until
immediately  eventually  always  initially
object  subject  enum  union
has  on  const  each  some  one
child  descendant  parent  ancestor  in  add  remove  to  from
```

The characters `?`, `[`, and `]` outside an attribute are reserved the same way.

## Errors

A broken item does not hide the ones after it: entail reports it and keeps checking the rest of the file, so one run shows every problem.
