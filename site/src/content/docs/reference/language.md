---
title: Language
description: The entail language's items, object properties, requirement grammar, names, and reserved keywords.
---

An entail file is a flat list of items. Each starts with its own keyword, and an object, enum, union, requirement, or invariant may have attributes above it. A `//` comment runs to the end of its line.

## Items

| Item | Form | Allowed in |
| --- | --- | --- |
| Import | `import a.b.c` | both |
| Object | `object Name { property* }` | `.onto.entail` |
| Enum | `enum Name = A \| B …` | `.onto.entail` |
| Refinement | `enum Name.Value = A \| B …`, in the enum's own file | `.onto.entail` |
| Union | `union Name = Object \| Object …` | `.onto.entail` |
| Subject | `subject Name`, once | `.spec.entail` |
| Named object | `object Name`, with no block | `.spec.entail` |
| Requirement | `requirement ID { … }` | `.spec.entail` |
| Invariant | `invariant ID { … }`, with no `when` or `if` and a state response | `.spec.entail` |

## Object properties

```text
const? name = Value | Value …     a state group of its own values
const? name: Enum                 a state group of an enum's values
on name()                         an event the object receives
name()                            an action
name(Type)                        an action that takes a value of an enum, or an object or union
has name: Object                  a component
has name?: Object                 an optional component
has name: Type[]                  an owning list of an object or union
name: Type[]                      a reference list, which picks from instances owned elsewhere
```

Each property may have attributes above it. [Ontology](/guides/ontology/) and [Lists and instances](/guides/instances/) explain them.

## Requirements

```text
Attribute*
(requirement | invariant) ID {
  (where Condition (and Condition)*)?
  (while State (and State)*)?
  (when Trigger | if Trigger then)?
  Target shall not? Response
}

Condition = Component | Object is Value
State     = Reach is (name | not? in list of the? Object)
Trigger   = (Owner.)? event | (Owner.)? action Argument?
Response  = action Value? | be Value
          | add Member to list | remove Member from list
Reach     = the? Name
          | Quantifier Name
          | Quantifier (child | descendant | ancestor | list) Kind of the? Object
          | the parent Kind of the? Object
Target    = the Name
          | Quantifier Name
          | Quantifier (child | descendant | ancestor | list) Kind of the? Object
          | the parent Kind of the? Object
Quantifier = each | some | one
Value     = Quantifier? name
Member    = (the | each)? Kind
Attribute = #[key = "text" (, key = "text")*]
```

An attribute holds text entail does not check. The keys are `note`, for a reader's note such as `#[note = "within 1 s"]`, which only a requirement or invariant takes, and `description`; each key appears once per item. A requirement answers a trigger, or forbids an action with `shall not`; a rule with no trigger and a state response is an `invariant`, which holds in every state.

The parser accepts conditions in any order and number, then reports what is wrong with them, so you get a message about the order instead of a list of tokens. [Requirements](/guides/requirements/) and [Steps and state](/guides/steps/) explain what each part means.

## Names

A name starts with a letter and continues with letters, digits, and `_`, so write it in camelCase, as in `shutDown`, or snake_case, as in `heat_mode`. A requirement ID may also hold `-`, as in `THERM-001`; any other name with `-` is an error that suggests both spellings. A module path joins names with `.`, so an ontology file's folders and name follow the same rule.

## Reserved keywords

These words are keywords, so none can be a name. Some are reserved for later versions, so that adding a feature never turns a name a spec already uses into a keyword.

```text
import  requirement  invariant  object  subject  enum  union
the  shall  be  not  is  of  and  or
when  while  if  then  where
has  on  const  each  some  one
child  descendant  parent  ancestor  in  add  remove  to  from
within  every  after  between  before  for  until
immediately  eventually  always  initially  input
```

## Errors

A broken item does not hide the ones after it: entail reports it and keeps checking the rest of the file, so one run shows every problem. Inside an object's block, a broken property does not hide the properties after it either.
