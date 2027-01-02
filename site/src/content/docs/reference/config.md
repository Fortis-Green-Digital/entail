---
title: entail.toml
description: Every key in a project's entail.toml.
---

`entail.toml` marks a project's root folder. This one sets every key:

```toml
[project]
base_iri = "https://example.com/thermostat#"

[paths]
specs = ["specs"]
ontology = ["ontology"]

[products]
basic = ["Thermostat.market = US"]
eu = ["Thermostat.market = EU"]
with-display = ["Display"]
```

| Key | Required | Default | Meaning |
| --- | --- | --- | --- |
| `project.base_iri` | yes | | The prefix that would give each rule and term a universal address for tools outside entail, such as `https://example.com/thermostat#Thermostat`. No tool uses it yet, and checks never read the value; [Projects and modules](/guides/projects/#why-a-project-has-a-base-iri) says why the key is required now. Absolute, ending in `#` or `/`, and only IRI characters. |
| `paths.specs` | no | `["specs"]` | Folders that hold `.spec.entail` files. |
| `paths.ontology` | no | `["ontology"]` | Ontology roots. A module's name is its path under one. Roots may not overlap. |
| `products.<name>` | no | | A product that ships, named with letters, digits, `-`, and `_` only, since `entail diagram` names files after it: its optional components, by name, and its pins, as `"Owner.group = Value"`. Each component must be an optional one the ontology defines, and one below another optional component needs that one listed too. Each pin gives a `const` group one of its values, at most once per product; a group left open is checked for every value. Without the table, one product has every optional component and every `const` group open. |

entail checks one step at a time, so it has no time settings. A `[time]` or `[verify]` table from an older project is an error that asks you to remove it, here at the end of the example's `entail.toml`:

```text
Error: entail checks one step at a time, so it has no `[time]` settings
    ╭─[ entail.toml:19:2 ]
    │
 19 │ [time]
    │  ──┬─
    │    ╰─── remove `[time]`
────╯
```

When `entail.toml` has a problem, entail reports only that: JSON output has one entry, with the path `entail.toml`, in place of the project's files.
