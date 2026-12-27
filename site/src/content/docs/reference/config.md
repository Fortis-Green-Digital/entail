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
basic = []
with-display = ["Display"]
```

| Key | Required | Default | Meaning |
| --- | --- | --- | --- |
| `project.base_iri` | yes | | The IRI the ontology's terms will hang off. Absolute, ending in `#` or `/`, and only IRI characters. |
| `paths.specs` | no | `["specs"]` | Folders that hold `.spec.entail` files. |
| `paths.ontology` | no | `["ontology"]` | Ontology roots. A module's name is its path under one. Roots may not overlap. |
| `products.<name>` | no | | A product that ships and its features. Every feature must be defined in the ontology. Without the table, every feature ships in one product. |

entail checks one step at a time, so it has no time settings. A `[time]` or `[verify]` table from an older project is an error that asks you to remove it:

```text
Error: entail checks one step at a time, so it has no `[time]` settings
    ╭─[ entail.toml:16:2 ]
    │
 16 │ [time]
    │  ──┬─
    │    ╰─── remove `[time]`
────╯
```

When `entail.toml` has a problem, entail reports only that: JSON output has one entry, with the path `entail.toml`, in place of the project's files.
