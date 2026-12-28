---
title: Projects and modules
description: How entail finds a project's files, names modules, and resolves imports.
---

A project is a folder with an `entail.toml` and the `.entail` files under it. Each file's name says its role:

- **`.onto.entail`** files hold definitions. Each is a module, named by its path under an ontology root: `ontology/hvac/sensors.onto.entail` is the module `hvac.sensors`.
- **`.spec.entail`** files hold requirements. Nothing imports them.

Any other name is an error that asks for one of the two. So is a requirement or invariant in an ontology file, a definition in a spec file, or an ontology file that no import could name, such as one outside the ontology roots or with a `.` in a folder or file name.

## entail.toml

```toml
[project]
base_iri = "https://example.com/thermostat#"

[paths]
specs = ["specs"]
ontology = ["ontology"]
```

`base_iri` is required. The `specs` and `ontology` paths default to the values above. Ontology roots may not overlap, so each file has one module name. [The configuration reference](/reference/config/) lists every key.

## Imports

`import hvac.sensors` makes the module's terms available in the file that imports it.

**Imports are not transitive.** A file may name only terms defined in it or in a module it imports directly. The example spec imports `devices` as well as `thermostat`, because it names `Healthy`, which `devices` defines:

```entail
import devices
import thermostat
```

If you name a term from a module you did not import, entail says where it is, at the first place you used it:

```text
`Device` is defined in `devices`; add `import devices`
```

A missing module is flagged at its `import`. An import cycle is flagged once, at the first file's `import`, with labels that lead around the cycle.

## Which files a check reads

With no files, `entail check` finds `entail.toml` in the current folder or a parent and checks every `.entail` file under the roots, without following symlinks below a root. A project with no files is an error.

With files, `entail check` checks those and reports only on them, after loading every module they import. Each file belongs to the project whose `entail.toml` is nearest above it. A file in no project uses its own folder as the ontology root.

Some checks, such as whether every product's features exist, need the whole project, so only a run with no files makes them.
