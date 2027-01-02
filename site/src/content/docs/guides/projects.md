---
title: Projects and modules
description: How entail finds a project's files, names modules, and resolves imports.
---

A project is a folder with an `entail.toml` and the `.entail` files under it. Each file's name says its role:

- **`.onto.entail`** files hold definitions. Each is a module, named by its path under an ontology root: `ontology/hvac/sensors.onto.entail` is the module `hvac.sensors`.
- **`.spec.entail`** files hold requirements, after a `subject` line and an `object` line for each other object they read. Nothing imports them.

Any other name is an error that asks for one of the two. So is a requirement, invariant, `subject` line, or `object` line without a block in an ontology file, a definition in a spec file, or an ontology file that no import could name, such as one outside the ontology roots or with a `.` in a folder or file name.

## entail.toml

```toml
[project]
base_iri = "https://example.com/thermostat#"

[paths]
specs = ["specs"]
ontology = ["ontology"]
```

`base_iri` is required. The `specs` and `ontology` paths default to the values above. Ontology roots may not overlap, so each file has one module name. [The configuration reference](/reference/config/) lists every key.

### Why a project has a base IRI

The base IRI keeps open the option of referring to a project's rules and terms from anywhere, not only from inside the project. An IRI is a web-style address, which may hold non-ASCII characters. Adding a name to `base_iri` gives that name an address no other project shares: with the base above, the `Thermostat` object would be `https://example.com/thermostat#Thermostat`. That is why the base must end in `#` or `/`.

Any tool outside entail could use such addresses to point at a rule or term, such as an issue tracker, a test report, or an RDF/OWL ontology. entail has none of these integrations yet, and `entail check` and `entail verify` never use the value. The key is required now so a project picks its addresses before anything refers to them, because changing the base later would change every address. The address need not load in a browser. Pick one under a domain you control, so no other project's names can share it.

## Imports

`import hvac.sensors` makes the module's terms available in the file that imports it.

**Imports are not transitive for names.** A file may name only objects, enums, and unions defined in it or in a module it imports directly. The `thermostat` module imports `devices`, because its `health: Health` names an enum that `devices` defines:

```entail
import devices

object Thermostat {
  health: Health
}
```

A spec file needs no import for values: naming an object with `subject` or `object` brings its states, so the example spec writes `while Thermostat is Healthy` with only `import thermostat`.

If you name a term from a module you did not import, entail says where it is, at the first place you used it:

```text
Error: `Health` is defined in `devices`; add `import devices`
    ╭─[ ontology/thermostat.onto.entail:15:11 ]
    │
 15 │   health: Health
    │           ───┬──
    │              ╰──── this file does not import that module
    │
    ├─[ ontology/devices.onto.entail:2:6 ]
    │
  2 │ enum Health = Healthy | Faulted
    │      ───┬──
    │         ╰──── defined here
────╯
```

A missing module is flagged at its `import`. An import cycle is flagged once, at the first file's `import`, with labels that lead around the cycle.

## Which files a check reads

With no files, `entail check` finds `entail.toml` in the current folder or a parent and checks every `.entail` file under the roots, without following symlinks below a root. A project with no files is an error.

With files, `entail check` checks those and reports only on them, after loading every module they import. Each file belongs to the project whose `entail.toml` is nearest above it. A file in no project uses its own folder as the ontology root.

Some checks, such as whether every product's components and pins exist, need the whole project, so only a run with no files makes them.
