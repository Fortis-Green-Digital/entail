---
title: Products
description: Ship optional components and product settings, and verify each product that ships.
---

Many systems ship in several versions: one with a display and one without, say, or one built for the EU and one for the US. entail models each version as a product: which optional components it has, and the value it gives each product setting.

## Optional components

An optional component is marked `?` in its owner's block:

```entail
object Thermostat {
  has display?: Display
}
```

A requirement that names the display, or anything below it, applies only in products that ship it. It says so with `where Display`, or by sitting in a spec file whose subject is the display, which counts the same.

## Product settings

A `const` state group is a setting that each product decides:

```entail
object Thermostat {
  const market = EU | US
}
```

No requirement may set it, so it keeps its value through every step of a run. `where` reads it, as in a rule only EU products follow:

```entail
#[note = "EU product rules ask for a fault record"]
requirement THERM-013 {
  where the Thermostat is EU,
  when sensorFault,
  the Thermostat shall log some Error
}
```

`while` may not read a `const` state, and `where` may read only `const` states.

## List the products

List the products that ship in `entail.toml`. Each entry lists optional components by name and pins settings with `=`:

```toml
[products]
basic = ["Thermostat.market = US"]
eu = ["Thermostat.market = EU"]
with-display = ["Display"]
```

A product's name may use only letters, digits, `-`, and `_`, because [`entail diagram --solve`](/tools/diagrams/#the-steps-diagram) draws each product's states in a file named after it. A product that leaves a setting open, as `with-display` does here, is checked for every value, each fixed for the whole run. Without a `[products]` table, entail checks one product with every optional component and every setting open.

Every name a product lists must be an optional component the ontology defines, a product that lists a component below another optional one must list that one too, and each pin must give a `const` group one of its values:

```text
Error: `Thermostat.mode` is not `const`, so no product can set it
    ╭─[ entail.toml:15:10 ]
    │
 15 │ basic = ["Thermostat.mode = Idle", "Screen"]
    │          ────────────┬───────────
    │                      ╰───────────── pin a group marked `const` in its object's block
────╯
Error: product `basic` lists `Screen`, which the ontology does not define
    ╭─[ entail.toml:15:36 ]
    │
 15 │ basic = ["Thermostat.mode = Idle", "Screen"]
    │                                    ────┬───
    │                                        ╰───── list an optional component, one marked `has name?:` in its owner
────╯
error: fix these problems before verifying
```

## Verify each product

`entail verify` checks each product on its own, with the requirements that apply to it. A conflict that only happens with a display shows up in `with-display` and not in `basic`. Each conflict and contradiction says which products it is in:

```text
Note 2: in products `basic`, `eu`, `with-display`
```

The last lines sum up each product:

```text
product `basic`: no conflict, for runs of any length
product `eu`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length
```

Without a `[products]` table, a finding says `in every product`, or, when it needs a component, ``only in a product with `Display` ``. When a conflict starts from one value of an open setting, a note names it:

```text
    │ Note 2: only in a product with `Display`
    │
    │ Note 3: with `Thermostat.market` = EU
```

The summary then reads:

```text
the product with every component: no conflict, for runs of any length
```

## Requirements in no product

A requirement whose `where` no listed product meets is in no product, so nothing checks it. `entail verify` warns about it but does not fail. Here `with-display` pins the market to US, so no product has both a display and the EU market:

```text
Warning: `THERM-014` is in no product
    ╭─[ specs/display.spec.entail:20:13 ]
    │
 20 │ requirement THERM-014 { where Thermostat is EU when Thermostat.reset the Display shall show Reading }
    │             ────┬────
    │                 ╰────── list a product with all of its `where` components, and pins that meet its `where` states, in `[products]`
────╯
```

A requirement can never apply when it cannot apply in any product that has it. [Conflicts](/verify/conflicts/#requirements-that-can-never-apply) explains that check.
