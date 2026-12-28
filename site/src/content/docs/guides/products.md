---
title: Products and features
description: Mark requirements with features and verify each product that ships.
---

Many systems ship in several versions: one with a display and one without, say. entail models them as products, each a set of features.

## Define features

Define each feature in an ontology file:

```entail
feature Display
```

## Mark requirements

A `where` condition makes a requirement apply only in products that have every feature it names:

```entail
requirement THERM-008 { where Display when ReadingArrives the Thermostat shall show Reading }
```

## List the products

List the products that ship in `entail.toml`, each with its features:

```toml
[products]
basic = []
with-display = ["Display"]
```

Every feature a product lists must be one the ontology defines. Without a `[products]` table, entail treats every feature as shipping together, in one product.

## Verify each product

`entail verify` checks each product on its own, with the requirements that apply to it. A conflict that only happens with a display shows up in `with-display` and not in `basic`. Each conflict and contradiction says which products it is in:

```text
Note 2: in products `basic`, `with-display`
```

The last lines sum up each product:

```text
product `basic`: no conflict, for runs of any length
product `with-display`: no conflict, for runs of any length
```

Without a `[products]` table, the one product has every feature. A finding then says `in every product`, or, when it needs a feature, ``only in a product with `Display` ``, and the summary reads:

```text
the product with every feature: no conflict, for runs of any length
```

## Requirements in no product

A requirement whose `where` features no listed product has is in no product, so nothing checks it. `entail verify` warns about it but does not fail:

```text
Warning: `THERM-008` is in no product
    ╭─[ specs/thermostat.spec.entail:39:5 ]
    │
 39 │ req THERM-008 { where Display when ReadingArrives the Thermostat shall show Reading }
    │     ────┬────
    │         ╰────── list a product with all of its `where` features in `[products]`
────╯
```

A requirement can never apply when it cannot apply in any product that has it. [Conflicts](/verify/conflicts/#requirements-that-can-never-apply) explains that check.
