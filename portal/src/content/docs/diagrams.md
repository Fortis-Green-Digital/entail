---
title: Diagrams
description: How entail diagram turns an ontology and requirements into D2 text, how --solve asks Z3 for each move with can_move, the D2 behaviour the code works around, how the playground draws them, and how to redraw the user docs' diagrams.
---

`entail diagram` writes D2 text and never renders it: `libs/diagram` builds the text from the same parsed definitions and formalized requirements that `entail verify` reads, the CLI writes the files, and the `d2` binary, or D2.js in the playground, turns them into pictures. So entail has no D2 dependency, and a diagram can only show what the verifier would read. The user docs' "Diagrams" page covers what each diagram means to an author; this page covers how they are made and what to keep when changing them.

## libs/diagram returns text

`libs/diagram` is a core crate like `libs/verify`: `no_std`, no I/O, checked by `cargo xtask arch`. It has three functions, each returning D2 text, and `project::diagrams`, which calls them for a whole project:

| Function | Reads | Draws |
| --- | --- | --- |
| `ontology(definitions, refinements)` | The parsed ontology | Each object as a class, each enum as a box of its values with refinements nested inside, each union as a hexagon, and an edge per component, list, typed group, and action argument |
| `states(groups, requirements)` | `groups()` and each requirement as `formalize` reads it | Per subject, a box per state group with an arrow from each value a triggered requirement's `while` allows to each value it sets, and the invariants as a note |
| `steps(groups, requirements, ask)` | The same, plus a closure | Per subject, only the moves `ask` says some step can make, labelled with the events that make them |

Because `states()` reads `Formal`s, it follows the verifier's rules without code of its own: values are already leaves, `shall not be X` means every other leaf, and an invariant has no trigger, so it never draws an arrow. Conditions about the response's own subject in the same group narrow where an arrow starts; every other condition, and every condition of a requirement whose response reaches other instances, becomes a bracketed guard.

`steps()` takes `ask(group, (from, to), event)` instead of a solver, so the crate needs no port and its tests can answer with a table. For each group it first asks `(v, v)` with no event, whether any state that meets the invariants holds `v`. It fades the values none does and draws no move to or from them, and fades the values Z3 cannot decide about but still asks their moves. Then it asks every ordered pair of the values it did not rule out, once per event that triggers a requirement and once with none. The label lists a requirement on a move when it has a trigger, sets the group, and `applies` in the step `ask` returned.

## can_move asks Z3 for one move

`can_move` in `libs/verify/src/moves.rs` is the query behind `ask`. It asserts, in one `Encoding` step: some present subject of the group holds `from` in the pre-state and `to` in the post-state (`Encoding::moves`); one value per group; the tree; the frame of every requirement; the named event and no other, or no event at all; and every requirement holding. A model comes back as `Move::Possible`, and only after `evaluate`, `moved`, and a check of the move and the event accept it; otherwise it is `Move::Mismatch`, which the CLI reports as a bug. The solver chooses both sides of the step, as `vacuity` does, because the question is whether the move can happen at all.

Its test compares it with a brute-force search over every step of `smt.rs`'s small universe, for a sample of pairs of requirements from the shared pool, three moves, and each event, and requires plenty of both answers. Like the rest of the encoding, it is tested against `evaluate`, never against another formula.

## A project's diagrams scope each product as verify does

`project::diagrams` in `libs/diagram/src/project.rs` takes a project's file texts and its listed products, as `project::verify` does, formalizes each requirement with `read`, and calls `ontology()` and `states()`. Given a solver, it loops over `products()` and builds each product with `scope`; both functions live in `libs/verify/src/project.rs` and `verify` calls them too, so a requirement is in a product's diagram exactly when `verify` checks it there. Each product lays out its own slots, and the subjects the product lacks are dropped: an object below a component it doesn't ship, or a kind it can hold no instance of. Product names in `entail.toml` may use only letters, digits, `-`, and `_`, so `<Subject>.<product>.steps.d2` is always one safe file name.

`apps/cli/src/diagram.rs` passes it the files the CLI loaded and writes what it returns; `apps/play` passes it the playground's project and returns the text as JSON. Its tests answer with stand-in solvers, and the CLI's and `apps/play`'s tests run the real z3.

## The playground renders with D2.js

The playground's Diagrams panel draws with `apps/play`'s `entail_diagram`: on the page's thread, for the ontology and states, which need no z3, after each clean check while the panel is open; and in the verify worker beside z3, with `solve`, when the reader presses Draw possible moves. D2.js, D2's WebAssembly build from the `@d2lang/d2` package, renders each to SVG in a worker of its own, with the options `render-diagrams.sh` passes to `d2`. It is about 4 MB compressed, so it loads only when the reader first opens the panel. `@d2lang/d2` 0.5.2 bundles D2 0.12.2, and its SVG is byte for byte what `d2` 0.12.2 writes, bar the final newline, so the playground and the docs draw alike; change its pin in `playground/package.json` together with the D2 the script pins.

## D2 behaviour the code works around

Rendering showed each of these, and each has a reason that is easy to undo by accident:

- **Every name is a quoted key.** `quote()` in `lib.rs` writes each name in double quotes, escaping `"`, `\`, and `$`, so a group named `label` or an action named `style()` stays a name and never becomes a D2 keyword or substitution.
- **Methods get an empty type.** D2's `class` shape prints `void` after a method with no type, so events and actions are written `"heat()": ""`.
- **Ownership edges go both ways.** D2 draws a source arrowhead only on a `<->` edge, so components and owning lists use `<->` to show the owner's diamond; other edges use `->`.
- **State diagrams run left to right.** Top to bottom, D2 lays the labels of a pair of opposite arrows over each other; `direction: right` stacks them apart.
- **One edge per pair of values.** D2 also overlaps the labels of parallel edges, so `states()` merges every requirement that draws the same arrow into one edge with a label for each, and `steps()` gives each event a line.
- **Invariants are a text note.** The key `"(invariants)"` cannot clash with a group, because no entail name has parentheses.

## Redrawing the user docs' diagrams

The user docs show committed SVGs, so the site builds without D2 or Z3. `site/scripts/render-diagrams.sh` rebuilds them: it builds `entail`, runs `entail diagram --solve` in each example, copies the files its list names into `site/src/assets/diagrams/<example>/`, and renders each with D2's light theme. It refuses any D2 but 0.12.2, which `.agents/setup` installs in orbs and SETUP.md installs on other machines, because another release lays diagrams out differently. It refuses any Z3 but 5.5.0 too, because another solver can find another step for a move and so list other requirements on its label, and it ignores `ENTAIL_Z3` and D2's `D2_` variables. It renders everything into a scratch folder and replaces the committed files only when every one succeeds. The output is the same on every run.

Run it after changing an example, `libs/diagram`, how `libs/verify` formalizes requirements or answers `can_move`, or how a product is scoped, and commit both the `.d2` and the `.svg` files; the `.d2` text makes a change reviewable in the diff. Nothing checks that the committed diagrams are current, so a stale one shows only as a picture that disagrees with its example. To show another diagram, add its file to the script's list and embed the SVG with a Markdown image link, as `site/src/content/docs/tools/diagrams.md` does.
