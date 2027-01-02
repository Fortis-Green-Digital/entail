# entail

entail specifies, validates, and records project specifications. Authors write
requirements in the entail DSL, which follows the EARS patterns (ubiquitous,
`when`, `while`, `if … then`, `where`). Every check runs on the DSL. Later
stages turn it into an RDF/OWL ontology, verify it with Z3, and generate types
for TypeScript, Rust, and Java.

## Layout

The tree is organised by product area, not by language.

```text
apps/cli/       `entail` binary: `entail check [files]`, printed with ariadne;
                reads `entail.toml`, finds files, loads imported modules;
                `entail verify` checks the whole project, then runs
                contradiction(), conflict() per event, and vacuity()
                in each product with entail-z3;
                `entail lsp` is a
                language server that publishes check's diagnostics
                and answers go-to-definition from check's links;
                `entail diagram` writes libs/diagram's D2 files, and
                with `--solve` asks can_move() of z3 for steps(), per
                product;
                verify runs `ENTAIL_Z3`, else the z3 a release puts in
                `libexec/entail/` beside `bin/`, else `z3` on `PATH`
libs/dsl/       logos lexer, chumsky parser, spanned AST, Diagnostic
libs/check/     check_project(): parse + checks across files, returning
                diagnostics and a link from each name to its definition;
                product_entries() and check_products() read and check
                `[products]` entries for the CLI and apps/web;
                the CLI calls it, and imports() to learn which modules
                to load
libs/verify/    formalize() a checked requirement into what it reads in
                one step, each value as its leaves from kinds();
                evaluate() it on a step, and moved() checks
                the frame rule; Encoding builds the same over one step
                and prints SMT-LIB; groups() lists each subject's
                exclusive state groups; contradiction() asks the Solver
                port whether some state meets every invariant;
                conflict() whether some such state leaves the system no
                answer to an event, and the smallest set of
                requirements to blame; vacuity() whether a requirement
                can apply beside the others in a product; can_move()
                whether some step that meets every requirement takes a
                group from one value to another; slots() lays
                out each kind's instance slots and where each may sit;
                project::verify() asks all of these for every product
                of a project and words the findings, for the CLI and
                apps/play
libs/diagram/   ontology() and states(): D2 text of the ontology and of
                each subject's state groups, with a transition for each
                value a formalized requirement moves a group from and to;
                steps(): the same with only the moves a solver allows;
                project::diagrams() draws every diagram of a project,
                each product scoped as verify scopes it, for the CLI
                and apps/play
apps/web/       `entail check` as a WebAssembly cdylib for the site's
                online editor: a project in as JSON through exported
                buffers, each file's diagnostics and links out, with
                UTF-16 offsets; no wasm-bindgen, and no `unsafe` but
                `#[unsafe(no_mangle)]` on the exports
apps/play/      `entail verify` and `entail diagram` as a WebAssembly
                cdylib for the playground: a project in as JSON,
                findings and product summaries, or each diagram's D2
                text, out; it imports one function, `solve`, that
                blocks while the page's z3 answers, and its only
                `unsafe` is the exports' `#[unsafe(no_mangle)]` and that
                `unsafe extern` block; its tests define `solve` natively
                and run the real z3
adapters/settings/
                parse(): an `entail.toml` read from its text, with toml's
                errors and the `[project]` and `[products]` checks in
                authors' words; check_products() and listed() for the
                CLI, apps/web, and apps/play; an adapter only because the
                toml crate needs std, so it reads no files, and the CLI
                checks on disk the folders `[paths]` lists
adapters/z3/    Z3, the Solver that runs `z3 -in` and reads its first line,
                with z3's cap on quantifier rounds lifted;
                its tests run the real z3 and stand-in scripts in fixtures/
xtask/          `cargo xtask`: the mutation ratchet, its guard, the architecture
                check, and coverage
fuzz/           `check_file` fuzz target: properties of check_source on one
                file, a counting allocator, committed seeds, a dictionary
examples/       example projects, each with entail.toml, ontology/, specs/:
                thermostat/ shows singletons and an optional component;
                drive/ shows folders and files that nest, through lists;
                lifts/ shows an action that takes a car, and the
                requirement that sending a car triggers;
                access/ shows a door's reference lists of users
editors/entail/ a TextMate grammar for syntax highlighting, packaged as a
                VS Code extension that JetBrains IDEs load as a TextMate
                bundle; keep its keywords in step with the lexer. The
                extension also starts `entail lsp`; lsp4ij/ is the
                template that JetBrains IDEs' LSP4IJ plugin imports
site/           the product site and user documentation: Astro with
                Starlight, one Markdown or MDX page per file in
                src/content/docs/; it colours `entail` code blocks with
                editors/entail's grammar; copy diagnostics into it from
                real runs. It covers using entail only. Its /editor/
                page checks the examples in the browser with apps/web,
                which its npm scripts build with cargo first; its
                diagrams are SVGs that scripts/render-diagrams.sh
                draws with d2 0.12.2, which `.agents/setup` installs
portal/         the developer portal, built like site/: how entail is
                built and how to change it (architecture, internals,
                checks, the sites). A page about crates, tests, or how a
                check works inside goes here, not in site/
playground/     the playground at play.entail.fgdlabs.com, plain Astro:
                checks the examples as you type with apps/web and
                verifies on request with apps/play and z3-solver's
                WebAssembly z3, in workers; draws apps/play's diagrams
                with D2.js (`@d2lang/d2`), whose bundled D2 must match
                the d2 render-diagrams.sh pins; it must be
                cross-origin isolated, so it is a site of its own, and
                its npm scripts build both crates with cargo first
release/        `release.sh` builds the release archives on Linux with
                cargo-zigbuild, each with z3 5.5.0, and with `--publish`
                uploads them to GitHub; `install.sh` installs one on
                macOS or Linux; nothing in Cargo or the hook runs them
```

Planned packages: `libs/ears` (EARS printer, then a prose EARS importer into
the DSL), `libs/ontology` (AST → RDF/OWL), `libs/codegen` (type emitters
that return text; the CLI writes the files). `.agents/setup` installs z3
5.5.0 into `~/.local/bin`, pinned by sha256, and `adapters/z3`'s tests
need it on `PATH` to run it and kill their mutants. It takes the binary from the
release's PyPI wheel, because Z3's own Linux build needs glibc 2.43.
`apps/cli`'s and `apps/play`'s tests need it on `PATH` too.

## Decisions

- **Rust** for the core. TypeScript only for a web UI, if one is needed.
- **Hexagonal layers, by directory.** `libs/` is the core: the domain and
  its ports, as traits. Core crates are `#![no_std]` with
  `#![forbid(unsafe_code)]`, so they cannot touch files, the network,
  processes, the environment, threads, or the clock; they take data and
  return data. `adapters/` implement ports with I/O and depend only on core
  crates. `apps/` wire adapters to the core and may depend on both. `fuzz/`,
  exactly that directory, holds the fuzz targets: test code, not product.
  It may depend only on core crates and on its own allowlist in
  `xtask/src/arch.rs` (arbitrary, libfuzzer-sys), counting dev-dependencies,
  and must build only with crates.io packages, like a core crate. No
  package, xtask included, may depend on it by any kind of dependency. The
  short allowlist matters because resolver 3 unifies features, so a feature
  the fuzz crate turned on in chumsky or serde would change the CLI. Add a
  port only when a core crate needs a result from outside, like a solver
  verdict. `cargo xtask arch` checks this. Rule 1 reads the resolved crate
  graph: core crates may depend directly only on core crates and on the
  allowlist in `xtask/src/arch.rs` (chumsky, logos, serde); every package
  they build with, however indirectly, must come from crates.io and be
  unpacked in cargo's registry, so a `[patch]`, a git or path source, or a
  `[source]` replacement such as `cargo vendor` fails; and they may have
  only a library target, since a build script or proc macro can emit code
  that uses `std`. "Unpacked in cargo's registry" means the crates.io
  directory, `index.crates.io-<hash>`, so a mirror registry fails too. Allowing a crate accepts its whole crates.io dependency
  tree. Rule 2 runs `cargo check` on the core libraries and reads every
  file rustc's dep-info lists, so `include!`, `#[path]`, and `[lib] path`
  cannot hide a file, and a dep-info line it cannot read fails. Every file
  must really be inside the package, after symlinks, so a core crate cannot
  read `/etc/hostname` or another package's source at build time. The
  crate root keeps `#![no_std]` and a `forbid` that lists `unsafe_code`.
  Outside `#[cfg(test)]` items, no token is `std`, not even in a macro or as
  a field name. Strings inside attributes other than `doc` are read as
  code too, because derives such as serde's parse some back into code, so
  `#[must_use = "..."]` text may not say `std` either. serde keys whose
  value serde compiles as code (`bound`, `with`, `serialize_with`,
  `deserialize_with`, `skip_serializing_if`, `default = ...`, `from`,
  `into`, `try_from`, `getter`, `remote`, `crate`) are banned; name keys
  such as `rename` are fine, and other shaping belongs in an app or
  adapter. No token is `cfg`, `cfg_attr`, or `cfg_select` except in the
  attribute `#[cfg(test)]` written out in full, which also rules out
  `cfg!`, so every build compiles, and the check reads, the same code. Core
  crates define no `macro_rules!`, because a macro can assemble any banned
  token or attribute from pieces the check sees apart, and read no
  `env!` or `option_env!`. Files a core crate includes, even with
  `include_str!`, are read the same way, so they must be Rust tokens that
  never say `std`; pass other data in from an app or adapter. Changing the
  allowlist or rules changes `xtask/`, so it needs a `Ratchet-Exemption:`
  trailer. The check cannot tell whether an app holds domain logic; that is
  review.
- **Cargo builds everything.** For a Rust-only workspace it covers building,
  testing, linting, mutation testing, and coverage, so there is no second
  build system. Declare dependency versions once in the root
  `[workspace.dependencies]`; crates use `.workspace = true`. The four
  folders that are not Rust, `editors/entail/`, `site/`, `portal/`, and
  `playground/`, build with npm on their own; nothing in Cargo or the
  pre-push hook builds them.
- **Rust 1.99.1**, pinned in `rust-toolchain.toml` only.
- **MIT, without outside contributions.** entail is open source under the
  MIT licence in `LICENSE` (copied into `editors/entail/` for the
  extension), and CONTRIBUTING.md says pull requests are not accepted.
- **Releases ship z3 with entail.** `entail verify` needs exactly z3
  5.5.0, which package managers rarely have, so each release archive
  holds it in `libexec/entail/`, and the CLI runs that before any z3 on
  `PATH`. Releases live on GitHub, built from a tag by
  `release/release.sh`; the z3 downloads it pins match `SETUP.md` and
  `.agents/setup`, and the playground's `z3-solver` in
  `playground/package.json` is the same version, so change the four
  together. Other projects pin a
  release in their setup script, as `site/`'s Other projects page shows.
- **The DSL is the only format logic runs on.** Prose EARS comes in through
  an importer and goes out through a printer. **Requirements are strict:**
  every clause names formal terms (subject, action, value, states, events,
  optional components), and free text lives only in attributes such as `#[note =
  "…"]` above an item, so `shall "log every reading"` is an error that
  asks for an action, and a quoted note after the response is an error
  that offers the attribute. The
  importer never guesses meaning: it emits prose, and the checker tells the
  author which terms to formalise. Conditions go in the order `where`,
  `while`, then one `when` or `if … then`, before `the S shall not?
  (action Object? | be State)`; the parser accepts any
  order and reports what is wrong afterwards, so authors get a targeted
  message instead of a token list.
- **Some words only aid reading.** `the` before any object or kind
  (the response's subject needs `the`, `a`, or a quantifier, so it
  does not read as the trigger's argument), a comma after any
  condition or before `then`, and `its` before the list `add` and
  `remove` change mean nothing. `and Value` after a state, or
  `and not in list of Owner`, repeats its subject, copied with its span so
  the check resolves it once, and is refused after a quantifier or scope,
  where English reads one instance and entail would check another. `the`
  before a value is flagged, because it marks a thing: the parser flags it
  where only a value stands (`is`, `and Value`, `shall be`), and keeps its
  span as an `Article` before an action's argument, where only the
  ontology tells a value from an instance, for the check to flag. `a` and
  `an` read as English does: `some` in a `while` state and a `shall be`
  value, `one` before an action's argument or an `add` or `remove` member,
  and `one` before a response's subject, which a state or membership
  response refuses as it refuses `one`, with the quantifier at the span of
  `a`, and every message quotes the word written (`quantifier_word`).
  Before a trigger's argument `a` and every quantifier cannot say which,
  so the check refuses them with a label offering `the X`, or removing `a`
  before a value.
- **Requirements read one step, with Event-B's frame rule.** A step is a
  pre-state, exactly one event, the system's actions, and a post-state,
  like one request to a web app; `libs/verify` holds it as a `Trace` of
  two ticks, `PRE` (0) and `POST` (1, which also holds the event and the
  actions). A triggered requirement reads its `while` states in the
  pre-state and its response in the post-state, so `while S is X when E
  the S shall be Y` is a state change. An `invariant` has no trigger and
  a state response, and both ticks must meet it; a `requirement` needs a
  trigger unless it is a `shall not` action, which reads its `while`
  states in the pre-state. `entail check` reports an item whose keyword
  does not fit its shape, and `formalize` skips it. A state keeps
  its value through a step unless a triggered requirement that applies
  in the step names its group, `shall not be` included, which leaves the
  system the group's other values (`moved`, `Encoding::frame`).
  Invariants never set a state; they only constrain it. A kind, an
  object an owning list holds, has instances in numbered slots,
  `"Folder 1"` up (`instance`), fixed for the step: `Trace.slots` gives
  each slot as absent or as its parent and list. A present slot's parent
  is present, an event of a kind has exactly one present receiver of it
  (`Fact::Receives`), and every quantifier, scope, one-value check, and
  frame covers present slots only, so an absent slot's facts are never
  read. A trigger is an event (`Trigger::Event`) or an action the
  system does in the same step, as in `when Dispatcher.send Car`
  (`Trigger::Action`), whose argument is written bare. A requirement
  binds its trigger's receiver when that is a kind's event; an action
  trigger's argument when that is a kind, or else its actor when that
  is one, each present instance in turn, applying to those the action
  is done with or by; and otherwise each present instance of the first
  kind a bare name or a scope's `of` gives, a union narrowed to an
  object of it that a later one names, the response's bare argument
  last, as `entail check` reads it (`Formal.reach.bound`). A trigger
  whose actor and argument are both kinds is flagged. A short trigger
  names an event or action of the file's subject, so `formalize` takes
  it. An action's argument may be a kind's instance: bare, the bound
  one; or with `some`, `each`, or `one` (`Formal.reach.argument`), any
  present instance, which the quantifier counts as it counts a value's
  leaves; `shall not` takes no quantifier, and a single object none. `child`, `descendant`, `parent`, and
  `ancestor` reach from the bound instance or a single object. The frame
  holds per instance. `evaluate` reports a step with two events
  (`TwoEvents`), a group without exactly one value at a tick
  (`NotOneValue`), a present instance under an absent one or itself
  (`NotATree`), or an event without its one receiver (`NoReceiver`)
  instead of judging it. The model is
  Event-B's, with three differences: a `while` that fails makes a
  requirement not apply rather than disabling the event; a step needs
  only some post-state and actions that meet every requirement, not every
  one the requirements allow; and actions such as `shall log Reading`
  have no Event-B counterpart. **entail does not check timings.** The
  parser reports a timing before or among the conditions, after a
  response, or `for d` after a `while` state, with its span and a label
  that suggests a note, as in `#[note = "within 1 s"]`, or adding to the
  note the requirement has. A timing
  alone does not drop the requirement, so the checks after parsing still
  report its other problems in the same run. It reports an `input` state group the
  same way and suggests an event. Under the frame rule the environment
  could flip an input in any step, so every invariant that read one would
  conflict. The tag `timing-verification` marks the last commit with
  FRET's timings, the tick, and realizability with Kind 2.
  `entail verify` asks three questions per product. `contradiction` asks
  whether some state meets every invariant, with a step that no event
  starts; with none, it drops each requirement in turn to find a smallest
  set. With kinds it asks twice: over every tree, then with an instance
  of each kind the product can hold, because no instances meet every
  invariant about them; a set only an empty tree meets is a
  contradiction (`Contradiction::Found.populated`). `conflict`, once per event that triggers a requirement, asks
  whether some pre-state that meets the invariants leaves every behaviour
  of the system breaking a requirement. The pre-state and the event are
  the environment's, and the post-state and actions the system's:
  `Encoding::bind` binds the system's facts by `forall`, and such a
  script runs z3's `qe-light` before `smt`. Together the two prove a
  product for runs of any length, by induction: any state that meets the
  invariants can start a run, and every step from one leads to another.
  So every state that meets the invariants counts as reachable, which
  makes every conflict real; an author fixes one by changing a
  requirement or adding an invariant that rules its state out.
  `initially` is reserved for start states, which would make some
  conflicts unreachable. A witness is checked with `evaluate` to keep one
  value per group, meet the invariants, and hold only its event, and a
  query pinned to its pre-state and event must find no behaviour.
  Shrinking pins the same step and drops each requirement in turn,
  keeping it if the rest can be answered, or reporting it as undecided
  if that check cannot decide; then each group is freed in turn, and the
  finding names those whose frame blocks the step. `vacuity` asks
  whether a requirement can apply in a step from a state that meets the
  invariants, where every requirement holds; if not, it holds only
  vacuously, or the product lacks its components. The CLI asks it in every
  product, except for requirements in a conflict and in a product whose
  invariants no state meets; a requirement whose own event conflicts in
  a product, or whose triggering action a requirement in a conflict
  there names, and that the solver finds can never apply there, is
  reported as not checked, because the conflict may be why. An action
  trigger is the system's choice, made with its post-state, so it gets
  no `conflict` query, `events` leaves it out, and the query never
  asserts it false as a rival event. When the
  solver cannot decide, no conflict was found but none was proven, which
  is a warning. The SMT encoding (`Encoding`) is tested against
  `evaluate`, never ported from another formula: its tests enumerate
  every step over two groups, two events, an action, and a component, and
  compare each requirement of a pool, and `conflict`'s tests compare it
  with a brute-force search over the same steps. Smaller universes add
  values with kinds, trees of two folder slots, and a bank of two car
  slots with `send(Car)`, `refuse()`, and an event of each, for action
  triggers and quantified arguments. Equal nodes are built
  once, `and`, `or`, and `not` fold constants as they are built, and
  `smt_lib` prints only what the assertions reach, so a query that pins
  one side of a step keeps only the formula over the other side. Every
  constant is still declared, because the Solver port's values come back
  in `constants()` order.
- **Parser:** logos lexes, chumsky parses, ariadne renders. Every
  requirement and name carries a span: byte offsets into the UTF-8 source.
  A file is a flat list of items (`import`, `requirement`, `invariant`,
  the ontology definitions `object Name { … }`, `enum Name = A | B`, and
  `enum Name.A = C | D`, `union Name = A | B`, and a spec's `subject Name` and `object Name`
  lines), each starting
  with its own keyword, and attributes (`#[key = "text", …]`), which the
  pass after parsing in `parse` attaches to the item after them; it reports one before
  anything else, an unknown key, and a key set twice. A malformed item
  yields a diagnostic and parsing continues with the next one. Recovery
  skips flat to the next `}`, item keyword, or `#`, and a broken
  attribute also stops at its `]`, never by balancing braces, so a broken
  block cannot swallow later ones. An object's block is one item, and its
  properties sit one level down and never open a block of their own: a
  broken property skips to the next property start (`#`, `on`, `has`,
  `input`, `const`, or a name followed by `:`, `?`, `(`, or `=`), the
  block's `}`, or an item keyword. Keep items flat and recovery iterative;
  recursive recovery made memory grow with each `{`. No lossless tree
  (rowan) until an LSP or formatter is a goal.
- **The ontology is objects, enums, and components.** An object lists
  its properties in one block: `mode = Idle | Heating` and `health:
  Health` are state groups, `heat()`, `log(Message)`, and `send(Car)`
  are actions, which take at most one argument, a value of an enum or
  an instance of an object or a union, `on reading()` is an event
  the object receives, and `has display?: Display` is a component, which
  `?` makes optional. Objects, enums, and unions share one namespace
  across the project; property names are scoped by their object and values by
  their enum or group, matching the `Owner.group` IRIs. A value is
  unique among one object's state groups, so `while Thermostat is
  Heating` finds its group. An object is a component of at most one
  owner and never of itself, so components form a forest, and an object
  is optional when it, or an owner above it, is an optional component.
  **Lists make kinds.** `has items: Item[]` owns any number of unnamed
  instances of an object, or of a `union Item = Folder | File`'s
  objects, which makes them kinds; a kind may hold itself through a
  list, has no components and no `const` group, and is never also a
  component. A union lists objects only, all kinds or none, and an
  object may sit in several unions. A kind is optional with the lowest
  optional component that every list holding it sits below.
  **A reference list is state.** An unmarked `allowed: User[]` owns
  nothing: it picks from instances an owning list holds, so one user can
  be in `allowed` and `denied` at once, the state an access policy must
  rule out. Its element must be a kind, and its owner a single object
  (a kind's reference list is reported as not checked yet). `while the
  User is in allowed of the Door`, or `is not in`, reads it, and the
  owner, as the file's subject, sets it with `the Door shall add the User
  to allowed` or `remove … from`, which mean the state after the step,
  take the bound instance or `each`, and never `shall not`. `formalize`
  reads each membership as a state of the member, `in allowed of Door`
  or `not in allowed of Door` (`membership`), and `groups` gives each
  member one group per reference list, so the frame rule, one value per
  tick, binding, and quantifiers treat it as any state. A scope over a
  reference list, `each allowed User of the Door`, is
  `Relation::Member`: it reads membership in the pre-state, or at each
  tick in an invariant (`Formal::listed_at`). A bare kind in a requirement is the instance it binds: its
  trigger's receiver, or else the first bare kind named, and a second is
  flagged. `each`, `some`, and `one` reach other instances, and a scope
  reaches them from the bound instance or an object: `child`,
  `descendant`, `the parent`, `ancestor`, or a list's name, as in `each
  archived File of the Drive`, which `child` needs when two owning lists
  hold the kind; `parent` takes no quantifier, and each scope must
  follow lists that connect its kinds. A state response over instances takes `each` or the
  bound instance only. `entail verify` gives each kind `--slots` slots,
  3 by default, so a proof covers every tree up to that many instances
  of each kind, and the summary says so. Slots are atoms that the
  environment fixes with the pre-state (`Atom::Slot`, `Slots`): a kind
  that holds itself numbers them parents first, so `Folder 2` may sit in
  `Folder 1` and not the other way round, which rules out cycles; a kind
  held by another kind may sit in any slot of it; and kinds that hold
  each other through a cycle of lists are refused until they share one
  numbering. The layout is each product's: a list of an optional
  component the product lacks holds nothing, a kind with no slot that
  can sit anywhere has no instances there (`Slots::holdable`), and
  products share a check only when their layouts match too.
  `Encoding::tree` asserts one place per present slot, present parents,
  and one present receiver for a kind's event, and `conflict` lets the
  environment choose that receiver in one query per `Owner.name`.
  Ancestry is built once per owner, one link deeper per round, as many
  rounds as there are slots.
  A spec file names one `subject`, an object or a union, the only one its requirements make
  do or be something, and `object` lines for the others they read;
  naming an object brings its values, so values need no import. A short
  trigger, `when reading`, is the subject's own event, and another
  object's is written `when Thermostat.reading`; the verifier keys each
  event as `Owner.name`. **Is-a means "is one of".** `enum Health.Faulted
  = SensorFailed | PowerLost` refines a value into kinds, which are values
  of the enum too; it adds no name, and sits in the enum's own file, as
  an object's properties sit in its one block, so a run over a few files
  reads every value as the whole project does. The checker walks each
  enum's tree once from its own
  values, so a refinement of a value the enum lacks, one in a cycle
  included, is flagged, as are a value refined twice and a kind the enum
  already has. Only leaves happen: a group holds one leaf at each tick,
  and an action is done with a leaf, so `formalize` reads every value as
  its leaves (`Kinds`), and the rest of the verifier sees leaves alone.
  `while T is Faulted` holds in any kind, and `shall not show Error` and
  `shall not be Faulted` forbid every kind, so `shall not` takes no
  quantifier. A positive response to a value with kinds must say how
  many: `some` (at least one, the system's choice), `each`, or `one`
  (exactly one); `shall be` takes only `some`, since a state holds one
  value. A requirement that names any value of a group sets the group,
  so the frame rule frees it. A requirement applies only in products with
  every optional object it names, and pins that can meet its `where`
  states, and must say `where` for each optional object,
  except the file's subject, which counts as one. The system sets every
  state group but a `const` one, such as `const market = EU | US`, which
  is product configuration: no requirement sets it, so the frame rule
  keeps it through every step, `where Thermostat is EU` reads it in the
  pre-state, as `formalize` reads a `while` state, and `while` may not.
  A product may pin it; one that leaves it open is checked for every
  value, one per run, so the CLI also asks `contradiction` once per leaf
  of each open `const` group, and a conflict note names a `const` value
  only when every product it is in starts there. The CLI applies a
  product's pins with `ruled_out`, `restrict`, and `restrict_groups`:
  each pinned group keeps only the leaves its value covers, each
  requirement's states keep only those, and a requirement whose `where`
  keeps none is not in the product, so the encoding needs no pins. Products with the same
  requirements share one check only when they rule out the same facts.
  In the verifier each group holds exactly one value at
  both ticks of a step: `groups` collects a subject's groups,
  `Encoding::exclusive` asserts it, and `evaluate` reports a step that
  breaks it as `NotOneValue` instead of judging it, as it does for two
  events. `libs/check/src/ontology.rs` finds cycles of components by
  walking up with one path and a visit mark per object, then walks down
  once from each object nothing has, numbering objects as it enters and
  leaves them, so "sits below" is two comparisons. An object in or below
  a cycle is never entered and counts as not optional, because the
  cycle is flagged. Every table stays linear, because deep chains are
  the fuzzer's easiest way past the 1024 bytes per input byte bound, and
  a diagnostic that can repeat per reference names only text at that
  reference, never an object or group named elsewhere. Later walks must
  keep to the same rules.
- **Keywords are reserved before they are used.** `libs/dsl/src/lexer.rs`
  lexes every keyword the planned grammar needs, including `initially`,
  `be`, and `not` and `or`, and the object model's words (`object`,
  `subject`, `enum`, `union`, `has`, `on`, `const`, `each`, `some`, `one`,
  `child`, `descendant`, `parent`, `ancestor`, `in`, `add`, `remove`,
  `to`, `from`), the reading words `a`, `an`, and `its`, and its `?` token, so a later feature never turns a name some spec already
  uses into a keyword. It keeps the time words (`within`,
  `every`, `after`, `between`, `before`, `for`, `until`, `immediately`,
  `eventually`, `always`) and `input`, so the parser can point at a
  timing or an input group exactly, and no spec can use them as names.
  Reserve a new keyword as early as you know you need it.
- **A project is `entail.toml` plus files whose extension gives their
  role.** `.onto.entail` files hold definitions and are modules named by
  their path under an ontology root (`ontology/hvac/sensors.onto.entail` is
  `hvac.sensors`); `.spec.entail` files hold requirements and are never
  imported. Any other name is an error asking for one of the two, as is a
  requirement, invariant, `subject` line, or block-less `object` line in
  an ontology file, a definition in a spec file, or an ontology
  file no import could name (outside the ontology roots, or with a `.` in a
  folder or file name). `entail.toml` has `[project] base_iri` (absolute,
  ending in `#` or `/`, only IRI characters), `[paths] specs` and
  `ontology`, defaulting to `["specs"]` and `["ontology"]`, and an optional
  `[products]` table naming each product that ships with its optional
  components and pins, such as `with-display = ["Display"]` and `eu =
  ["Thermostat.market = EU"]`, an entry with `=` being a pin; a product
  sets each group once; ontology roots may not
  overlap, so each file has one module name. Every name a product lists
  must be an optional component the ontology defines, whatever the
  imports, and a product that lists one below another optional component
  must list that one too, and every pin must give a `const` group one of
  its values or a kind below one. Only a run over the
  whole project checks that, since named files load only what they import,
  and the run then reports `entail.toml` as a file of its own. With no files, `entail
  check` finds `entail.toml` in the current directory or a parent and checks
  every `.entail` file under the roots, sorted, without following symlinks
  below a root; a project with no files is an error. With files, each
  belongs to the project whose `entail.toml` is nearest above it, or, in no
  project, to its own folder, which is then the ontology root for it and
  everything it imports; it reports only on those files, after loading what
  they import. The CLI does the I/O: it asks the core what a file imports,
  reads those modules, and repeats, then passes every file to the core
  sorted by real path, so which of two clashing items is flagged never
  depends on which files were named. The core resolves names among the
  sources it is given, flags missing modules at the `import`, flags each
  import cycle once at its first file's `import` with labels leading back, and
  checks requirement IDs and the ontology across all of them, so a name is
  defined once per project and a component may come from another module.
  **Imports are not transitive for names:** a file, spec or ontology, may
  name only terms defined in it or in a module it imports directly. A term
  from elsewhere is flagged with the module that defines it ("`Device` is
  defined in `devices`; add `import devices`"), once per file and module,
  at the first reference written, and still resolves, so the checks after it run. Each term must be the
  kind its place needs. A name defined nowhere is not flagged in a file
  with an import no source answers, or with definitions its role forbids,
  because those may be where it was meant to be.
  `check_source` checks one file alone with no role rules; the fuzz target
  uses it. Graph walks in the core are iterative with memory linear in the
  graph, and written so that no mutant can loop while allocating, because
  one that does takes the orb down with the mutation run.
- **Diagnostics are the product.** `message` says what is wrong and `label`
  says what was expected at the span. Write them for spec authors, not for
  parser developers.
- **CLI help text comes from doc comments.** clap's derive turns `///` on
  commands and arguments into `--help` output, so write help there, not in
  `about = "..."` or `help = "..."` attributes. `apps/cli` enables
  `clippy::missing_docs_in_private_items`, so clippy fails when any item in
  that crate, including every command and argument, has no doc comment. The
  lint cannot reject an `about` or `help` attribute; that part is review.
- **Tests** are inline `#[cfg(test)]` modules. Each mutant is tested only
  against its own package's tests, so a library's tests must catch its
  mutants; tests in the CLI that call it do not count.
- **Mutation testing is the ratchet; coverage only reports.** cargo-mutants
  runs on every push. `mutants-baseline.txt` lists the mutants
  no test catches yet, as `<file>: <description>` without line and column,
  and may only shrink. `cargo xtask mutants` fails on a survivor that is not
  listed and on a listed line that no longer survives, so delete the line
  when your test kills it. It also fails unless cargo-mutants is exactly the
  pinned version and every tracked package is a workspace member, because
  either change alters which mutants exist. The full run, about 1,660
  mutants, takes about 2¼ hours on a 4-CPU orb, so the pre-push hook runs `cargo xtask mutants --in-diff
  origin/main`: only mutants in code changed since the merge base, which
  still fails on a new survivor but cannot see a stale baseline line or an
  untouched mutant that a removed test lets survive. The weekly check runs
  the full set and catches those. Agents test only the diff and never
  start a full run unless someone asks for one. A change that deletes or
  weakens a test, or leaves other code with no effect, can let a mutant in
  code it did not touch survive, so after one, also run that package's
  whole set with `cargo mutants -p <crate>`. cargo-mutants builds with the `mutants`
  profile in the root `Cargo.toml`, which builds `entail-verify` at
  opt-level 1, because each of its mutants reruns that crate's
  brute-force encoding tests. It runs each mutant's tests with
  cargo-nextest, pinned in `.agents/setup`, which stops at the first
  failing test; on a sample of verify and check mutants that took 27% less
  time than `cargo test`. nextest runs no doctests, so tests belong in
  `#[cfg(test)]` modules, never in doc comments.
- **Wait for a long run inside the turn.** An orb pauses soon after its
  thread goes idle, and a running service does not keep it awake, so a
  full mutation run, or anything else that takes longer than a few
  minutes, only makes progress while an agent's turn is open. Start it as
  an orb service so it survives a CLI restart, and end the service's
  command with `; exec sleep infinity`, because a service whose command
  exits is started again, and the rerun overwrites `mutants.out` and the
  log. Then keep the turn open
  and wait on it with a blocking shell loop and `shell_command_status`
  until it ends. Do not end the turn and schedule checks: each check
  wakes a paused orb, finds the run barely moved, and lets it pause
  again. Measure a run by the time cargo-mutants prints, never by the
  wall clock across a pause.
- **Each commit that loosens the gate says why.** `cargo xtask guard` compares
  every commit since the merge base on `origin/main` with its parent. A commit
  loosens the gate when `mutants-baseline.txt` gains a line, when it adds an
  exemption, or when it changes anything under `xtask/`, `.githooks/`, or
  `.cargo/`, which decide how mutants run. Such a commit needs its own
  `Ratchet-Exemption: <reason>` trailer; a trailer on another commit in the
  push does not count. Gate files are compared by blob, and may not be
  symlinks.
- **An exemption is any code cargo-mutants will not mutate.** In 27.1.0 that
  is code marked `mutants::skip` (also inside `cfg_attr`, with or without a
  leading `::`), functions with an attribute whose last path segment is
  `test`, `unsafe` functions, methods named `new`, whole `impl Default`
  blocks, `macro_rules!` bodies, and `include!`. `#[path]` on a module also
  counts, because it can load a file the guard does not read.
  `mutants::exclude_re` attributes count too; cargo-mutants honours them from
  the release after 27.1.0. None of these count inside `#[cfg(test)]` code or
  a package's own `tests/`, `benches/`, or `examples/`, which are never
  mutated. Each exemption is keyed by its package and the item it marks, so
  moving code within a package is free but swapping which function is
  skipped, or moving it to another package, is not. Every exemption needs a
  `// mutants: <reason>` comment on its line or the line above. Upgrade
  cargo-mutants (pinned in `.agents/setup` and `xtask/src/main.rs`) in its
  own commit with the trailer, because new versions add mutants.
- **Code inside macro calls is not mutated, and nothing flags it.** The
  arguments to `println!`, `vec!`, `assert!`, and every other macro call are
  invisible to cargo-mutants. Keep logic out of macro arguments: compute the
  value in a `let` first.
- **No CI yet.** `.githooks/pre-push` runs fmt, clippy, tests, the guard, and
  the mutation run. It refuses to run with uncommitted changes or untracked
  files, and refuses a push of any commit other than HEAD, because HEAD is
  what it tests. `.agents/setup` sets `core.hooksPath` in orbs; in any other
  clone, run `git config core.hooksPath .githooks` once. `--no-verify` skips
  the hook, Amp-hosted repositories have no server-side hooks, and the guard
  is built from the code it checks, so a commit can switch it off. An Amp
  schedule therefore checks `origin/main` every Sunday at 02:00 London time:
  it runs `cargo xtask guard --all`, `cargo xtask arch`, and the full
  mutation run, and separately
  checks with plain git, not the repository's code, that every commit
  changing `xtask/`, `.githooks/`, or `.cargo/` has a trailer. It notifies
  the owner of any failure or new exemption. Approval of a trailer's reason
  is left to review once the project has a second contributor.
- **Estimate in agent time.** Give estimates as the agent's working time, kept
  apart from review and waiting on people, as a range with what drives its
  upper end. Base them on how long similar work in this repository took, from
  commit times and tool run lengths, not on how long a person would need.
  Record the actual time beside the estimate when the work lands.

## Commands

```sh
cargo build --workspace
cargo test --workspace
cargo fmt --check                       # cargo fmt to fix
cargo clippy --all-targets -- -Dwarnings
cargo xtask mutants                     # full mutation run + baseline check (~2¼ h)
cargo xtask mutants --in-diff origin/main  # only changed code; what pre-push runs
cargo xtask guard                       # commits since origin/main; --all for all history
cargo xtask arch                        # hexagonal layers: crate graph + compiled core source
cargo xtask coverage                    # per-file table, lcov + HTML in target/llvm-cov/
(cd examples/thermostat && cargo run -p entail -- check)   # the whole example project
(cd examples/thermostat && cargo run -p entail -- check --format json specs/thermostat.spec.entail)
(cd examples/thermostat && cargo run --release -p entail -- verify)  # needs z3 on PATH
(cd examples/thermostat && cargo run --release -p entail -- verify --format json --timeout 30)
(cd examples/drive && cargo run --release -p entail -- verify --slots 2)  # every tree up to 2 of each
(cd examples/lifts && cargo run --release -p entail -- verify)  # who sends which car
(cd examples/access && cargo run --release -p entail -- verify)  # who the door allows
release/release.sh                      # release archives into target/dist/; --publish uploads them
(cd site && npm ci && npm run build)    # the user docs and online editor, into site/dist/; needs cargo; npm run dev to preview
(cd portal && npm ci && npm run build)  # the developer portal, into portal/dist/
(cd playground && npm ci && npm run build)  # the playground, into playground/dist/; needs cargo
site/scripts/render-diagrams.sh         # redraw the docs' committed diagram SVGs; needs d2 0.12.2 and z3
# Fuzz one spec file for 60 s. The corpus goes to a scratch directory and the
# seeds are read-only, so the tree stays clean. cargo-fuzz's release is built
# for musl, so --target picks the gnu toolchain the orb has.
cargo fuzz run -s none --target x86_64-unknown-linux-gnu check_file \
  /tmp/entail-fuzz fuzz/seeds/check_file -- \
  -dict=fuzz/check_file.dict -timeout=10 -rss_limit_mb=256 -max_total_time=60
```

A fuzz finding lands in `fuzz/artifacts/check_file/`. Minimise it with
`cargo fuzz tmin -s none --target x86_64-unknown-linux-gnu check_file <file>`,
fix the bug in the crate that owns it with a regression test there, because
each package's own tests must kill its mutants, and copy the minimised input
into `fuzz/seeds/check_file/`, which `cargo test` replays.

`--format json` prints one JSON document on stdout, `{"files": [...]}`, with
each reported file's `path` and its `diagnostics` or a read `error`, sorted
by path. Each diagnostic has its byte `span` plus `line`, `column`,
`end_line`, and `end_column`, counted from 1, with columns in characters and
only `\n` ending a line. `end_column` is just past the span's last character.
Each also has `related`, always present and often empty: places in any file
that explain it, each with its own `path`, `label`, `span`, and the same line
and column fields. When an `entail.toml` has a problem, it is the entry for every file
in its project.

`entail verify --format json` prints `{"slots", "products", "files"}`:
`slots` maps each kind to the most instances each check covers, and each
product's `name` (null for the one with every optional component),
sorted `components`, `pins` from `Owner.group` to value,
`conflict` (`"none"`, `"found"`, `"unknown"` when none was found but
none proven, or `"empty"` when it has no requirement to check), and
each file with findings as `{"path",
"findings"}`, sorted by path. A finding is a diagnostic as above plus
`severity` (`"error"` or `"warning"`) and `notes`, such as the value of
each `const` group a conflict starts from, the state a
conflict starts from, where each instance sits and which one receives
the event, and each state that keeps its value because no requirement
that applies in the step sets it, per instance. A conflict's message names its event, as in "`A` and
`B` conflict on `E`"; invariants no state meets "contradict". A
requirement can never apply when it cannot in any product that has it;
a requirement a conflict kept from being asked gets a warning unless it
is in a conflict itself. It
exits 1 on a conflict or a requirement that can never apply. If the project fails `entail check`, it prints the check JSON
instead and exits 1.
