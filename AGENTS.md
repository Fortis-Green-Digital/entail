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
                conflict() per product and vacuity() with entail-z3,
                and realizable() with entail-kind2; `entail lsp` is a
                language server that publishes check's diagnostics
                and answers go-to-definition from check's links
libs/dsl/       logos lexer, chumsky parser, spanned AST, Diagnostic,
                durations
libs/check/     check_project(): parse + checks across files, returning
                diagnostics and a link from each name to its definition;
                the CLI calls it, and imports() to learn which modules
                to load
libs/verify/    formalize() a checked requirement into FRET's form in ticks;
                evaluate() it on a finite trace, FRET's proven semantics;
                Encoding unrolls it over N ticks and prints SMT-LIB;
                groups() lists each subject's exclusive state groups;
                search() asks the Solver port for a breaking trace and
                confirms it with evaluate(); vacuity() asks whether a
                requirement can apply beside the others in a product;
                conflict() looks for events and input states the system
                cannot answer, and the smallest set of requirements
                that conflict under them;
                contract() prints each requirement's monitor, a few
                stream equations, as one Lustre contract per product;
                realizable() asks the Realizer port whether a system
                that sees only the past can meet them, confirms its
                deadlock with evaluate(), and shrinks the set;
                tick() derives the tick from every duration
adapters/z3/    Z3, the Solver that runs `z3 -in` and reads its first line;
                its tests run the real z3 and stand-in scripts in fixtures/
adapters/kind2/ Kind2, the Realizer that runs `kind2 -json` on its stdin
                and reads the contract's check; its tests run the real
                Kind 2 and a stand-in script in fixtures/
xtask/          `cargo xtask`: the mutation ratchet, its guard, the architecture
                check, and coverage
fuzz/           `check_file` fuzz target: properties of check_source on one
                file, a counting allocator, committed seeds, a dictionary
examples/       a small project: entail.toml, ontology/, specs/;
                foresight/ is a second one, whose spec only a system
                that knew the next events could meet
editors/entail/ a TextMate grammar for syntax highlighting, packaged as a
                VS Code extension that JetBrains IDEs load as a TextMate
                bundle; keep its keywords in step with the lexer. The
                extension also starts `entail lsp`; lsp4ij/ is the
                template that JetBrains IDEs' LSP4IJ plugin imports
```

Planned packages: `libs/ears` (EARS printer, then a prose EARS importer into
the DSL), `libs/ontology` (AST → RDF/OWL), `libs/codegen` (type emitters
that return text; the CLI writes the files). `.agents/setup` installs z3
5.5.0 into `~/.local/bin`, pinned by sha256, and `adapters/z3`'s tests
need it on `PATH` to run it and kill their mutants. It takes the binary from the
release's PyPI wheel, because Z3's own Linux build needs glibc 2.43. It also
installs Kind 2 4.0.0, a statically linked binary pinned by sha256, which
`adapters/kind2`'s tests and `apps/cli`'s need on `PATH`.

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
  `[workspace.dependencies]`; crates use `.workspace = true`.
- **Rust 1.99.1**, pinned in `rust-toolchain.toml` only.
- **The DSL is the only format logic runs on.** Prose EARS comes in through
  an importer and goes out through a printer. **Requirements are strict:**
  every clause names formal terms (system, action, object, states, events,
  features), and a trailing quoted string is only an unchecked note, so
  `shall "log every reading"` is an error that asks for an action. The
  importer never guesses meaning: it emits prose, and the checker tells the
  author which terms to formalise. Conditions go in the order `where`,
  `while`, then one `when` or `if … then`, before `the S shall not?
  (action Object? | be State) timing? "note"?`; the parser accepts any
  order and reports what is wrong afterwards, so authors get a targeted
  message instead of a token list.
- **Timings come from NASA's FRET, with FRET's semantics.** The timing
  after a response is `immediately`, `eventually`, `always`, `within d`,
  `after d`, `between d and d`, `for d`, `every d`, `before Event`, or
  `until Event`; each means what FRETish's timing of that name means,
  except three that are entail's own: `every` and `between`, which FRET
  lacks, and `after d`, which only forbids the response before `d` and demands
  nothing, so its real time never depends on the tick: it is FRET's
  `for d - 1` on the negated response. `between lo and hi` adds FRET's
  `within hi` to it, and the parser rejects a `lo` above `hi`. An action
  happens at a moment, so `always`, `for`, and `until` need a state
  response (`shall be Off`), and `every` needs an action. `shall not` is
  FRET's `never` and takes no timing. An action with no trigger and no
  timing is an error; with a trigger and no timing it happens eventually,
  and a state response holds always. A `while` state takes only `for d`,
  FRET's `persisted`. A duration is a whole
  number and `ms`, `s`, `min`, or `h`, held in nanoseconds, so the
  shortest is 1 ms. Time is discrete ticks, and the tick is always
  derived: `libs/verify`'s `tick` takes the longest length that divides
  every duration, which must also fit twice into the optional `[time]
  event_gap`, the shortest time between two occurrences of one event. The
  verifier will assume an event never fires on two adjacent ticks, so
  every occurrence is its own rising edge and FRET's proven templates
  apply unchanged. A check runs over twice a requirement's longest
  duration in ticks plus two (`Formal::ticks`), and `[verify] max_ticks`,
  256 by default, caps it: a requirement that needs more is left out.
  `libs/verify`'s `evaluate` follows the denotational semantics of
  Conrad et al., CPP 2022 (Definitions 4.5 to 4.9), and reports a trace
  that breaks that assumption instead of judging it. Where FRET's
  generated formula and that definition disagree, as for a `before` stop
  on the trigger's own tick, the definition wins. Three choices come from
  elsewhere. A scope that never opens holds vacuously, as FRET's formulas
  and the paper's proof have it, although Definition 4.9 as printed
  needs the scope to open. `persisted` looks back only to tick 0, as
  FRET's generated `H[0, d]` does, although FRET's manual says it cannot
  hold within `d` ticks of the start; the paper's scopes have no
  `persisted`. And `eventually` is never due in a scope interval still
  open at a trace's last tick, because a bounded trace is a prefix of a
  run that may go on, and could otherwise fake a conflict; the paper
  ends the interval with the trace. A requirement applies on a trace
  (`applies`) when a trigger fires in scope with its whole window,
  `within`'s or `between`'s deadline, `every`'s first window,
  `before`'s stop, or for `eventually` the interval's end, inside the
  trace, so an `eventually` with no scope never applies; `for` and
  `after` apply on a window the trace cuts short, and `vacuity` asks the
  solver whether it can in a run of one product that meets every other
  requirement; if not, it holds only vacuously, or the product lacks its
  features. A conflict is an environment the system cannot answer:
  events and input states are the environment's, actions and every
  other state the system's, and features are fixed to one product's.
  `conflict` asks one query through the unchanged Solver port: whether
  an environment exists such that every system behaviour breaks some
  requirement. `Encoding::bind` makes `smt_lib` bind the system's facts
  by `forall` instead of declaring them, and such a script runs z3's
  `qe-light` before `smt`; without it z3 cannot prove even one
  requirement free of conflict at the example's 42 ticks. The system
  sees the whole environment in advance, which is weaker than FRET's
  realizability, so every conflict reported is real and some a reactive
  system would meet go unreported. A witness is confirmed twice:
  `evaluate` checks that it keeps the environment's own assumptions, and
  a plain query pinned to it must find no behaviour that meets every
  requirement. Shrinking the set asks once per requirement, dropping it
  and keeping it if the rest no longer conflict, or reporting it as
  undecided if that check cannot decide; then each event of the witness
  is dropped while no behaviour answers what is left. When the solver
  cannot decide a product, no conflict was found but none was proven,
  which is a warning, and its requirements are still asked whether they
  can apply. FRET's other scopes (`before`,
  `after`, `only`) wait until a spec needs them. The SMT encoding
  (`Encoding`) is tested against `evaluate`, never ported from FRET's
  formulas: its tests compute every timing's formula on random traces
  and compare. `Encoding::holds` relies on the quiet-tick assumption to
  treat every occurrence as an edge, so every solver query must also
  assert `Encoding::quiet`, and `Encoding::exclusive` so that no subject
  holds two values of one group at once. Its size grows with the ticks times the
  longest duration, so long durations at a fine tick make large scripts.
  Equal nodes are built once, `and`, `or`, and `not` fold constants as they
  are built, and `smt_lib` prints only what the assertions reach, so a
  query that pins one side of a run, as every conflict query does, keeps
  only the formula over the other side. Every constant is still declared,
  because the Solver port's values come back in `constants()` order.
- **Realizability comes from Kind 2, as FRET's does.** `realizable` asks
  whether a system that sees only the past and the current tick can meet
  every requirement of a product, in runs of any length, so it covers
  requirements `max_ticks` leaves out and catches conflicts the bounded
  check misses, where meeting one requirement now needs the next tick's
  events. `libs/verify/src/monitor.rs` turns each requirement into a few
  stream equations, flags and capped counters, that are false at the tick
  the run so far first fails; every timing is a safety property under
  `evaluate`, the lenient `eventually` included, so none is left out.
  `lustre.rs` prints them as one node per requirement and one imported
  node, `System`, whose contract assumes the quiet ticks and the input
  groups and guarantees the system groups and each monitor. The monitors
  are tested against `evaluate` on random traces, never ported from FRET.
  Kind 2's speed depends on the encoding more than on durations: a
  counter's "none" is -1, below its range, not `cap + 1`; exactly one
  value is Boolean, not a sum; a trigger is the event itself, which the
  quiet-tick assumption allows; and a duty's state holds its starting
  value out of scope instead of resetting at each interval's start. Each
  of these took the example from a timeout to under 2 s. `realizable`
  confirms a deadlock with `evaluate` on every tick before the stuck one,
  and shrinks the set as `conflict` does, one question per requirement.
  `entail verify` asks it only in products with no bounded conflict,
  because a conflict for a system that sees every event in advance is one
  for any system; there it asks Kind 2 once (`confirm`, no shrinking)
  to confirm the conflicting set, checks its deadlock with `evaluate`, and
  fails if Kind 2 can meet it; an undecided answer is noted on the
  conflict. A requirement `max_ticks` leaves
  out is "left out of the bounded checks" when Kind 2 judged a product
  with it, and "left out of verification" when nothing did, as in a
  product where Kind 2 only confirmed a conflict without it. Kind 2's deadlock shows where one
  system gets stuck, not a play the environment can force.
- **Parser:** logos lexes, chumsky parses, ariadne renders. Every
  requirement and name carries a span: byte offsets into the UTF-8 source.
  A file is a flat list of items (`import`, `req`, and the ontology
  definitions `class`, `action`, `state`, `event`, `feature`), each
  starting with its own keyword. A malformed item yields
  a diagnostic and parsing continues with the next one. Recovery skips flat
  to the next `}` or item keyword (`req`, `import`, `class`, `action`,
  `state`, `event`, `feature`), never by balancing braces, so a broken
  block cannot swallow later ones. Keep items flat and recovery iterative;
  recursive recovery made memory grow with each `{`. No lossless tree
  (rowan) until an LSP or formatter is a goal.
- **The ontology is a forest of single superclasses.** `class A : B` takes
  one superclass and `action a(B)` one object; a second parses so the
  diagnostic can say so. Classes, actions, events, and features share one
  namespace. State group names are scoped by owner, like their values, so
  `Door` and `Valve` may both have a `Mode`, matching the `Owner.Group`
  IRIs; a state value must be unique among its owner's groups. A class
  inherits its superclasses' groups, so a subclass may not reuse a group
  name or value of a class above it. `while S is X` needs X to be a value
  of a group of S or of a class above S; an action's object is given
  exactly when the action takes one, and is that class or a subclass.
  The system sets a state group unless it starts with `input`, as in
  `input state Health of Device = Healthy | Faulted`, which the
  environment sets for the owner and every class below it; so neither
  `shall be` nor `shall not be` may name a value of an input group. Marking a group `input` by
  mistake can invent conflicts, and leaving one unmarked can only hide
  them, which is why the system is the default. In the verifier each
  group holds exactly one value at every tick: `groups` collects a
  subject's groups and those above it, `Encoding::exclusive` asserts it,
  and `evaluate` reports a trace that breaks it as `NotOneValue` instead
  of judging it, as it does for a burst.
  `libs/check/src/ontology.rs` finds cycles by walking up with one path and
  a visit mark per class, then walks down once from each class with no
  superclass, keeping the names of the classes above in scope and
  numbering classes as it enters and leaves them, so "is a subclass of" is
  two comparisons. A class in or below a cycle is never entered, and its
  states and objects go unchecked, because the cycle is flagged. Every
  table stays linear, because deep chains are the fuzzer's easiest way
  past the 1024 bytes per input byte bound, and a diagnostic that can
  repeat per reference names only text at that reference, never an owner
  or class named elsewhere. Later walks must keep to the same rules.
- **Keywords are reserved before they are used.** `libs/dsl/src/lexer.rs`
  lexes every keyword the planned grammar needs, including the time words
  (`within`, `every`, `after`, `between`, `before`, `for`, `until`,
  `immediately`, `eventually`, `always`), `be`, `input`, and `not` and
  `or`, so a later feature never turns a name some spec already uses into
  a keyword.
  Reserve a new keyword as early as you know you need it.
- **A project is `entail.toml` plus files whose extension gives their
  role.** `.onto.entail` files hold definitions and are modules named by
  their path under an ontology root (`ontology/hvac/sensors.onto.entail` is
  `hvac.sensors`); `.spec.entail` files hold requirements and are never
  imported. Any other name is an error asking for one of the two, as is a
  `req` in an ontology file, a definition in a spec file, or an ontology
  file no import could name (outside the ontology roots, or with a `.` in a
  folder or file name). `entail.toml` has `[project] base_iri` (absolute,
  ending in `#` or `/`, only IRI characters), `[paths] specs` and
  `ontology`, defaulting to `["specs"]` and `["ontology"]`, and an optional
  `[time] event_gap`, a duration such as `"300 ms"`, an optional
  `[verify] max_ticks`, at least 2, and an optional
  `[products]` table naming each product that ships with its features,
  such as `with-display = ["Display"]`; ontology roots may not overlap, so
  each file has one module name. Every feature a product lists must be a
  feature the ontology defines, whatever the imports. Only a run over the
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
  defined once per project and a superclass may come from another module.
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
  either change alters which mutants exist. The full run takes about 8
  minutes, so the pre-push hook runs `cargo xtask mutants --in-diff
  origin/main`: only mutants in code changed since the merge base, which
  still fails on a new survivor but cannot see a stale baseline line or an
  untouched mutant that a removed test lets survive. The nightly check runs
  the full set and catches those.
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
  schedule therefore checks `origin/main` every night at 02:00 London time:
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
cargo xtask mutants                     # full mutation run + baseline check (~8 min)
cargo xtask mutants --in-diff origin/main  # only changed code; what pre-push runs
cargo xtask guard                       # commits since origin/main; --all for all history
cargo xtask arch                        # hexagonal layers: crate graph + compiled core source
cargo xtask coverage                    # per-file table, lcov + HTML in target/llvm-cov/
(cd examples && cargo run -p entail -- check)   # the whole example project
(cd examples && cargo run -p entail -- check --format json specs/thermostat.spec.entail)
(cd examples && cargo run --release -p entail -- verify)  # needs z3 and kind2
(cd examples && cargo run --release -p entail -- verify --format json --timeout 30)
(cd examples/foresight && cargo run --release -p entail -- verify)  # not realizable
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

`entail verify --format json` prints `{"tick", "ticks", "event_spacing",
"products", "files"}`: the tick and spacing as durations such as `"500 ms"`
(null when no requirement has a duration and there is no `event_gap`), each
product's `name` (null for the one with every feature), sorted `features`,
`conflict` (`"none"`, `"found"`, `"unknown"` when none was found but
none proven, or `"empty"` when it has no requirement to check), and
`realizable` (`"yes"`, `"no"`, `"unknown"`, or `"empty"`), and each file with findings as `{"path",
"findings"}`, sorted by path. A finding is a diagnostic as above plus
`severity` (`"error"` or `"warning"`) and `notes`, such as a conflict's
events. A requirement can never apply when it cannot in any product that has
it; that is asked only in products with no conflict found, and a
requirement left unasked gets a warning unless it is in a conflict. It
exits 1 on a conflict, requirements no reactive system can meet, or a
requirement that can never apply. If the project fails `entail check`, it prints the check JSON
instead and exits 1.
