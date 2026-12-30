---
title: Checks
description: The checks the pre-push hook and the weekly job run, the mutation ratchet, and fuzzing.
---

There is no CI yet. A pre-push hook runs the checks marked below on every push, and a weekly job, on Sundays, runs `cargo xtask guard --all`, `cargo xtask arch`, and the full mutation run on `origin/main`. Turn the hook on once per clone:

```sh
git config core.hooksPath .githooks
```

| Check | Command | Pre-push | What it does |
| --- | --- | --- | --- |
| Format | `cargo fmt --check` | yes | Fails on unformatted code. `cargo fmt` fixes it. |
| Lint | `cargo clippy --all-targets -- -Dwarnings` | yes | Fails on any clippy warning. |
| Tests | `cargo test --workspace` | yes | Unit tests, and a replay of the committed fuzz seeds. Needs Z3 5.5.0 on `PATH`: some tests compare its output word for word. |
| Commit guard | `cargo xtask guard` | yes | Requires a `Ratchet-Exemption:` trailer on commits that loosen the mutation gate. |
| Architecture | `cargo xtask arch` | yes | Keeps the core `no_std` and its dependencies inside the allowlist. |
| Mutations, changed code | `cargo xtask mutants --in-diff origin/main` | yes | Fails if a test misses a new mutant. A change to `libs/verify` takes 15 to 50 minutes, because each of its mutants reruns that crate's tests, 20 to 40 seconds. |
| Mutations, all | `cargo xtask mutants` | no, weekly | The full run: about 1,660 mutants, over 500 of them in `libs/verify`. cargo-mutants runs each mutant's tests with cargo-nextest, which stops at the first failing test. |
| Coverage | `cargo xtask coverage` | no | A per-file table and HTML in `target/llvm-cov/`. Reports only. |

Run `git fetch origin` before the guard and the in-diff mutation run, because they compare against `origin/main`.

## The mutation ratchet

cargo-mutants changes the code in small ways, such as flipping a comparison, and checks that some test fails. `mutants-baseline.txt` lists the mutants no test catches yet, and it may only shrink. A new survivor fails the push, and so does a listed mutant that no longer survives: delete its line when your test kills it.

Each package's mutants must be caught by that package's own tests. Tests in the CLI that call a library do not count for the library.

## Fuzzing

The `check_file` target runs every check on random spec files:

```sh
mkdir -p /tmp/entail-fuzz
cargo fuzz run -s none --target x86_64-unknown-linux-gnu check_file /tmp/entail-fuzz fuzz/seeds/check_file -- \
  -dict=fuzz/check_file.dict -timeout=10 -rss_limit_mb=256 -max_total_time=60
```

`--target` matters when cargo-fuzz itself is a musl build, as its prebuilt release is: it makes cargo-fuzz build for the gnu toolchain that rustup installed. Use `aarch64-unknown-linux-gnu` on arm64 Linux, and `aarch64-apple-darwin` or `x86_64-apple-darwin` on macOS.

A finding lands in `fuzz/artifacts/check_file/`. Minimise it with `cargo fuzz tmin -s none --target x86_64-unknown-linux-gnu check_file <file>`, fix the bug in the crate that owns it with a regression test there, and copy the minimised input into `fuzz/seeds/check_file/`, which `cargo test` replays.
