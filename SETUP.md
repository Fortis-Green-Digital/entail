# Setting up entail on Linux and macOS

To build entail and run every check, you need Rust, a C and C++ compiler, three cargo tools, and the z3 5.5.0 solver. `entail verify` and the tests for `adapters/z3` and `apps/cli` run z3 from `PATH`. Without it, those tests fail with "cannot run z3".

Amp orbs need none of this, because `.agents/setup` installs the same versions there. On an Amp runner, the machine needs it all, just like your own.

## 1. Install the system tools

You need Git, curl, unzip, and a C and C++ compiler. `cargo test --workspace` builds the fuzz crate, which compiles libFuzzer from C++.

On Debian or Ubuntu:

```sh copy Copy Install Command
sudo apt install git curl unzip build-essential
```

On macOS, install the Xcode Command Line Tools. They include Git and the compilers, and macOS already has curl and unzip.

```sh copy Copy Install Command
xcode-select --install
```

## 2. Install rustup

Install rustup from [rustup.rs](https://rustup.rs). `rust-toolchain.toml` pins Rust 1.99.1 with clippy, rustfmt, and llvm-tools. The first cargo command you run in the repository installs that toolchain.

## 3. Install the cargo tools

`cargo xtask mutants` refuses any cargo-mutants other than 27.1.0, because another version produces a different set of mutants.

```sh copy Copy Cargo Commands
cargo install --locked cargo-mutants --version 27.1.0   # mutation ratchet (required for push)
cargo install --locked cargo-nextest --version 0.9.154  # runs each mutant's tests (required for push)
cargo install --locked cargo-llvm-cov --version 0.9.4   # coverage report
cargo install --locked cargo-fuzz --version 0.13.2      # fuzzing
```

## 4. Install z3

Install the exact version. Some tests compare z3's output word for word, and Homebrew and Linux distributions usually ship other versions. These blocks download z3's own release build for your machine, check it against a pinned SHA-256, and install it into `~/.local/bin`. Rerunning a block replaces the binary.

### Linux (x86_64 or arm64)

Z3's own Linux builds need glibc 2.43 on x86_64 and 2.38 on arm64. So this block takes z3 from the Python wheels in the same GitHub release instead, which need only glibc 2.27 or 2.38. It runs no Python.

```sh copy Copy Linux Install
(
set -eu
case "$(uname -m)" in
  x86_64)
    Z3_ASSET=z3_solver-5.5.0.0-py3-none-manylinux_2_27_x86_64.whl
    Z3_SHA=fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060 ;;
  aarch64)
    Z3_ASSET=z3_solver-5.5.0.0-py3-none-manylinux_2_38_aarch64.whl
    Z3_SHA=c5b8e9128dc835a341ab603541e8439af2c8643ee90900f77dc37e8edd6442f4 ;;
  *) echo "no z3 build for $(uname -m)" >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
curl -fsSL -o "$tmp/z3.whl" "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/$Z3_ASSET"
echo "$Z3_SHA  $tmp/z3.whl" | sha256sum --check --quiet
unzip -q -j -d "$tmp" "$tmp/z3.whl" z3_solver-5.5.0.0.data/data/bin/z3
mkdir -p "$HOME/.local/bin"
install -m 755 "$tmp/z3" "$HOME/.local/bin/"
rm -rf "$tmp"
)
```

### macOS (Apple silicon or Intel)

z3 needs macOS 13 or later. curl doesn't mark its downloads as quarantined, so macOS runs the binary without asking. If you download it in a browser instead, run `xattr -d com.apple.quarantine` on it.

```sh copy Copy macOS Install
(
set -eu
case "$(uname -m)" in
  arm64)
    Z3_DIR=z3-5.5.0-arm64-osx-13.3
    Z3_SHA=ee0afc8a316653cf3b81a6aeb715d69fe910b761465d2e9f0d8d42de2e6bc44b ;;
  x86_64)
    Z3_DIR=z3-5.5.0-x64-osx-13.3
    Z3_SHA=20039fc7c6d9298da5deca1bee8d2f38a5ab820080fbaa9b3df02875f2c286f1 ;;
  *) echo "no z3 build for $(uname -m)" >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
curl -fsSL -o "$tmp/z3.zip" "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/$Z3_DIR.zip"
echo "$Z3_SHA  $tmp/z3.zip" | shasum -a 256 --check --quiet
unzip -q -j -d "$tmp" "$tmp/z3.zip" "$Z3_DIR/bin/z3"
mkdir -p "$HOME/.local/bin"
install -m 755 "$tmp/z3" "$HOME/.local/bin/"
rm -rf "$tmp"
)
```

### Put `~/.local/bin` on `PATH`

Put it first, so another z3 that Homebrew or your distribution installed can't take its place. Add this line to `~/.zshrc` on macOS, or to `~/.bashrc` or `~/.zshrc` on Linux, and open a new terminal:

```sh copy Copy PATH Line
export PATH="$HOME/.local/bin:$PATH"
```

An Amp runner (`amp --no-tui`) keeps the `PATH` of the shell that started it, so restart the runner from a new terminal too.

## 5. Check the setup

```sh
z3 --version      # Z3 version 5.5.0 - 64 bit ...
which z3          # .../.local/bin/z3
```

Then, from the repository root:

```sh
git config core.hooksPath .githooks   # run the checks before every push
cargo test --workspace
(cd examples/thermostat && cargo run --release -p entail -- verify)
```

Every test should pass, and `verify` on the example prints "no conflict, for runs of any length" for both products, `basic` and `with-display`, and exits 0.
