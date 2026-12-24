# Setting up entail on Linux and macOS

To build entail and run every check, you need Rust, a C and C++ compiler, three cargo tools, and two solvers: z3 5.5.0 and Kind 2 4.0.0. `entail verify` and the tests for `adapters/z3`, `adapters/kind2`, and `apps/cli` run the solvers from `PATH`. Without them, those tests fail with "cannot run z3" or "cannot run Kind 2".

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
cargo install --locked cargo-llvm-cov --version 0.9.4   # coverage report
cargo install --locked cargo-fuzz --version 0.13.2      # fuzzing
```

## 4. Install z3 and Kind 2

Install the exact versions. Some tests compare z3's output word for word, and Homebrew and Linux distributions usually ship other versions. These blocks download each project's own release build for your machine, check it against a pinned SHA-256, and install it into `~/.local/bin`. Rerunning a block replaces the binaries.

### Linux (x86_64 or arm64)

Z3's own Linux builds need glibc 2.43 on x86_64 and 2.38 on arm64. So this block takes z3 from the Python wheels in the same GitHub release instead, which need only glibc 2.27 or 2.38. It runs no Python. Kind 2 is statically linked, so it runs on any glibc.

```sh copy Copy Linux Install
(
set -eu
case "$(uname -m)" in
  x86_64)
    Z3_ASSET=z3_solver-5.5.0.0-py3-none-manylinux_2_27_x86_64.whl
    Z3_SHA=fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060
    KIND2_ASSET=kind2-v4.0.0-linux-x86_64.tar.gz
    KIND2_SHA=88a3e1dc553a466cf45406bb6e8863f66560aa46b903e546eb8297d19dc0bd59 ;;
  aarch64)
    Z3_ASSET=z3_solver-5.5.0.0-py3-none-manylinux_2_38_aarch64.whl
    Z3_SHA=c5b8e9128dc835a341ab603541e8439af2c8643ee90900f77dc37e8edd6442f4
    KIND2_ASSET=kind2-v4.0.0-linux-arm64.tar.gz
    KIND2_SHA=dc734ec60bdcd04a001aefc5908e086cdea3f722637e8035f1c7f43a741e1f10 ;;
  *) echo "no z3 and Kind 2 builds for $(uname -m)" >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
curl -fsSL -o "$tmp/z3.whl" "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/$Z3_ASSET"
curl -fsSL -o "$tmp/kind2.tar.gz" "https://github.com/kind2-mc/kind2/releases/download/v4.0.0/$KIND2_ASSET"
echo "$Z3_SHA  $tmp/z3.whl" | sha256sum --check --quiet
echo "$KIND2_SHA  $tmp/kind2.tar.gz" | sha256sum --check --quiet
unzip -q -j -d "$tmp" "$tmp/z3.whl" z3_solver-5.5.0.0.data/data/bin/z3
tar xzf "$tmp/kind2.tar.gz" -C "$tmp" kind2
mkdir -p "$HOME/.local/bin"
install -m 755 "$tmp/z3" "$tmp/kind2" "$HOME/.local/bin/"
rm -rf "$tmp"
)
```

### macOS (Apple silicon or Intel)

z3 needs macOS 13 or later, and Kind 2 needs macOS 12 or later. curl doesn't mark its downloads as quarantined, so macOS runs these binaries without asking. If you download them in a browser instead, run `xattr -d com.apple.quarantine` on each one.

```sh copy Copy macOS Install
(
set -eu
case "$(uname -m)" in
  arm64)
    Z3_DIR=z3-5.5.0-arm64-osx-13.3
    Z3_SHA=ee0afc8a316653cf3b81a6aeb715d69fe910b761465d2e9f0d8d42de2e6bc44b
    KIND2_ASSET=kind2-v4.0.0-macos-12-arm64.tar.gz
    KIND2_SHA=5e97a99440dd4df8765c426ec4adeb8a6af6780363c06c4c9fb0eb3290dc7d54 ;;
  x86_64)
    Z3_DIR=z3-5.5.0-x64-osx-13.3
    Z3_SHA=20039fc7c6d9298da5deca1bee8d2f38a5ab820080fbaa9b3df02875f2c286f1
    KIND2_ASSET=kind2-v4.0.0-macos-12-x86_64.tar.gz
    KIND2_SHA=4d68be5d14bbb3b98556bf3447059dfd8c83180005f2bcf16c767b346a52b235 ;;
  *) echo "no z3 and Kind 2 builds for $(uname -m)" >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
curl -fsSL -o "$tmp/z3.zip" "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/$Z3_DIR.zip"
curl -fsSL -o "$tmp/kind2.tar.gz" "https://github.com/kind2-mc/kind2/releases/download/v4.0.0/$KIND2_ASSET"
echo "$Z3_SHA  $tmp/z3.zip" | shasum -a 256 --check --quiet
echo "$KIND2_SHA  $tmp/kind2.tar.gz" | shasum -a 256 --check --quiet
unzip -q -j -d "$tmp" "$tmp/z3.zip" "$Z3_DIR/bin/z3"
tar xzf "$tmp/kind2.tar.gz" -C "$tmp" kind2
mkdir -p "$HOME/.local/bin"
install -m 755 "$tmp/z3" "$tmp/kind2" "$HOME/.local/bin/"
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
kind2 --version   # kind2 v4.0.0
which z3          # .../.local/bin/z3
```

Then, from the repository root:

```sh
git config core.hooksPath .githooks   # run the checks before every push
cargo test --workspace
(cd examples && cargo run --release -p entail -- verify)
```

Every test should pass. `verify` on the example exits 1 on purpose: its spec conflicts in both products, `basic` and `with-display`, and neither is realizable.
