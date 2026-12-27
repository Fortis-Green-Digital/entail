---
title: Install
description: Build entail from source and install the Z3 solver it runs.
---

entail is built from source with Cargo. `entail check` and `entail lsp` need nothing else; `entail verify` also needs the Z3 solver, version 5.5.0, on `PATH`.

## Build entail

You need Rust 1.99.1 and a C compiler. Install Rust with [rustup](https://rustup.rs): the repository pins 1.99.1 in `rust-toolchain.toml`, and the first cargo command installs it. One of entail's libraries compiles a little C, and Rust links with the C compiler, so install `build-essential` on Debian or Ubuntu, or the Xcode Command Line Tools on macOS.

```sh
git clone <repository-url> entail && cd entail
cargo install --path apps/cli
entail --version
```

## Install Z3

Install exactly Z3 5.5.0. Homebrew and Linux distributions usually ship other versions, and another version can answer a question differently or take longer.

`SETUP.md`, at the root of the repository, has one block for Linux and one for macOS, which need curl and unzip. Each downloads from Z3's GitHub release, checks the download against a pinned SHA-256 sum, and installs `z3` into `~/.local/bin`. On macOS it uses Z3's own build, which needs macOS 13 or later. On Linux it takes the binary from the Python wheel in the same release, because Z3's own Linux builds need a newer glibc than most distributions ship; it runs no Python. Put that folder first on `PATH`, so that another Z3 cannot take its place:

```sh
export PATH="$HOME/.local/bin:$PATH"
```

Then check the version:

```sh
z3 --version      # Z3 version 5.5.0 - 64 bit ...
```

## Editor support

To see `.entail` files in colour, with problems as you type and go-to-definition, set up [VS Code or a JetBrains IDE](/tools/editors/).
