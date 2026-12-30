---
title: Install
description: Install a release of entail, with the Z3 solver it runs, on macOS or Linux, or build it from source.
---

A release of entail comes with the Z3 solver that `entail verify` runs, version 5.5.0, so one command installs everything. Releases run on macOS 13 or later, on Apple silicon or Intel, and on Linux, x86_64 or arm64.

## Install a release

```sh copy Copy Install Command
curl -fsSL https://github.com/Fortis-Green-Digital/entail/releases/latest/download/install.sh | sh
```

The script downloads the archive for your machine and checks it against the release's `SHA256SUMS`. It unpacks entail and its Z3 into `~/.local/share/entail/<version>/` and links `~/.local/bin/entail` to it. It needs curl and tar, and asks for no password. If `~/.local/bin` is not on `PATH`, it says so; add this line to `~/.zshrc` or `~/.bashrc`:

```sh
export PATH="$HOME/.local/bin:$PATH"
```

Then check it:

```sh
entail --version      # entail 0.1.0
```

To install a given version, or somewhere else, pass options to the script:

```sh
curl -fsSL https://github.com/Fortis-Green-Digital/entail/releases/download/v0.1.0/install.sh | sh -s -- --version 0.1.0 --prefix /opt/entail
```

Running it again replaces that version. To remove entail, delete `~/.local/bin/entail` and `~/.local/share/entail/`.

## Which Z3 verify runs

`entail verify` runs the first of these it finds:

1. The program the `ENTAIL_Z3` environment variable names.
2. The Z3 a release installed beside entail.
3. `z3` on `PATH`.

So a release keeps using its own Z3 when Homebrew or your distribution installs another. Other versions can answer a question differently or take longer, so give `ENTAIL_Z3` only a Z3 5.5.0.

## Build from source

You need Rust 1.99.1 and a C compiler. Install Rust with [rustup](https://rustup.rs): the repository pins 1.99.1 in `rust-toolchain.toml`, and the first cargo command installs it. One of entail's libraries compiles a little C, and Rust links with the C compiler, so install `build-essential` on Debian or Ubuntu, or the Xcode Command Line Tools on macOS.

```sh
git clone https://github.com/Fortis-Green-Digital/entail.git && cd entail
cargo install --path apps/cli
entail --version
```

A build from source has no Z3 beside it, so `entail verify` runs `z3` on `PATH`. `SETUP.md`, at the root of the repository, has one block for Linux and one for macOS that install exactly Z3 5.5.0 into `~/.local/bin`. Each downloads from Z3's GitHub release and checks the download against a pinned SHA-256 sum. On Linux it takes the binary from the Python wheel in the same release, because Z3's own Linux builds need a newer glibc than most distributions ship; it runs no Python. Put that folder first on `PATH`, so that another Z3 cannot take its place, then check the version:

```sh
z3 --version      # Z3 version 5.5.0 - 64 bit ...
```

## Next

- To use entail from another project, and from its agents, see [Other projects](/tools/projects/).
- To see `.entail` files in colour, with problems as you type and go-to-definition, set up [VS Code or a JetBrains IDE](/tools/editors/).
