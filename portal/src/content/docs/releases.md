---
title: Releases
description: How entail's release archives are built, what each holds, and the steps to publish one on GitHub.
---

A release is a GitHub release with one archive per platform, each with the z3 5.5.0 that `entail verify` runs, plus the VS Code extension, the installer, and their sums. `release/release.sh` builds them all on one Linux machine, such as an orb, and with `--publish` uploads them. Nothing in Cargo or the pre-push hook runs it.

## What a release holds

| File | What it is |
| --- | --- |
| `entail-x86_64-unknown-linux-musl.tar.gz` | Linux on x86_64 |
| `entail-aarch64-unknown-linux-musl.tar.gz` | Linux on arm64 |
| `entail-aarch64-apple-darwin.tar.gz` | macOS 13 or later on Apple silicon |
| `entail-x86_64-apple-darwin.tar.gz` | macOS 13 or later on Intel |
| `entail-vscode.vsix` | The editor extension in `editors/entail/` |
| `install.sh` | `release/install.sh`, which installs an archive |
| `SHA256SUMS` | The SHA-256 of every other file |

The archive names carry no version, so `releases/latest/download/<name>` always reaches the newest. Each archive unpacks to one folder:

```text
entail-<target>/
  bin/entail
  libexec/entail/z3
  LICENSE
  LICENSE-z3.txt
```

entail is statically linked against musl on Linux, so it runs on any distribution. The macOS builds link with zig's copy of the system libraries, so no Apple SDK is needed; the linker signs them ad hoc, which Apple silicon requires. z3 comes from z3's own GitHub release: on macOS its build for macOS 13.3, and on Linux the binary in its PyPI wheel, which needs glibc 2.27 on x86_64 or 2.38 on arm64, because z3's own Linux builds need 2.43. The script pins each download by SHA-256, the same files and sums as `SETUP.md` and `.agents/setup`, so change all three together.

## How verify finds its z3

`solver` in `apps/cli/src/main.rs` picks the program the z3 adapter runs: `ENTAIL_Z3` when it is set and not empty, else `libexec/entail/z3` beside the `bin` folder that holds the running binary, after symlinks, else `z3` on `PATH`. The bundled z3 comes before `PATH`, so a Homebrew z3 of another version cannot take its place. A build from source has no `libexec` beside it, so it runs `z3` on `PATH` as before.

## Set up once

- `gh`, signed in to an account that can create releases on GitHub. The script names the GitHub repository itself, in `repo` at its top.
- zig 0.17.1 on `PATH`, from [ziglang.org](https://ziglang.org/download/), and cargo-zigbuild: `cargo +1.99.1 install --locked cargo-zigbuild@0.25.1`. The script adds the four Rust targets itself.
- curl, unzip, and npm, for the z3 downloads and the extension.
- In the GitHub repository's settings, turn on immutable releases, so a published release's files can never change. Projects that pin a version rely on that.

## Publish a release

1. Set the new `version` in `apps/cli/Cargo.toml`, run `cargo build` to update `Cargo.lock`, and commit both. Raise `editors/entail/package.json`'s version in the same commit when the extension changed.
2. Tag the commit `v<version>`, and push the commit and the tag to GitHub.
3. Run `release/release.sh` and smoke-test an archive: install it with `ENTAIL_DOWNLOAD_URL=file://$PWD/target/dist sh release/install.sh --prefix /tmp/entail`, then run `/tmp/entail/bin/entail verify` in `examples/thermostat` with z3 left off `PATH`. Test a macOS archive on a Mac the same way, such as an Amp Mac satellite.
4. Run `release/release.sh --publish`. It refuses to run with uncommitted changes, or when HEAD lacks the tag, and creates the release with notes GitHub writes from the commits.

The script keeps z3's downloads in `target/dist-cache/`, so a second run downloads nothing, and writes the release into `target/dist/`, which each run starts afresh.

## The installer

`release/install.sh` is POSIX `sh`, so it runs on stock macOS and on any Linux. It picks the archive from `uname`, choosing Apple silicon's even from a shell under Rosetta, checks it against `SHA256SUMS`, and runs the unpacked `entail --version` and `z3 --version` before it installs anything, so a broken download changes nothing. It installs into `PREFIX/share/entail/<version>/` and replaces the symlink `PREFIX/bin/entail` last. `ENTAIL_DOWNLOAD_URL` points it at another folder of release files, such as `target/dist/` while testing, and `ENTAIL_REPO` at another GitHub repository.
