---
title: Other projects
description: Pin an entail release in another project, so its collaborators, CI, and coding agents all run the same version.
---

A project that keeps its requirements in entail should name the release it uses, so everyone who checks them, people, CI, and coding agents alike, gets the same answers. Install that release in the project's setup script, and tell its agents how to run entail.

## Pin a version

Put this in the script that sets up the project: a setup script such as `.agents/setup`, a CI step, or a line in the README for collaborators. It installs the release only when that version is missing, so running it again costs nothing:

```sh copy Copy Setup Lines
ENTAIL_VERSION=0.1.1
if ! "$HOME/.local/bin/entail" --version 2>/dev/null | grep -qx "entail $ENTAIL_VERSION"; then
  curl -fsSL "https://github.com/Fortis-Green-Digital/entail/releases/download/v$ENTAIL_VERSION/install.sh" \
    | sh -s -- --version "$ENTAIL_VERSION"
fi
export PATH="$HOME/.local/bin:$PATH"
```

The installer comes from the same release as the version it installs, so a later release cannot change what this script does. To move the project to a new release, change `ENTAIL_VERSION` in one commit, and fix any new findings in the same one.

## Tell agents how to use it

Coding agents read guidance files such as `AGENTS.md` or `CLAUDE.md` at the root of the project. Add a section like this one, with the project's own folders:

````md copy Copy Agent Guidance
## Requirements

Requirements live in `specs/` and `ontology/`, in the entail DSL; `entail.toml` is the project file. The setup script installs entail.

- After changing a `.entail` file, run `entail check --format json`. It prints `{"files": [...]}`, each with its `diagnostics`: `message` says what is wrong, `label` what was expected at `line` and `column`. It exits 0 when everything is valid.
- Before finishing, run `entail verify --format json`. It exits 1 on a conflict between requirements, or on a requirement that can never apply; each finding names the requirements and the state it starts from in `notes`. Fix one by changing a requirement or by adding an invariant that rules the state out. `"conflict": "unknown"` means no conflict was found but none was proven, which is a warning.
- Never write prose in a requirement: every clause names terms the ontology defines. Put free text in `#[note = "..."]` above the item, timings included, because entail does not check them.
````

The [JSON output](/reference/json/) page describes every field.
