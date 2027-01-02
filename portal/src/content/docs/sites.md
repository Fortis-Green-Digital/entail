---
title: Editing the sites
description: How to edit and build the user documentation in site/, this developer portal in portal/, and the playground in playground/.
---

entail has three websites, all built with [Astro](https://astro.build), the first two with [Starlight](https://starlight.astro.build):

| Folder | Site | For | Address | Preview |
| --- | --- | --- | --- | --- |
| `site/` | User documentation | People who write and verify specs | https://entail.fgdlabs.com | http://localhost:4321 |
| `portal/` | Developer portal | People who work on entail itself | https://portal.entail.fgdlabs.com | http://localhost:4322 |
| `playground/` | Playground | People trying entail, check, verify, and diagrams, without installing it | https://play.entail.fgdlabs.com | http://localhost:4323 |

Put a page in `site/` when it helps someone use entail: the language, the commands, their output, and how to install them. Put it in `portal/` when it explains how entail is built or how to change it: crates, tests, internals, and these sites. A user page may say what entail guarantees, such as "every conflict reported is real", and leave how it does so to the portal.

## Building

All need Node 22.23.4 or later, which Astro requires. They build with npm, outside Cargo, so `cargo` commands and the pre-push hook do not build or check them. The user docs also need Rust: before `dev` and `build`, `scripts/build-wasm.mjs` builds `apps/web` for `wasm32-unknown-unknown`, adding that target with rustup if it is missing, and copies it to `src/editor/entail.wasm`, which git ignores.

```sh
(cd site && npm ci && npm run dev)      # user docs at http://localhost:4321
(cd portal && npm ci && npm run dev)    # this portal at http://localhost:4322
(cd playground && npm ci && npm run dev)  # the playground at http://localhost:4323
npm run build                           # in any of them: the static site, in dist/
```

The user docs' diagrams are committed SVGs, so neither build needs D2. Redraw them with `site/scripts/render-diagrams.sh` after changing an example or the diagram code; [Diagrams](/diagrams/) says when and how.

Each site links to the other in its header. The address comes from `social` in its `astro.config.mjs`, which reads `ENTAIL_PORTAL_URL` in `site/` and `ENTAIL_DOCS_URL` in `portal/`, and falls back to the local preview. Set both when you build for a real host. Each config's `site` holds its public address, which Starlight uses for canonical links and the sitemap; change it there if the site moves.

## The online editor

`/editor/` in the user docs edits the example projects and checks them in the browser. `src/pages/editor.astro` reads each example's `.entail` files and `entail.toml`, for every folder in `examples/`, and the editors' grammar when the site builds, and `src/editor/` holds the client: `checker.ts` passes a project to the WebAssembly module as JSON and reads back each file's diagnostics and links, and `editor.ts` shows them in CodeMirror, colours code with the grammar through Shiki, and keeps edits in the browser's localStorage. The module reads `entail.toml` for `[products]`, whose entries it checks with `entail-check`'s `product_entries` as the CLI does, and assumes the default `specs` and `ontology` folders, so it reports a `[paths]` entry that lists others, and a file `toml` cannot read; the rest of `entail.toml` is the CLI's to check. It names files with `entail-check`'s `role` and `module_name`, as the CLI does, so a `.entail` file with no role, or an ontology file outside `ontology/` or with a name no import can write, gets the CLI's message. This editor does not let anyone change `entail.toml`.

## The playground

The playground is its own site, so that its headers cannot affect the docs: it checks as the online editor does, runs `entail verify` only when the reader presses Verify or Ctrl-Enter, and draws what `entail diagram` writes, as the developer portal's Diagrams page describes. Readers can also edit `entail.toml`, and add, rename, and delete `.onto.entail` and `.spec.entail` files in any example. A new file's dialog adds the default folder and the extension, and accepts only the lexer's name shape for an ontology file's parts; the checker reports a part that is a keyword, such as `object` or `a`. `editor.ts` keeps each changed example as one localStorage record, `entail-playground:<example>`, holding all its files, and removes the record once the files match the example again. The first read of an example turns the per-file keys earlier versions wrote, `entail-playground:<example>:<path>`, into that record. New project makes a project of the reader's own from a starter lamp: its files live under `entail-playground-project:<name>`, always kept, and `entail-playground-projects` lists the names, so a project can share an example's name. Its hash is `#mine/<name>`, which only opens in the browser that made it, and Delete project replaces Reset example while one is open. `src/transfer.ts` moves files in and out, with `fflate` for zips. An upload, whether files, a dropped or chosen folder, or a zip, keeps paths from the shallowest `entail.toml` in it and only the files `entail check` would find there; otherwise it puts each `.entail` file in `ontology/` or `specs/` by its extension, numbering a second file that lands on the same path. It reports every `.entail` file or `entail.toml` it leaves out: outside the project's folder or `specs/` and `ontology/`, hidden, over 512 KB, not UTF-8, or in a zip inside the zip. It refuses an upload that would take the project over 2 MB, so localStorage can keep it, and one that finishes after the reader switched project or started verify. Download .zip saves the project as one folder laid out as `entail check` reads it; the CLI also checks the parts of `entail.toml` the playground does not, such as `base_iri`, so an edited `entail.toml` can pass here and fail there. Like the docs, it needs Rust: `scripts/build-wasm.mjs` builds `apps/web`, the same checker the online editor runs, and `apps/play`, the verifier, into `src/wasm/`, and copies z3 from the `z3-solver` package, pinned to 5.5.0 as the CLI's z3 is, into `public/z3/`, and the licences the page links to into `public/licenses/`: z3's MIT licence, and D2.js's Mozilla Public License 2.0 with its third-party notices. Git ignores all three. The notice names z3's and D2.js's versions and links D2.js's source at D2's `v0.12.2` tag, so change it with either pin.

Verify runs in two workers. `src/verify-worker.ts` runs `apps/play`, whose import `solve` posts z3's input to `public/z3-worker.js` and waits with `Atomics.wait` on a `SharedArrayBuffer` until the answer is written there, so the verifier stays synchronous, as the `Solver` port is. The z3 worker runs z3's WebAssembly build, which uses threads, so the page must be cross-origin isolated: `public/_headers` sends `Cross-Origin-Opener-Policy` and `Cross-Origin-Embedder-Policy` on Cloudflare Pages, and `astro.config.mjs` sends them from the dev and preview servers. z3 reserves 2 GiB of shared memory, which only ending its worker frees, so Cancel ends both workers and the next verify starts a fresh z3; never start a second z3 before ending the first. Drawing the possible moves uses the same z3 and the same worker, so Verify and Draw possible moves each wait for the other.

z3's module is about 40 MB, over Cloudflare Pages' 25 MiB limit per file, so the build script splits it into two halves named `*.wasm`, which Cloudflare compresses to about 9 MB in all, and the z3 worker joins them. z3's own `eval_smtlib2_string` frees its script before z3 reads it ([Z3Prover/z3#12490](https://github.com/Z3Prover/z3/issues/12490)), so the worker copies each script into z3's memory itself. The page verifies only a project whose last check saw its current text and found nothing, and greys out findings once any file changes.

## Hosting

Each site is its own project on a static host such as Cloudflare Pages, all built from this repository. The host clones the whole repository, so the portal can still read `../site/` and `../editors/`, and the user docs and the playground can build `../apps/`. Cloudflare Pages has no Rust, so when `CF_PAGES` is set and `cargo` is missing, `scripts/build-wasm.mjs` installs rustup and only the toolchain `rust-toolchain.toml` pins, with the WebAssembly target. That adds a few minutes to each build of the user docs and the playground.

| Setting | User documentation | Developer portal | Playground |
| --- | --- | --- | --- |
| Root directory | `site` | `portal` | `playground` |
| Build command | `npm ci && npm run build` | `npm ci && npm run build` | `npm ci && npm run build` |
| Output directory | `dist` | `dist` | `dist` |
| `NODE_VERSION` | `22.23.4` | `22.23.4` | `22.23.4` |
| Link to the other site | `ENTAIL_PORTAL_URL=https://portal.entail.fgdlabs.com/` | `ENTAIL_DOCS_URL=https://entail.fgdlabs.com/` | none; it links to the docs' address |
| Custom domain | `entail.fgdlabs.com` | `portal.entail.fgdlabs.com` | `play.entail.fgdlabs.com` |

In the DNS for `fgdlabs.com`, each domain is a CNAME to its project's host address, such as `<project>.pages.dev`, and the host issues its HTTPS certificate.

## Writing a page

Every page is a Markdown file under `src/content/docs/`, and its path is its URL: `verify/conflicts.md` is `/verify/conflicts/`. Start it with a title and a one-line description:

```yaml
---
title: Conflicts
description: How entail finds requirements that no system can meet together.
---
```

Add the page to the sidebar in the site's `astro.config.mjs`. Use `.mdx` only when a page needs a component, as the user site's home page does for its cards.

## entail code blocks

Fence entail code with `entail`. Both sites colour it with the editors' own grammar, `editors/entail/syntaxes/entail.tmLanguage.json`, so a change to the grammar shows up at the next build.

````text
```entail
#[note = "to the audit log"]
requirement THERM-002 { when reading, the Thermostat shall log a Reading }
```
````

Copy diagnostics and other output from a real run, fenced with `text`, so the docs never show a message entail does not print.
