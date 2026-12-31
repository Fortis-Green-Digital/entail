---
title: Editing the sites
description: How to edit and build the user documentation in site/ and this developer portal in portal/.
---

entail has two websites, both built with [Astro](https://astro.build) and [Starlight](https://starlight.astro.build):

| Folder | Site | For | Address | Preview |
| --- | --- | --- | --- | --- |
| `site/` | User documentation | People who write and verify specs | https://entail.fgdlabs.com | http://localhost:4321 |
| `portal/` | Developer portal | People who work on entail itself | https://portal.entail.fgdlabs.com | http://localhost:4322 |

Put a page in `site/` when it helps someone use entail: the language, the commands, their output, and how to install them. Put it in `portal/` when it explains how entail is built or how to change it: crates, tests, internals, and these sites. A user page may say what entail guarantees, such as "every conflict reported is real", and leave how it does so to the portal.

## Building

Both need Node 22.23.4 or later, which Astro requires. They build with npm, outside Cargo, so `cargo` commands and the pre-push hook do not build or check them. The user docs also need Rust: before `dev` and `build`, `scripts/build-wasm.mjs` builds `apps/web` for `wasm32-unknown-unknown`, adding that target with rustup if it is missing, and copies it to `src/editor/entail.wasm`, which git ignores.

```sh
(cd site && npm ci && npm run dev)      # user docs at http://localhost:4321
(cd portal && npm ci && npm run dev)    # this portal at http://localhost:4322
npm run build                           # in either folder: the static site, in dist/
```

The user docs' diagrams are committed SVGs, so neither build needs D2. Redraw them with `site/scripts/render-diagrams.sh` after changing an example or the diagram code; [Diagrams](/diagrams/) says when and how.

Each site links to the other in its header. The address comes from `social` in its `astro.config.mjs`, which reads `ENTAIL_PORTAL_URL` in `site/` and `ENTAIL_DOCS_URL` in `portal/`, and falls back to the local preview. Set both when you build for a real host. Each config's `site` holds its public address, which Starlight uses for canonical links and the sitemap; change it there if the site moves.

## The online editor

`/editor/` in the user docs edits the example projects and checks them in the browser. `src/pages/editor.astro` reads each example's `.entail` files and `entail.toml`, for every folder in `examples/`, and the editors' grammar when the site builds, and `src/editor/` holds the client: `checker.ts` passes a project to the WebAssembly module as JSON and reads back each file's diagnostics and links, and `editor.ts` shows them in CodeMirror, colours code with the grammar through Shiki, and keeps edits in the browser's localStorage. The module reads `entail.toml` only for `[products]`, whose entries it checks with `entail-check`'s `product_entries` as the CLI does, and assumes the default `specs` and `ontology` folders, which `apps/web`'s tests check every example keeps; the editor does not let anyone change `entail.toml`.

## Hosting

Each site is its own project on a static host such as Cloudflare Pages, both built from this repository. The host clones the whole repository, so the portal can still read `../site/` and `../editors/`, and the user docs can build `../apps/web`. Cloudflare Pages has no Rust, so when `CF_PAGES` is set and `cargo` is missing, `scripts/build-wasm.mjs` installs rustup and only the toolchain `rust-toolchain.toml` pins, with the WebAssembly target. That adds a few minutes to each build of the user docs.

| Setting | User documentation | Developer portal |
| --- | --- | --- |
| Root directory | `site` | `portal` |
| Build command | `npm ci && npm run build` | `npm ci && npm run build` |
| Output directory | `dist` | `dist` |
| `NODE_VERSION` | `22.23.4` | `22.23.4` |
| Link to the other site | `ENTAIL_PORTAL_URL=https://portal.entail.fgdlabs.com/` | `ENTAIL_DOCS_URL=https://entail.fgdlabs.com/` |
| Custom domain | `entail.fgdlabs.com` | `portal.entail.fgdlabs.com` |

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
