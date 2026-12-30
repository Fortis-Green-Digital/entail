---
title: Editor support
description: Colour, problems as you type, and go-to-definition in VS Code and JetBrains IDEs.
---

The repository's `editors/entail/` folder, which each release also ships as a VS Code extension, gives `.entail` files colour, `entail check`'s problems as you type, and go-to-definition, in VS Code and every JetBrains IDE, such as RustRover and IntelliJ IDEA.

Colour comes from one TextMate grammar, `syntaxes/entail.tmLanguage.json`. Problems and definitions come from `entail lsp`, a language server that checks each open file's whole project as `entail check` does. It reads unsaved changes from the editor, and checks again when a `.entail` file or `entail.toml` changes on disk.

[Install entail](/start/install/) first, so that it is on `PATH`. To try the language without installing anything, use the [online editor](/editor/), which checks the example projects in your browser.

## VS Code

Each release has the extension as `entail-vscode.vsix`. Download it and install it:

```sh
curl -fsSLO https://github.com/Fortis-Green-Digital/entail/releases/latest/download/entail-vscode.vsix
code --install-extension entail-vscode.vsix
```

To run the extension from a clone instead, install the client's one dependency, link the folder into VS Code's extensions folder, and restart VS Code:

```sh
(cd editors/entail && npm ci)
ln -s "$PWD/editors/entail" ~/.vscode/extensions/entail
```

On Windows, copy the folder, after `npm ci`, to `%USERPROFILE%\.vscode\extensions\entail` instead. If `entail` is not on `PATH`, set **entail.path** in the settings to its full path, then reload the window.

## JetBrains IDEs

For colour:

1. Open **Settings › Editor › TextMate Bundles**. If it is missing, enable the bundled **TextMate Bundles** plugin under **Settings › Plugins**.
2. Click **+**, choose the `editors/entail` folder, then **OK**.

For problems and go-to-definition, through Red Hat's free LSP4IJ plugin:

1. Install **LSP4IJ** from **Settings › Plugins › Marketplace**.
2. Open **Settings › Languages & Frameworks › Language Servers**, click **Import...**, and choose the `editors/entail/lsp4ij` folder.
3. Click **OK** in the New Language Server dialog it opens.

If the IDE cannot find `entail`, give its full path in the language server's **Server** tab.

## Updates

The IDE reads the grammar from the folder, so a `git pull` that changes it takes effect after the IDE restarts. A change to the server takes effect after `cargo install --path apps/cli` and a restart of the language server.
