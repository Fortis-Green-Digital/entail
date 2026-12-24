# entail in VS Code and JetBrains IDEs

This folder gives `.entail` files colour, `entail check`'s problems as you
type, and go-to-definition, in VS Code and in every JetBrains IDE, such as
RustRover and IntelliJ IDEA.

Colour comes from one TextMate grammar, `syntaxes/entail.tmLanguage.json`,
which knows only the text. Problems and definitions come from `entail lsp`,
a language server that checks each open file's whole project as `entail
check` does, reading unsaved changes from the editor, and checks again when
a `.entail` file or `entail.toml` changes on disk. A file in no project is
checked with the modules it imports. An open file the check skips, such as
one outside the folders `entail.toml` lists, has a warning that says why.

Install `entail` first, so that it is on `PATH`:

```sh
cargo install --path apps/cli
```

## VS Code

Install the client's one dependency, link the folder into VS Code's
extensions folder, and restart VS Code:

```sh
(cd editors/entail && npm ci)
ln -s "$PWD/editors/entail" ~/.vscode/extensions/entail
```

On Windows, copy the folder, after `npm ci`, to
`%USERPROFILE%\.vscode\extensions\entail` instead. If `entail` is not on
`PATH`, set **entail.path** in the settings to its full path, then reload
the window.

## JetBrains IDEs

Colour:

1. Open **Settings › Editor › TextMate Bundles**. If it is missing, enable the
   bundled **TextMate Bundles** plugin under **Settings › Plugins**.
2. Click **+** and choose this `editors/entail` folder, then **OK**.

Problems and go-to-definition, through Red Hat's free LSP4IJ plugin:

1. Install **LSP4IJ** from **Settings › Plugins › Marketplace**.
2. Open **Settings › Languages & Frameworks › Language Servers**, click
   **Import...**, and choose the `editors/entail/lsp4ij` folder.
3. Click **OK** in the New Language Server dialog it opens.

The template maps files by the name pattern `*.entail`, so the TextMate
grammar keeps colouring them. Its command is `entail lsp`; if the IDE
cannot find `entail`, give its full path in the language server's
**Server** tab.

The IDE reads the grammar from this folder, so a `git pull` that changes it
takes effect after the IDE restarts. A change to the server takes effect
after `cargo install --path apps/cli` and a restart of the language server.
