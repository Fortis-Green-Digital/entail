# entail syntax highlighting

This folder colours `.entail` files in VS Code and in every JetBrains IDE,
such as RustRover and IntelliJ IDEA. It holds one TextMate grammar,
`syntaxes/entail.tmLanguage.json`, packaged as a VS Code extension, which
JetBrains IDEs also load as a TextMate bundle.

It colours keywords, the names that definitions introduce, the action after
`shall`, state values, durations, notes, and comments. It knows only the
text, so it cannot flag mistakes or jump to a definition; run `entail check`
for those.

## VS Code

Link the folder into VS Code's extensions folder, then restart VS Code:

```sh
ln -s "$PWD/editors/entail" ~/.vscode/extensions/entail
```

On Windows, copy the folder to `%USERPROFILE%\.vscode\extensions\entail`
instead.

## JetBrains IDEs

1. Open **Settings › Editor › TextMate Bundles**. If it is missing, enable the
   bundled **TextMate Bundles** plugin under **Settings › Plugins**.
2. Click **+** and choose this `editors/entail` folder.
3. Click **OK**. Open `.entail` files are coloured at once.

The IDE reads the grammar from this folder, so a `git pull` that changes it
takes effect after the IDE restarts.
