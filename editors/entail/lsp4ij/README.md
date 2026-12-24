# entail language server for JetBrains IDEs

This template runs `entail lsp` for every `*.entail` file. Install `entail`
first, with `cargo install --path apps/cli` from the repository, so that it
is on `PATH`. If the IDE cannot find it, edit the language server's command
in the IDE's settings and give the full path, such as
`~/.cargo/bin/entail lsp`.
