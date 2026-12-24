// Starts `entail lsp` for entail files on disk, which shows `entail check`'s
// problems as you type and goes from a name to its definition.
const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

exports.activate = async function activate() {
  const command = vscode.workspace.getConfiguration("entail").get("path") || "entail";
  client = new LanguageClient(
    "entail",
    "entail",
    { command, args: ["lsp"] },
    { documentSelector: [{ scheme: "file", language: "entail" }] },
  );
  await client.start();
};

exports.deactivate = function deactivate() {
  // A client that failed to start, such as with no `entail` on `PATH`, has
  // nothing to stop.
  if (client?.isRunning()) return client.stop();
};
