//! `entail lsp`: a language server that shows `entail check`'s problems in
//! an editor as the author types, and goes from a name to its definition.
//!
//! It checks a file's whole project, as `entail check` with no files does,
//! or, for a file in no project, the file and what it imports. Each project
//! is checked again after every change to an open file, reading open files
//! from the editor's text rather than the disk, once the editor has sent
//! every change it has queued. Positions count UTF-16 code units, which is
//! what LSP uses unless a client asks for another, and only `\n` ends a
//! line, as in the rest of the CLI.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use entail_dsl::{Diagnostic, Span};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument, LogMessage,
    Notification as _, PublishDiagnostics,
};
use lsp_types::request::{GotoDefinition, Request as _};
use lsp_types::{
    DiagnosticRelatedInformation, DiagnosticSeverity, DidChangeTextDocumentParams,
    DidCloseTextDocumentParams, DidOpenTextDocumentParams, GotoDefinitionParams,
    GotoDefinitionResponse, InitializeParams, Location, LocationLink, LogMessageParams,
    MessageType, OneOf, Position, PublishDiagnosticsParams, Range, ServerCapabilities,
    TextDocumentSyncCapability, TextDocumentSyncKind, Uri,
};

use crate::load::Open;
use crate::{Found, Outcome, config, gather};

/// What a failed server returns.
pub type Failure = Box<dyn Error + Send + Sync>;

/// Answers the client on `connection` until it asks the server to shut
/// down, or hangs up.
pub fn serve(connection: &Connection) -> Result<(), Failure> {
    let capabilities = ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        definition_provider: Some(OneOf::Left(true)),
        ..ServerCapabilities::default()
    };
    let params = connection.initialize(serde_json::to_value(capabilities)?)?;
    let params: InitializeParams = serde_json::from_value(params)?;
    let links = params
        .capabilities
        .text_document
        .and_then(|t| t.definition)
        .and_then(|d| d.link_support)
        .unwrap_or(false);
    let mut server = Server {
        connection,
        links,
        open: Open::new(),
        homes: BTreeMap::new(),
    };
    for message in &connection.receiver {
        match message {
            Message::Request(request) => {
                if connection.handle_shutdown(&request)? {
                    return Ok(());
                }
                server.request(request)?;
            }
            Message::Notification(notification) => server.notification(notification)?,
            Message::Response(_) => {}
        }
        // Checked only once the client has nothing more queued, so a burst
        // of keystrokes is checked once.
        if connection.receiver.is_empty() {
            server.check_all()?;
        }
    }
    Ok(())
}

/// The server's state between messages.
struct Server<'a> {
    /// Where it talks to the client.
    connection: &'a Connection,
    /// Whether the client takes a definition as a `LocationLink`, which
    /// underlines the whole name it was asked from.
    links: bool,
    /// The text of each file open in the editor, by real path.
    open: Open,
    /// Each project, or file in no project, with an open file, by the path
    /// of its `entail.toml` or of the file.
    homes: BTreeMap<PathBuf, Home>,
}

/// A project, or a file in no project, that the server checks.
struct Home {
    /// Whether it is a project, rather than one file and what it imports.
    project: bool,
    /// What the last check found, or `None` until it is checked again.
    found: Option<Found>,
    /// The files it last published diagnostics for, by real path, so
    /// those it no longer reports on can be cleared.
    published: BTreeSet<PathBuf>,
}

impl Server<'_> {
    /// Answers `request`: a definition, or an error for any other method.
    fn request(&mut self, request: Request) -> Result<(), Failure> {
        if request.method != GotoDefinition::METHOD {
            let message = format!("entail lsp does not answer `{}`", request.method);
            let response = Response::new_err(request.id, ErrorCode::MethodNotFound as i32, message);
            self.connection.sender.send(response.into())?;
            return Ok(());
        }
        let params: GotoDefinitionParams = serde_json::from_value(request.params)?;
        let at = params.text_document_position_params;
        let definition = self.definition(&at.text_document.uri, at.position)?;
        let response = Response::new_ok(request.id, definition);
        self.connection.sender.send(response.into())?;
        Ok(())
    }

    /// Follows the file opened, changed, or closed in `notification`, and
    /// marks every home to be checked again, since a change to one module
    /// can change any project that imports it.
    fn notification(&mut self, notification: Notification) -> Result<(), Failure> {
        let method = notification.method.as_str();
        let params = notification.params;
        let (uri, text) = match method {
            DidOpenTextDocument::METHOD => {
                let params: DidOpenTextDocumentParams = serde_json::from_value(params)?;
                (params.text_document.uri, Some(params.text_document.text))
            }
            DidChangeTextDocument::METHOD => {
                let params: DidChangeTextDocumentParams = serde_json::from_value(params)?;
                // With full sync, the last change holds the whole text.
                let Some(change) = params.content_changes.into_iter().last() else {
                    return Ok(());
                };
                (params.text_document.uri, Some(change.text))
            }
            DidCloseTextDocument::METHOD => {
                let params: DidCloseTextDocumentParams = serde_json::from_value(params)?;
                (params.text_document.uri, None)
            }
            _ => return Ok(()),
        };
        let Some(path) = path_of(&uri) else {
            return Ok(());
        };
        match text {
            Some(text) => {
                self.open.insert(path.clone(), text);
                let (key, project) = home_of(&path);
                self.homes.entry(key).or_insert(Home {
                    project,
                    found: None,
                    published: BTreeSet::new(),
                });
            }
            None => {
                self.open.remove(&path);
                // A file in no project is checked only while it is open.
                if let Some(home) = self.homes.remove(&path) {
                    self.publish(&home.published, &BTreeMap::new())?;
                }
            }
        }
        for home in self.homes.values_mut() {
            home.found = None;
        }
        Ok(())
    }

    /// Checks every home that changed since it was last checked, and
    /// publishes what it found.
    fn check_all(&mut self) -> Result<(), Failure> {
        let keys: Vec<PathBuf> = self.homes.keys().cloned().collect();
        for key in keys {
            self.check(&key)?;
        }
        Ok(())
    }

    /// Checks the home at `key` unless its last check still holds, then
    /// publishes the diagnostics of every file it reports on, clearing
    /// those of files it no longer reports on.
    fn check(&mut self, key: &Path) -> Result<(), Failure> {
        let Some(home) = self.homes.get(key) else {
            return Ok(());
        };
        if home.found.is_some() {
            return Ok(());
        }
        let folder = key.parent().unwrap_or(key);
        let named = if home.project {
            Vec::new()
        } else {
            Vec::from([key.to_path_buf()])
        };
        let found = match gather(folder, &named, &self.open) {
            Ok(found) => Some(found),
            Err(problem) => {
                let params = LogMessageParams {
                    typ: MessageType::ERROR,
                    message: problem,
                };
                let notification = Notification::new(LogMessage::METHOD.to_string(), params);
                self.connection.sender.send(notification.into())?;
                None
            }
        };
        let diagnostics = found.as_ref().map(reported).unwrap_or_default();
        let old = self.homes.get(key).map(|h| h.published.clone());
        self.publish(&old.unwrap_or_default(), &diagnostics)?;
        if let Some(home) = self.homes.get_mut(key) {
            home.published = diagnostics.into_keys().collect();
            home.found = found;
        }
        Ok(())
    }

    /// Sends `diagnostics`, by real path, and clears every file in `old`
    /// that it leaves out.
    fn publish(
        &self,
        old: &BTreeSet<PathBuf>,
        diagnostics: &BTreeMap<PathBuf, Vec<lsp_types::Diagnostic>>,
    ) -> Result<(), Failure> {
        let cleared = old
            .iter()
            .filter(|path| !diagnostics.contains_key(*path))
            .map(|path| (path, Vec::new()));
        let sent = diagnostics.iter().map(|(path, d)| (path, d.clone()));
        for (path, diagnostics) in cleared.chain(sent) {
            let Some(uri) = uri_of(path) else {
                continue;
            };
            let params = PublishDiagnosticsParams {
                uri,
                diagnostics,
                version: None,
            };
            let notification = Notification::new(PublishDiagnostics::METHOD.to_string(), params);
            self.connection.sender.send(notification.into())?;
        }
        Ok(())
    }

    /// Where the name at `position` in the file at `uri` is defined, if it
    /// names a definition, checking its home first if it changed.
    fn definition(
        &mut self,
        uri: &Uri,
        position: Position,
    ) -> Result<Option<GotoDefinitionResponse>, Failure> {
        let Some(path) = path_of(uri) else {
            return Ok(None);
        };
        let (key, _) = home_of(&path);
        self.check(&key)?;
        let Some(found) = self.homes.get(&key).and_then(|h| h.found.as_ref()) else {
            return Ok(None);
        };
        let here = found.entries.iter().find_map(|entry| match &entry.outcome {
            Outcome::Checked { file, links, .. } if found.files[*file].real == path => {
                Some((*file, links))
            }
            _ => None,
        });
        let Some((file, links)) = here else {
            return Ok(None);
        };
        let text = &found.files[file].text;
        let offset = offset(text, position);
        let Some(link) = links
            .iter()
            .find(|l| l.span.start <= offset && offset <= l.span.end)
        else {
            return Ok(None);
        };
        let target = &found.files[link.source];
        let Some(target_uri) = uri_of(&target.real) else {
            return Ok(None);
        };
        let target_range = range(&target.text, &link.target);
        let response = if self.links {
            GotoDefinitionResponse::Link(Vec::from([LocationLink {
                origin_selection_range: Some(range(text, &link.span)),
                target_uri,
                target_range,
                target_selection_range: target_range,
            }]))
        } else {
            GotoDefinitionResponse::Scalar(Location {
                uri: target_uri,
                range: target_range,
            })
        };
        Ok(Some(response))
    }
}

/// Each file `found` reports on, by real path, with its diagnostics in
/// LSP's form. A file that could not be read is left out.
fn reported(found: &Found) -> BTreeMap<PathBuf, Vec<lsp_types::Diagnostic>> {
    found
        .entries
        .iter()
        .filter_map(|entry| match &entry.outcome {
            Outcome::Checked {
                file, diagnostics, ..
            } => {
                let text = &found.files[*file].text;
                let converted = diagnostics
                    .iter()
                    .map(|d| diagnostic(found, text, d))
                    .collect();
                Some((found.files[*file].real.clone(), converted))
            }
            Outcome::Unreadable(_) => None,
        })
        .collect()
}

/// `d`, a diagnostic in `text`, in LSP's form. Its label, which `entail
/// check` prints at the span, follows the message on a line of its own.
fn diagnostic(found: &Found, text: &str, d: &Diagnostic) -> lsp_types::Diagnostic {
    let related = d
        .related
        .iter()
        .filter_map(|r| {
            let file = &found.files[r.source];
            let uri = uri_of(&file.real)?;
            let range = range(&file.text, &r.span);
            Some(DiagnosticRelatedInformation {
                location: Location { uri, range },
                message: r.label.clone(),
            })
        })
        .collect();
    lsp_types::Diagnostic {
        range: range(text, &d.span),
        severity: Some(DiagnosticSeverity::ERROR),
        source: Some("entail".to_string()),
        message: format!("{}\n{}", d.message, d.label),
        related_information: Some(related),
        ..lsp_types::Diagnostic::default()
    }
}

/// The home of the file at `path`: the `entail.toml` of its project and
/// `true`, or, in no project, the file itself and `false`.
fn home_of(path: &Path) -> (PathBuf, bool) {
    let folder = path.parent().unwrap_or(path);
    match config::find(folder) {
        Some(toml) => (toml, true),
        None => (path.to_path_buf(), false),
    }
}

/// The real path of the file at `uri`, or its path as written if it is not
/// on disk, or `None` if `uri` names no file.
fn path_of(uri: &Uri) -> Option<PathBuf> {
    let path = url::Url::parse(uri.as_str()).ok()?.to_file_path().ok()?;
    Some(path.canonicalize().unwrap_or(path))
}

/// The URI of the file at `path`, which must be absolute.
fn uri_of(path: &Path) -> Option<Uri> {
    let url = url::Url::from_file_path(path).ok()?;
    Uri::from_str(url.as_str()).ok()
}

/// `span` in `text` as an LSP range.
fn range(text: &str, span: &Span) -> Range {
    Range {
        start: position(text, span.start),
        end: position(text, span.end),
    }
}

/// Byte `offset` in `text` as an LSP position: the line, counted from 0,
/// and the UTF-16 code units before it on that line.
fn position(text: &str, offset: usize) -> Position {
    let before = &text[..offset];
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let line = before.matches('\n').count();
    let character = before[line_start..].encode_utf16().count();
    // A file of over four billion lines or characters cannot be shown.
    Position {
        line: u32::try_from(line).unwrap_or(u32::MAX),
        character: u32::try_from(character).unwrap_or(u32::MAX),
    }
}

/// The byte offset in `text` of LSP's `position`. A position past the end
/// of its line is the line's end, and one past the last line is the end of
/// `text`, as LSP asks; one inside a character is that character's start.
fn offset(text: &str, position: Position) -> usize {
    let mut line_start = 0;
    for _ in 0..position.line {
        match text[line_start..].find('\n') {
            Some(i) => line_start += i + 1,
            None => return text.len(),
        }
    }
    let line = text[line_start..].split('\n').next().unwrap_or_default();
    let mut units = 0;
    for (i, c) in line.char_indices() {
        units += c.len_utf16();
        if units > position.character as usize {
            return line_start + i;
        }
    }
    line_start + line.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::tree;
    use lsp_server::RequestId;
    use lsp_types::notification::{DidCloseTextDocument, Exit, Initialized};
    use lsp_types::request::{Initialize, Shutdown};
    use serde_json::{Value, json};
    use std::thread::JoinHandle;
    use std::time::Duration;

    #[test]
    fn positions_count_utf16_units_from_line_starts() {
        // `é` is two bytes and one unit, `😀` four bytes and two units.
        let text = "é😀a\nb";
        let at = |line, character| Position { line, character };
        assert_eq!(position(text, 6), at(0, 3));
        assert_eq!(position(text, 8), at(1, 0));
        assert_eq!(offset(text, at(0, 3)), 6);
        assert_eq!(offset(text, at(0, 1)), 2);
        // Inside `😀`, its start; past the line's end, the end.
        assert_eq!(offset(text, at(0, 2)), 2);
        assert_eq!(offset(text, at(0, 9)), 7);
        assert_eq!(offset(text, at(1, 0)), 8);
        assert_eq!(offset(text, at(1, 1)), 9);
        assert_eq!(offset(text, at(5, 0)), text.len());
    }

    /// A client talking to a server on its own thread.
    struct Client {
        connection: Connection,
        server: JoinHandle<()>,
        next: i32,
        /// Diagnostics received while waiting for others, oldest first.
        published: Vec<PublishDiagnosticsParams>,
    }

    impl Client {
        /// Starts a server and initializes it, saying whether the client
        /// takes `LocationLink`s.
        fn start(links: bool) -> Client {
            let (server, connection) = Connection::memory();
            let server = std::thread::spawn(move || serve(&server).unwrap());
            let mut client = Client {
                connection,
                server,
                next: 0,
                published: Vec::new(),
            };
            let capabilities = json!({
                "textDocument": {"definition": {"linkSupport": links}}
            });
            let initialized =
                client.request(Initialize::METHOD, json!({"capabilities": capabilities}));
            // Full text on every change, which is all the server reads.
            assert_eq!(
                initialized["capabilities"],
                json!({"textDocumentSync": 1, "definitionProvider": true})
            );
            client.notify(Initialized::METHOD, json!({}));
            client
        }

        fn notify(&self, method: &str, params: Value) {
            let notification = Notification::new(method.to_string(), params);
            self.connection.sender.send(notification.into()).unwrap();
        }

        /// Sends a request and returns its result, skipping notifications.
        fn request(&mut self, method: &str, params: Value) -> Value {
            self.next += 1;
            let id = RequestId::from(self.next);
            let request = Request::new(id.clone(), method.to_string(), params);
            self.connection.sender.send(request.into()).unwrap();
            loop {
                if let Message::Response(response) = self.receive()
                    && response.id == id
                {
                    return response.response_result.unwrap();
                }
            }
        }

        fn receive(&self) -> Message {
            let wait = Duration::from_secs(20);
            self.connection.receiver.recv_timeout(wait).unwrap()
        }

        /// The next diagnostics published for `uri`.
        fn published(&mut self, uri: &Uri) -> Vec<lsp_types::Diagnostic> {
            loop {
                if let Some(i) = self.published.iter().position(|p| &p.uri == uri) {
                    return self.published.remove(i).diagnostics;
                }
                if let Message::Notification(n) = self.receive()
                    && n.method == PublishDiagnostics::METHOD
                {
                    self.published
                        .push(serde_json::from_value(n.params).unwrap());
                }
            }
        }

        /// The next diagnostics published for `uri`, as each one's line,
        /// character, and first line of its message.
        fn diagnostics(&mut self, uri: &Uri) -> Vec<(u32, u32, String)> {
            self.published(uri)
                .iter()
                .map(|d| {
                    let message = d.message.lines().next().unwrap_or_default();
                    (
                        d.range.start.line,
                        d.range.start.character,
                        message.to_string(),
                    )
                })
                .collect()
        }

        fn open(&self, uri: &Uri, text: &str) {
            let document = json!({"uri": uri, "languageId": "entail", "version": 1, "text": text});
            self.notify(
                DidOpenTextDocument::METHOD,
                json!({"textDocument": document}),
            );
        }

        fn change(&self, uri: &Uri, text: &str) {
            let params = json!({
                "textDocument": {"uri": uri, "version": 2},
                "contentChanges": [{"text": text}]
            });
            self.notify(DidChangeTextDocument::METHOD, params);
        }

        fn definition(&mut self, uri: &Uri, line: u32, character: u32) -> Value {
            let params = json!({
                "textDocument": {"uri": uri},
                "position": {"line": line, "character": character}
            });
            self.request(GotoDefinition::METHOD, params)
        }

        fn stop(mut self) {
            self.request(Shutdown::METHOD, Value::Null);
            self.notify(Exit::METHOD, Value::Null);
            self.server.join().unwrap();
        }
    }

    const ONTOLOGY: &str = "class Door\nevent Knock\naction open-up\n";

    fn project(name: &str) -> (PathBuf, Uri, Uri) {
        let dir = tree(
            name,
            &[
                (
                    "entail.toml",
                    "[project]\nbase_iri = \"https://example.com/t#\"\n",
                ),
                ("ontology/doors.onto.entail", ONTOLOGY),
                (
                    "specs/d.spec.entail",
                    "import doors\nreq A { when Knock the Door shall open-up }\n",
                ),
            ],
        );
        let ontology = uri_of(&dir.join("ontology/doors.onto.entail")).unwrap();
        let spec = uri_of(&dir.join("specs/d.spec.entail")).unwrap();
        (dir, ontology, spec)
    }

    #[test]
    fn checks_the_editors_unsaved_text_and_clears_fixed_problems() {
        let (_dir, ontology, spec) = project("lsp-unsaved");
        let mut client = Client::start(true);
        // Unsaved: the disk's spec has no problem, the editor's has two,
        // one after a character that takes two UTF-16 units.
        client.open(
            &spec,
            "import doors\n// 😀\nreq A { when Bang the Door shall open-up }\nreq A { the Door shall open-up every 1 s }\n",
        );
        let published = client.published(&spec);
        let shown: Vec<_> = published
            .iter()
            .map(|d| (d.range.start.line, d.range.start.character))
            .collect();
        assert_eq!(shown, [(2, 13), (3, 4)]);
        assert_eq!(
            published[0].message,
            "`Bang` is not defined\nexpected an event"
        );
        // The whole of one, with the place it points to.
        assert_eq!(
            serde_json::to_value(&published[1]).unwrap(),
            json!({
                "range": {"start": {"line": 3, "character": 4}, "end": {"line": 3, "character": 5}},
                "severity": 1,
                "source": "entail",
                "message": "duplicate requirement ID `A`\nan earlier requirement already uses this ID",
                "relatedInformation": [{
                    "location": {
                        "uri": spec,
                        "range": {"start": {"line": 2, "character": 4}, "end": {"line": 2, "character": 5}}
                    },
                    "message": "first used here"
                }]
            })
        );
        // The rest of the project is reported on too.
        assert_eq!(client.diagnostics(&ontology), []);
        client.change(
            &spec,
            "import doors\nreq A { when Knock the Door shall open-up }\n",
        );
        assert_eq!(client.diagnostics(&spec), []);
        client.stop();
    }

    #[test]
    fn goes_from_a_name_to_its_definition() {
        let (_dir, ontology, spec) = project("lsp-definition");
        let mut client = Client::start(true);
        // Unsaved, with the requirement a line further down than on disk.
        client.open(
            &spec,
            "import doors\n\nreq A { when Knock the Door shall open-up }\n",
        );
        // Inside `open-up`, past its hyphen.
        let found = client.definition(&spec, 2, 39);
        let range = |line: u32, from: u32, to: u32| json!({"start": {"line": line, "character": from}, "end": {"line": line, "character": to}});
        assert_eq!(
            found,
            json!([{
                "originSelectionRange": range(2, 34, 41),
                "targetUri": ontology,
                "targetRange": range(2, 7, 14),
                "targetSelectionRange": range(2, 7, 14),
            }])
        );
        // At the end of `Knock`, and the module an import names.
        assert_eq!(
            found_range(&client.definition(&spec, 2, 18)),
            (json!(ontology), range(1, 6, 11))
        );
        assert_eq!(
            found_range(&client.definition(&spec, 0, 7)),
            (json!(ontology), range(0, 0, 0))
        );
        // Between names, and on a keyword, nothing.
        assert_eq!(client.definition(&spec, 2, 19), Value::Null);
        assert_eq!(client.definition(&spec, 2, 1), Value::Null);
        client.stop();
        // A client without link support gets a plain location.
        let mut client = Client::start(false);
        client.open(
            &spec,
            "import doors\nreq A { when Knock the Door shall open-up }\n",
        );
        assert_eq!(
            client.definition(&spec, 1, 23),
            json!({"uri": ontology, "range": range(0, 6, 10)})
        );
        client.stop();
    }

    /// The target of the one link in `found`.
    fn found_range(found: &Value) -> (Value, Value) {
        let link = &found[0];
        (link["targetUri"].clone(), link["targetRange"].clone())
    }

    #[test]
    fn a_file_in_no_project_is_cleared_when_it_closes() {
        let dir = tree("lsp-alone", &[("a.spec.entail", "")]);
        let spec = uri_of(&dir.join("a.spec.entail")).unwrap();
        let mut client = Client::start(true);
        client.open(&spec, "req A { the Door shall open-up every 1 s }\n");
        let found = client.diagnostics(&spec);
        assert_eq!(found[0].2, "`Door` is not defined");
        let params = json!({"textDocument": {"uri": spec}});
        client.notify(DidCloseTextDocument::METHOD, params);
        assert_eq!(client.diagnostics(&spec), []);
        client.stop();
    }
}
