//! `entail lsp`: a language server that shows `entail check`'s problems in
//! an editor as the author types, and goes from a name to its definition.
//!
//! It checks a file's whole project, as `entail check` with no files does,
//! or, for a file in no project, the file and what it imports, reading open
//! files from the editor's text rather than the disk. A change to an open
//! file rechecks the projects that hold it, once the editor has sent every
//! change it has queued; a change on disk, which the server asks the editor
//! to watch for, rechecks them all. Each file's problems are published by
//! its own project alone, and only when they change. An open file the
//! check skips says why. Positions count UTF-16 code units, which is what
//! LSP uses unless a client asks for another, and a line ends at `\n`,
//! `\r\n`, or a lone `\r`, as LSP says.

use std::collections::BTreeMap;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use entail_dsl::{Diagnostic, Span};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, RequestId, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidChangeWatchedFiles, DidCloseTextDocument, DidOpenTextDocument,
    LogMessage, Notification as _, PublishDiagnostics,
};
use lsp_types::request::{GotoDefinition, RegisterCapability, Request as _};
use lsp_types::{
    DiagnosticRelatedInformation, DiagnosticSeverity, DidChangeTextDocumentParams,
    DidChangeWatchedFilesRegistrationOptions, DidCloseTextDocumentParams,
    DidOpenTextDocumentParams, FileSystemWatcher, GlobPattern, GotoDefinitionParams,
    GotoDefinitionResponse, InitializeParams, Location, LocationLink, LogMessageParams,
    MessageType, OneOf, Position, PublishDiagnosticsParams, Range, Registration,
    RegistrationParams, ServerCapabilities, TextDocumentSyncCapability, TextDocumentSyncKind, Uri,
};
use serde::de::DeserializeOwned;

use crate::load::Open;
use crate::{Found, Outcome, config, gather};

/// What a failed server returns.
pub type Failure = Box<dyn Error + Send + Sync>;

/// Answers the client on `connection` until it asks the server to shut
/// down, or hangs up. Only a broken connection fails it: a message it
/// cannot read is answered with an error, or logged.
pub fn serve(connection: &Connection) -> Result<(), Failure> {
    let capabilities = ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        definition_provider: Some(OneOf::Left(true)),
        ..ServerCapabilities::default()
    };
    let params = connection.initialize(serde_json::to_value(capabilities)?)?;
    let client = serde_json::from_value::<InitializeParams>(params)
        .map(|p| p.capabilities)
        .unwrap_or_default();
    let links = client
        .text_document
        .and_then(|t| t.definition)
        .and_then(|d| d.link_support)
        .unwrap_or(false);
    let watch = client
        .workspace
        .and_then(|w| w.did_change_watched_files)
        .and_then(|d| d.dynamic_registration)
        .unwrap_or(false);
    if watch {
        connection.sender.send(watch_request().into())?;
    }
    let mut server = Server {
        connection,
        links,
        open: Open::new(),
        documents: BTreeMap::new(),
        homes: BTreeMap::new(),
        shown: BTreeMap::new(),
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
            // Only the answer to registering the watchers, which needs none.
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

/// Asks the client to report changes on disk to entail files and to
/// `entail.toml`, which the editor does not hold open.
fn watch_request() -> Request {
    let watcher = |glob: &str| FileSystemWatcher {
        glob_pattern: GlobPattern::String(glob.to_string()),
        kind: None,
    };
    let options = DidChangeWatchedFilesRegistrationOptions {
        watchers: Vec::from([watcher("**/*.entail"), watcher("**/entail.toml")]),
    };
    let registration = Registration {
        id: "entail-files".to_string(),
        method: DidChangeWatchedFiles::METHOD.to_string(),
        register_options: serde_json::to_value(options).ok(),
    };
    let params = RegistrationParams {
        registrations: Vec::from([registration]),
    };
    let id = RequestId::from("entail-watch".to_string());
    Request::new(id, RegisterCapability::METHOD.to_string(), params)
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
    /// Each file open in the editor, by real path.
    documents: BTreeMap<PathBuf, Document>,
    /// The home of each open file, by the path of its `entail.toml`, or of
    /// the file for one in no project. A home no open file has is dropped.
    homes: BTreeMap<PathBuf, Home>,
    /// The diagnostics last published for each file, by real path.
    shown: BTreeMap<PathBuf, Vec<lsp_types::Diagnostic>>,
}

/// A file open in the editor.
struct Document {
    /// The URI the editor opened it by, which may lead through a symlink,
    /// so its diagnostics go where the editor shows them.
    uri: Uri,
    /// The version of the editor's text, for its diagnostics.
    version: i32,
    /// Its home's key in [`Server::homes`].
    home: PathBuf,
}

/// A project, or a file in no project, that the server checks.
struct Home {
    /// Whether it is a project, rather than one file and what it imports.
    project: bool,
    /// What the last check found, or `None` until it is checked again.
    found: Option<Found>,
    /// The diagnostics of each file whose home this is, by real path, from
    /// the last check.
    diagnostics: BTreeMap<PathBuf, Vec<lsp_types::Diagnostic>>,
}

impl Home {
    /// A home that has not been checked yet.
    fn unchecked(project: bool) -> Home {
        Home {
            project,
            found: None,
            diagnostics: BTreeMap::new(),
        }
    }

    /// Whether the last check read the file at the real path `path`.
    fn reads(&self, path: &Path) -> bool {
        self.found
            .as_ref()
            .is_some_and(|f| f.files.iter().any(|file| file.real == path))
    }
}

/// The parameters of a message, as `T`, or why they are not.
fn params<T: DeserializeOwned>(value: serde_json::Value) -> Result<T, String> {
    serde_json::from_value(value).map_err(|e| e.to_string())
}

impl Server<'_> {
    /// Answers `request`: a definition, or an error for any other method or
    /// for parameters it cannot read.
    fn request(&mut self, request: Request) -> Result<(), Failure> {
        let id = request.id;
        if request.method != GotoDefinition::METHOD {
            let message = format!("entail lsp does not answer `{}`", request.method);
            let response = Response::new_err(id, ErrorCode::MethodNotFound as i32, message);
            self.connection.sender.send(response.into())?;
            return Ok(());
        }
        let response = match params::<GotoDefinitionParams>(request.params) {
            Ok(params) => {
                let at = params.text_document_position_params;
                let definition = self.definition(&at.text_document.uri, at.position)?;
                Response::new_ok(id, definition)
            }
            Err(problem) => Response::new_err(id, ErrorCode::InvalidParams as i32, problem),
        };
        self.connection.sender.send(response.into())?;
        Ok(())
    }

    /// Follows the files opened, changed, or closed in the editor, or
    /// changed on disk, in `notification`, logging one it cannot read.
    fn notification(&mut self, notification: Notification) -> Result<(), Failure> {
        let method = notification.method.as_str();
        let value = notification.params;
        let followed = match method {
            DidOpenTextDocument::METHOD => params(value).map(|p: DidOpenTextDocumentParams| {
                let document = p.text_document;
                self.edit(document.uri, document.version, document.text);
            }),
            DidChangeTextDocument::METHOD => {
                params(value).map(|p: DidChangeTextDocumentParams| {
                    // With full sync, the last change holds the whole text.
                    if let Some(change) = p.content_changes.into_iter().last() {
                        let document = p.text_document;
                        self.edit(document.uri, document.version, change.text);
                    }
                })
            }
            DidCloseTextDocument::METHOD => params(value).map(|p: DidCloseTextDocumentParams| {
                self.close(&p.text_document.uri);
            }),
            DidChangeWatchedFiles::METHOD => {
                self.files_changed();
                Ok(())
            }
            _ => Ok(()),
        };
        match followed {
            Ok(()) => Ok(()),
            Err(problem) => self.log(format!("entail lsp cannot read `{method}`: {problem}")),
        }
    }

    /// Takes `text` as the editor's text, at `version`, of the file at `uri`.
    fn edit(&mut self, uri: Uri, version: i32, text: String) {
        let Some(path) = path_of(&uri) else {
            return;
        };
        self.open.insert(path.clone(), text);
        let (home, project) = home_of(&path);
        self.homes
            .entry(home.clone())
            .or_insert_with(|| Home::unchecked(project));
        self.documents
            .insert(path.clone(), Document { uri, version, home });
        self.changed(&path);
        self.drop_homes();
    }

    /// Lets the file at `uri` be read from disk again.
    fn close(&mut self, uri: &Uri) {
        let Some(path) = path_of(uri) else {
            return;
        };
        self.open.remove(&path);
        self.documents.remove(&path);
        self.changed(&path);
        self.drop_homes();
    }

    /// Marks to be checked again each home that read the file at `path`,
    /// and its own home, whose check may now read it.
    fn changed(&mut self, path: &Path) {
        let (own, _) = home_of(path);
        for (key, home) in &mut self.homes {
            if *key == own || home.reads(path) {
                home.found = None;
            }
        }
    }

    /// Finds each open file's home again, since an `entail.toml` may have
    /// come or gone, and marks every home to be checked again.
    fn files_changed(&mut self) {
        for (path, document) in &mut self.documents {
            let (home, project) = home_of(path);
            self.homes
                .entry(home.clone())
                .or_insert_with(|| Home::unchecked(project));
            document.home = home;
        }
        for home in self.homes.values_mut() {
            home.found = None;
        }
        self.drop_homes();
    }

    /// Drops each home that no open file has. Its diagnostics are cleared
    /// at the next publish.
    fn drop_homes(&mut self) {
        let kept: Vec<&PathBuf> = self.documents.values().map(|d| &d.home).collect();
        self.homes.retain(|key, _| kept.contains(&key));
    }

    /// Sends `message` to the client's log.
    fn log(&self, message: String) -> Result<(), Failure> {
        let params = LogMessageParams {
            typ: MessageType::WARNING,
            message,
        };
        let notification = Notification::new(LogMessage::METHOD.to_string(), params);
        self.connection.sender.send(notification.into())?;
        Ok(())
    }

    /// Checks every home not checked since it changed, then publishes the
    /// diagnostics that differ from those last published.
    fn check_all(&mut self) -> Result<(), Failure> {
        let keys: Vec<PathBuf> = self.homes.keys().cloned().collect();
        for key in keys {
            self.check(&key)?;
        }
        self.publish()
    }

    /// Checks the home at `key` unless its last check still holds, keeping
    /// the diagnostics of each file whose home it is.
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
        let (found, diagnostics) = match gather(folder, &named, &self.open) {
            Ok(found) => {
                let diagnostics = self.reported(&found, key);
                (found, diagnostics)
            }
            // Such as an `entail.toml` gone, or a project with no files.
            Err(problem) => {
                let found = Found {
                    files: Vec::new(),
                    entries: Vec::new(),
                };
                let message = format!("entail cannot check this file's project: {problem}");
                (found, self.skipped(key, &message))
            }
        };
        for entry in &found.entries {
            if let Outcome::Unreadable(error) = &entry.outcome {
                self.log(format!("entail cannot read {}: {error}", entry.path))?;
            }
        }
        if let Some(home) = self.homes.get_mut(key) {
            home.found = Some(found);
            home.diagnostics = diagnostics;
        }
        Ok(())
    }

    /// The diagnostics of each file `found` reports on whose home is at
    /// `key`, and a notice for each open file of that home it did not read.
    fn reported(&self, found: &Found, key: &Path) -> BTreeMap<PathBuf, Vec<lsp_types::Diagnostic>> {
        let mut diagnostics = reported(found, key, &|path| self.uri(path));
        // Only `entail.toml` was read, because it has a problem.
        let broken = !found.files.is_empty() && found.files.iter().all(|f| f.real == key);
        // An open file of this home that the check did not read.
        for (path, document) in &self.documents {
            let read = found.files.iter().any(|file| file.real == *path);
            if document.home != key || read {
                continue;
            }
            let message = if broken {
                "entail checks this file once `entail.toml` is fixed".to_string()
            } else if !path.exists() {
                "entail checks only files on disk; save this file to check it".to_string()
            } else {
                "entail does not check this file, because `entail.toml` lists no folder \
                 that holds it under `[paths]`"
                    .to_string()
            };
            diagnostics.insert(path.clone(), Vec::from([notice(message)]));
        }
        diagnostics
    }

    /// A notice of `message` for each open file whose home is at `key`.
    fn skipped(&self, key: &Path, message: &str) -> BTreeMap<PathBuf, Vec<lsp_types::Diagnostic>> {
        self.documents
            .iter()
            .filter(|(_, d)| d.home == key)
            .map(|(path, _)| (path.clone(), Vec::from([notice(message.to_string())])))
            .collect()
    }

    /// Sends each file's diagnostics, by every home, unless they are what
    /// was last sent, and clears each file last sent some that no home
    /// reports on now.
    fn publish(&mut self) -> Result<(), Failure> {
        let mut wanted = BTreeMap::new();
        for home in self.homes.values() {
            wanted.extend(home.diagnostics.iter().map(|(p, d)| (p.clone(), d.clone())));
        }
        let mut changed = Vec::new();
        for (path, shown) in &self.shown {
            if !wanted.contains_key(path) && !shown.is_empty() {
                changed.push((path.clone(), Vec::new()));
            }
        }
        for (path, diagnostics) in &wanted {
            if self.shown.get(path) != Some(diagnostics) {
                changed.push((path.clone(), diagnostics.clone()));
            }
        }
        for (path, diagnostics) in changed {
            let Some(uri) = self.uri(&path) else {
                continue;
            };
            let document = self.documents.get(&path);
            let params = PublishDiagnosticsParams {
                uri,
                diagnostics,
                version: document.map(|d| d.version),
            };
            let notification = Notification::new(PublishDiagnostics::METHOD.to_string(), params);
            self.connection.sender.send(notification.into())?;
        }
        self.shown = wanted;
        Ok(())
    }

    /// The URI of the file at the real path `path`: the one the editor
    /// opened it by, if it is open.
    fn uri(&self, path: &Path) -> Option<Uri> {
        match self.documents.get(path) {
            Some(document) => Some(document.uri.clone()),
            None => uri_of(path),
        }
    }

    /// Where the name at `position` in the file at `uri` is defined, if it
    /// names a definition, checking first what changed.
    fn definition(
        &mut self,
        uri: &Uri,
        position: Position,
    ) -> Result<Option<GotoDefinitionResponse>, Failure> {
        self.check_all()?;
        let Some(path) = path_of(uri) else {
            return Ok(None);
        };
        let (key, _) = home_of(&path);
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
        let lines = Lines::of(&found.files[file].text);
        let offset = lines.offset(position);
        let Some(link) = links
            .iter()
            .find(|l| l.span.start <= offset && offset <= l.span.end)
        else {
            return Ok(None);
        };
        let target = &found.files[link.source];
        let Some(target_uri) = self.uri(&target.real) else {
            return Ok(None);
        };
        let target_range = Lines::of(&target.text).range(&link.target);
        let response = if self.links {
            GotoDefinitionResponse::Link(Vec::from([LocationLink {
                origin_selection_range: Some(lines.range(&link.span)),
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

/// A warning at the start of a file, for what keeps it from being checked.
fn notice(message: String) -> lsp_types::Diagnostic {
    lsp_types::Diagnostic {
        severity: Some(DiagnosticSeverity::WARNING),
        source: Some("entail".to_string()),
        message,
        ..lsp_types::Diagnostic::default()
    }
}

/// Each file `found` reports on whose home is at `key`, by real path, with
/// its diagnostics in LSP's form, naming files by `uri`. A file another
/// home owns is left to it, so two projects that share a module do not take
/// turns reporting it.
fn reported(
    found: &Found,
    key: &Path,
    uri: &dyn Fn(&Path) -> Option<Uri>,
) -> BTreeMap<PathBuf, Vec<lsp_types::Diagnostic>> {
    let lines: Vec<Lines> = found.files.iter().map(|f| Lines::of(&f.text)).collect();
    let mut projects: BTreeMap<&Path, Option<PathBuf>> = BTreeMap::new();
    let mut diagnostics = BTreeMap::new();
    for entry in &found.entries {
        let Outcome::Checked {
            file,
            diagnostics: d,
            ..
        } = &entry.outcome
        else {
            continue;
        };
        let real = &found.files[*file].real;
        // Every file of a folder is in one project, so one search serves.
        let folder = real.parent().unwrap_or(real);
        let project = projects
            .entry(folder)
            .or_insert_with(|| config::find(folder));
        // As `home_of` says: the project, or in none, the file itself.
        if project.as_deref().unwrap_or(real) != key {
            continue;
        }
        let converted = d
            .iter()
            .map(|d| diagnostic(found, &lines, *file, d, uri))
            .collect();
        diagnostics.insert(real.clone(), converted);
    }
    diagnostics
}

/// `d`, a diagnostic in `found`'s file `file`, in LSP's form, given each
/// file's lines and naming files by `uri`. Its label, which `entail check`
/// prints at the span, follows the message on a line of its own.
fn diagnostic(
    found: &Found,
    lines: &[Lines],
    file: usize,
    d: &Diagnostic,
    uri: &dyn Fn(&Path) -> Option<Uri>,
) -> lsp_types::Diagnostic {
    let related = d
        .related
        .iter()
        .filter_map(|r| {
            let uri = uri(&found.files[r.source].real)?;
            let range = lines[r.source].range(&r.span);
            Some(DiagnosticRelatedInformation {
                location: Location { uri, range },
                message: r.label.clone(),
            })
        })
        .collect();
    lsp_types::Diagnostic {
        range: lines[file].range(&d.span),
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

/// A text and where each of its lines starts, so a position converts in
/// time logarithmic in the lines. A line ends at `\n`, `\r\n`, or a lone
/// `\r`.
struct Lines<'a> {
    /// The text.
    text: &'a str,
    /// The byte offset of each line's start; the first is 0.
    starts: Vec<usize>,
}

impl<'a> Lines<'a> {
    /// Finds where each line of `text` starts.
    fn of(text: &'a str) -> Lines<'a> {
        let bytes = text.as_bytes();
        let mut starts = Vec::from([0]);
        for (i, &byte) in bytes.iter().enumerate() {
            let lone_cr = byte == b'\r' && bytes.get(i + 1) != Some(&b'\n');
            if byte == b'\n' || lone_cr {
                starts.push(i + 1);
            }
        }
        Lines { text, starts }
    }

    /// `span` as an LSP range.
    fn range(&self, span: &Span) -> Range {
        Range {
            start: self.position(span.start),
            end: self.position(span.end),
        }
    }

    /// Byte `offset` as an LSP position: the line, counted from 0, and the
    /// UTF-16 code units before it on that line.
    fn position(&self, offset: usize) -> Position {
        let line = self.starts.partition_point(|&s| s <= offset) - 1;
        let character = self.text[self.starts[line]..offset].encode_utf16().count();
        // A file of over four billion lines or characters cannot be shown.
        Position {
            line: u32::try_from(line).unwrap_or(u32::MAX),
            character: u32::try_from(character).unwrap_or(u32::MAX),
        }
    }

    /// The byte offset of LSP's `position`. A position past the end of its
    /// line is the line's end, before its line break, and one past the last
    /// line is the end of the text, as LSP asks; one inside a character is
    /// that character's start.
    fn offset(&self, position: Position) -> usize {
        let Some(&start) = self.starts.get(position.line as usize) else {
            return self.text.len();
        };
        let next = self.starts.get(position.line as usize + 1);
        let line = &self.text[start..next.copied().unwrap_or(self.text.len())];
        let line = line.strip_suffix('\n').unwrap_or(line);
        let line = line.strip_suffix('\r').unwrap_or(line);
        let mut units = 0;
        for (i, c) in line.char_indices() {
            units += c.len_utf16();
            if units > position.character as usize {
                return start + i;
            }
        }
        start + line.len()
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::tree;
    use lsp_server::ResponseError;
    use lsp_types::notification::{Exit, Initialized};
    use lsp_types::request::{Initialize, Shutdown};
    use serde_json::{Value, json};
    use std::thread::JoinHandle;
    use std::time::Duration;

    #[test]
    fn positions_count_utf16_units_from_line_starts() {
        // `é` is two bytes and one unit, `😀` four bytes and two units.
        let text = "é😀a\nb";
        let lines = Lines::of(text);
        let at = |line, character| Position { line, character };
        assert_eq!(lines.position(6), at(0, 3));
        assert_eq!(lines.position(8), at(1, 0));
        assert_eq!(lines.offset(at(0, 3)), 6);
        assert_eq!(lines.offset(at(0, 1)), 2);
        // Inside `😀`, its start; past the line's end, the end.
        assert_eq!(lines.offset(at(0, 2)), 2);
        assert_eq!(lines.offset(at(0, 9)), 7);
        assert_eq!(lines.offset(at(1, 0)), 8);
        assert_eq!(lines.offset(at(1, 1)), 9);
        assert_eq!(lines.offset(at(5, 0)), text.len());
    }

    #[test]
    fn a_line_ends_at_a_newline_a_crlf_or_a_lone_cr() {
        let text = "ab\r\ncd\ref\ngh";
        let lines = Lines::of(text);
        let at = |line, character| Position { line, character };
        assert_eq!(lines.position(4), at(1, 0));
        assert_eq!(lines.position(7), at(2, 0));
        assert_eq!(lines.position(11), at(3, 1));
        // Past the end of a line stops before its line break.
        assert_eq!(lines.offset(at(0, 9)), 2);
        assert_eq!(lines.offset(at(1, 9)), 6);
        assert_eq!(lines.offset(at(2, 9)), 9);
        assert_eq!(lines.offset(at(3, 1)), 11);
    }

    /// A client talking to a server on its own thread.
    struct Client {
        connection: Connection,
        server: JoinHandle<()>,
        next: i32,
        /// Diagnostics received while waiting for others, oldest first.
        published: Vec<PublishDiagnosticsParams>,
        /// Messages logged, oldest first.
        logged: Vec<String>,
        /// Requests the server sent, oldest first.
        asked: Vec<Request>,
    }

    impl Client {
        /// Starts a server and initializes it, saying whether the client
        /// takes `LocationLink`s and lets the server ask it to watch files.
        fn start(links: bool, watch: bool) -> Client {
            let (server, connection) = Connection::memory();
            let server = std::thread::spawn(move || serve(&server).unwrap());
            let mut client = Client {
                connection,
                server,
                next: 0,
                published: Vec::new(),
                logged: Vec::new(),
                asked: Vec::new(),
            };
            let capabilities = json!({
                "textDocument": {"definition": {"linkSupport": links}},
                "workspace": {"didChangeWatchedFiles": {"dynamicRegistration": watch}}
            });
            let initialized = client
                .ask(Initialize::METHOD, json!({"capabilities": capabilities}))
                .unwrap();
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

        /// Sends a request and returns its answer, keeping what else comes.
        fn ask(&mut self, method: &str, params: Value) -> Result<Value, ResponseError> {
            self.next += 1;
            let id = RequestId::from(self.next);
            let request = Request::new(id.clone(), method.to_string(), params);
            self.connection.sender.send(request.into()).unwrap();
            loop {
                if let Some(response) = self.receive()
                    && response.id == id
                {
                    return response.response_result;
                }
            }
        }

        /// The next message, keeping it unless it is a response.
        fn receive(&mut self) -> Option<Response> {
            let wait = Duration::from_secs(5);
            match self.connection.receiver.recv_timeout(wait).unwrap() {
                Message::Response(response) => return Some(response),
                Message::Request(request) => self.asked.push(request),
                Message::Notification(n) if n.method == PublishDiagnostics::METHOD => {
                    self.published
                        .push(serde_json::from_value(n.params).unwrap());
                }
                Message::Notification(n) if n.method == LogMessage::METHOD => {
                    let params: LogMessageParams = serde_json::from_value(n.params).unwrap();
                    self.logged.push(params.message);
                }
                Message::Notification(_) => {}
            }
            None
        }

        /// The next diagnostics published for `uri`.
        fn published(&mut self, uri: &Uri) -> PublishDiagnosticsParams {
            loop {
                if let Some(i) = self.published.iter().position(|p| &p.uri == uri) {
                    return self.published.remove(i);
                }
                self.receive();
            }
        }

        /// The next diagnostics published for `uri`, as each one's line,
        /// character, and first line of its message.
        fn diagnostics(&mut self, uri: &Uri) -> Vec<(u32, u32, String)> {
            self.published(uri)
                .diagnostics
                .iter()
                .map(|d| {
                    let message = d.message.lines().next().unwrap_or_default();
                    let start = d.range.start;
                    (start.line, start.character, message.to_string())
                })
                .collect()
        }

        /// How many times diagnostics were published for `uri` since last
        /// asked, once the server has handled everything sent before.
        fn republished(&mut self, uri: &Uri) -> usize {
            // The server checks what changed before it answers.
            let nowhere = uri_of(Path::new("/nowhere.spec.entail")).unwrap();
            self.definition(&nowhere, 0, 0);
            let count = self.published.iter().filter(|p| &p.uri == uri).count();
            self.published.retain(|p| &p.uri != uri);
            count
        }

        fn open(&self, uri: &Uri, text: &str) {
            let document = json!({"uri": uri, "languageId": "entail", "version": 1, "text": text});
            self.notify(
                DidOpenTextDocument::METHOD,
                json!({"textDocument": document}),
            );
        }

        fn change(&self, uri: &Uri, version: i32, text: &str) {
            let params = json!({
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": text}]
            });
            self.notify(DidChangeTextDocument::METHOD, params);
        }

        fn close(&self, uri: &Uri) {
            let params = json!({"textDocument": {"uri": uri}});
            self.notify(DidCloseTextDocument::METHOD, params);
        }

        /// Says that files changed on disk.
        fn files_changed(&self) {
            self.notify(DidChangeWatchedFiles::METHOD, json!({"changes": []}));
        }

        fn definition(&mut self, uri: &Uri, line: u32, character: u32) -> Value {
            let params = json!({
                "textDocument": {"uri": uri},
                "position": {"line": line, "character": character}
            });
            self.ask(GotoDefinition::METHOD, params).unwrap()
        }

        fn stop(mut self) {
            self.ask(Shutdown::METHOD, Value::Null).unwrap();
            self.notify(Exit::METHOD, Value::Null);
            self.server.join().unwrap();
        }
    }

    const TOML: &str = "[project]\nbase_iri = \"https://example.com/t#\"\n";
    const ONTOLOGY: &str = "object Door {\n  on knock()\n  open-up()\n}\n";
    const SPEC: &str =
        "import doors\nsubject Door\nrequirement A { when knock the Door shall open-up }\n";

    fn project(name: &str) -> (PathBuf, Uri, Uri) {
        let dir = tree(
            name,
            &[
                ("entail.toml", TOML),
                ("ontology/doors.onto.entail", ONTOLOGY),
                ("specs/d.spec.entail", SPEC),
            ],
        );
        let ontology = uri_of(&dir.join("ontology/doors.onto.entail")).unwrap();
        let spec = uri_of(&dir.join("specs/d.spec.entail")).unwrap();
        (dir, ontology, spec)
    }

    #[test]
    fn checks_the_editors_unsaved_text_and_publishes_only_changes() {
        let (_dir, ontology, spec) = project("lsp-unsaved");
        let mut client = Client::start(true, false);
        // Unsaved: the disk's spec has no problem, the editor's has two,
        // one after a character that takes two UTF-16 units.
        let broken = "import doors\nsubject Door\n// 😀\n\
                      requirement A { when bang the Door shall open-up }\n\
                      requirement A { the Door shall not open-up }\n";
        client.open(&spec, broken);
        let published = client.published(&spec);
        assert_eq!(published.version, Some(1));
        let published = published.diagnostics;
        let shown: Vec<_> = published.iter().map(|d| d.range.start).collect();
        let at = |line, character| Position { line, character };
        assert_eq!(shown, [at(3, 21), at(4, 12)]);
        assert_eq!(
            published[0].message,
            "`bang` is not an event of this file's subject\ndeclare it with `on bang()` in the \
             subject's block, or write `Owner.bang` for another object's event or action"
        );
        // The whole of one, with the place it points to.
        assert_eq!(
            serde_json::to_value(&published[1]).unwrap(),
            json!({
                "range": {"start": {"line": 4, "character": 12}, "end": {"line": 4, "character": 13}},
                "severity": 1,
                "source": "entail",
                "message": "duplicate requirement ID `A`\nan earlier requirement already uses this ID",
                "relatedInformation": [{
                    "location": {
                        "uri": spec,
                        "range": {"start": {"line": 3, "character": 12}, "end": {"line": 3, "character": 13}}
                    },
                    "message": "first used here"
                }]
            })
        );
        // The rest of the project is reported on too, once.
        assert_eq!(client.diagnostics(&ontology), []);
        // A change that leaves the problems as they were sends nothing.
        client.change(&spec, 2, &format!("{broken}// more\n"));
        assert_eq!(client.republished(&spec), 0);
        assert_eq!(client.republished(&ontology), 0);
        client.change(&spec, 3, SPEC);
        let fixed = client.published(&spec);
        assert_eq!((fixed.version, fixed.diagnostics), (Some(3), Vec::new()));
        client.stop();
    }

    #[test]
    fn goes_from_a_name_to_its_definition() {
        let (_dir, ontology, spec) = project("lsp-definition");
        let mut client = Client::start(true, false);
        // Unsaved, with the requirement a line further down than on disk.
        client.open(
            &spec,
            "import doors\nsubject Door\n\nrequirement A { when knock the Door shall open-up }\n",
        );
        // Inside `open-up`, past its hyphen.
        let found = client.definition(&spec, 3, 47);
        let range = |line: u32, from: u32, to: u32| json!({"start": {"line": line, "character": from}, "end": {"line": line, "character": to}});
        assert_eq!(
            found,
            json!([{
                "originSelectionRange": range(3, 42, 49),
                "targetUri": ontology,
                "targetRange": range(2, 2, 9),
                "targetSelectionRange": range(2, 2, 9),
            }])
        );
        // At the end of `knock`, the subject line, and the module an
        // import names.
        assert_eq!(
            found_range(&client.definition(&spec, 3, 26)),
            (json!(ontology), range(1, 5, 10))
        );
        assert_eq!(
            found_range(&client.definition(&spec, 1, 8)),
            (json!(ontology), range(0, 7, 11))
        );
        assert_eq!(
            found_range(&client.definition(&spec, 0, 7)),
            (json!(ontology), range(0, 0, 0))
        );
        // Between names, and on a keyword, nothing.
        assert_eq!(client.definition(&spec, 3, 27), Value::Null);
        assert_eq!(client.definition(&spec, 3, 1), Value::Null);
        client.stop();
        // A client without link support gets a plain location.
        let mut client = Client::start(false, false);
        client.open(&spec, SPEC);
        assert_eq!(
            client.definition(&spec, 2, 31),
            json!({"uri": ontology, "range": range(0, 7, 11)})
        );
        client.stop();
    }

    /// The target of the one link in `found`.
    fn found_range(found: &Value) -> (Value, Value) {
        let link = &found[0];
        (link["targetUri"].clone(), link["targetRange"].clone())
    }

    #[test]
    fn a_message_it_cannot_read_is_answered_or_logged() {
        let (_dir, _, spec) = project("lsp-malformed");
        let mut client = Client::start(true, false);
        let params = json!({"textDocument": {}, "position": {"line": 0, "character": 0}});
        let error = client.ask(GotoDefinition::METHOD, params).unwrap_err();
        assert_eq!(error.code, ErrorCode::InvalidParams as i32);
        assert!(error.message.contains("uri"), "{}", error.message);
        client.notify(DidOpenTextDocument::METHOD, json!({"textDocument": 5}));
        let error = client.ask("textDocument/hover", json!({})).unwrap_err();
        assert_eq!(error.code, ErrorCode::MethodNotFound as i32);
        assert_eq!(client.logged.len(), 1);
        assert!(client.logged[0].starts_with("entail lsp cannot read `textDocument/didOpen`"));
        // And it still serves.
        client.open(
            &spec,
            "import doors\nsubject Door\nrequirement A { when bang the Door shall open-up }\n",
        );
        assert_eq!(
            client.diagnostics(&spec)[0].2,
            "`bang` is not an event of this file's subject"
        );
        client.stop();
    }

    #[test]
    fn answers_by_the_uris_the_editor_opened() {
        let (dir, _, _) = project("lsp-symlink");
        let link = dir.with_file_name(format!("{}-link", dir.file_name().unwrap().display()));
        let _ = std::fs::remove_file(&link);
        std::os::unix::fs::symlink(&dir, &link).unwrap();
        let spec = uri_of(&link.join("specs/d.spec.entail")).unwrap();
        let ontology = uri_of(&link.join("ontology/doors.onto.entail")).unwrap();
        let real_ontology = uri_of(&dir.join("ontology/doors.onto.entail")).unwrap();
        let mut client = Client::start(true, false);
        client.open(
            &spec,
            "import doors\nsubject Door\nrequirement A { when bang the Door shall open-up }\n",
        );
        assert_eq!(
            client.diagnostics(&spec)[0].2,
            "`bang` is not an event of this file's subject"
        );
        // A file the editor has not opened has only its real path.
        let target = |found: Value| found[0]["targetUri"].clone();
        assert_eq!(
            target(client.definition(&spec, 2, 31)),
            json!(real_ontology)
        );
        client.open(&ontology, ONTOLOGY);
        assert_eq!(target(client.definition(&spec, 2, 31)), json!(ontology));
        client.stop();
    }

    #[test]
    fn a_change_on_disk_is_checked_when_the_editor_says_so() {
        let dir = tree(
            "lsp-disk",
            &[
                ("entail.toml", TOML),
                (
                    "ontology/doors.onto.entail",
                    "object Door {\n  open-up()\n}\n",
                ),
                ("specs/d.spec.entail", SPEC),
            ],
        );
        let spec = uri_of(&dir.join("specs/d.spec.entail")).unwrap();
        let mut client = Client::start(true, true);
        client.open(&spec, SPEC);
        assert_eq!(
            client.diagnostics(&spec)[0].2,
            "`knock` is not an event of this file's subject"
        );
        // The server, once started, asks to hear of changes to every file
        // it reads.
        let asked = client
            .asked
            .first()
            .map(|r| (r.method.clone(), r.params.clone()));
        let watchers = json!([{"globPattern": "**/*.entail"}, {"globPattern": "**/entail.toml"}]);
        let registered = json!({"registrations": [{
            "id": "entail-files",
            "method": "workspace/didChangeWatchedFiles",
            "registerOptions": {"watchers": watchers}
        }]});
        assert_eq!(
            asked,
            Some(("client/registerCapability".to_string(), registered))
        );
        std::fs::write(dir.join("ontology/doors.onto.entail"), ONTOLOGY).unwrap();
        client.files_changed();
        assert_eq!(client.diagnostics(&spec), []);
        client.stop();
    }

    #[test]
    fn a_file_moves_into_a_project_that_appears_above_it() {
        let dir = tree("lsp-moves", &[("lone.spec.entail", "")]);
        let lone = uri_of(&dir.join("lone.spec.entail")).unwrap();
        let mut client = Client::start(true, false);
        client.open(
            &lone,
            "subject Ghost\nrequirement A { the Ghost shall not go }\n",
        );
        assert_eq!(client.diagnostics(&lone)[0].2, "`Ghost` is not defined");
        std::fs::write(dir.join("entail.toml"), TOML).unwrap();
        std::fs::create_dir(dir.join("specs")).unwrap();
        std::fs::write(dir.join("specs/s.spec.entail"), "").unwrap();
        client.files_changed();
        // The project lists no folder that holds it, and that is all it
        // hears: the home it had in no project is gone.
        let skipped = "entail does not check this file, because `entail.toml` lists no \
                       folder that holds it under `[paths]`";
        assert_eq!(client.diagnostics(&lone), [(0, 0, skipped.to_string())]);
        assert_eq!(client.republished(&lone), 0);
        client.close(&lone);
        assert_eq!(client.diagnostics(&lone), []);
        client.stop();
    }

    #[test]
    fn a_module_two_projects_share_is_reported_by_its_own_home() {
        let toml = format!("{TOML}[paths]\nontology = [\"../shared\"]\n");
        let spec = "import m\nsubject T\nrequirement A { the T shall not go }\n";
        let dir = tree(
            "lsp-shared",
            &[
                ("a/entail.toml", &toml),
                ("a/specs/x.spec.entail", spec),
                ("b/entail.toml", &toml),
                ("b/specs/y.spec.entail", spec),
                ("shared/m.onto.entail", "object T { go() }\nobject T {}\n"),
            ],
        );
        let uri = |path: &str| uri_of(&dir.join(path)).unwrap();
        let (x, y, shared) = (
            uri("a/specs/x.spec.entail"),
            uri("b/specs/y.spec.entail"),
            uri("shared/m.onto.entail"),
        );
        let mut client = Client::start(true, false);
        client.open(&x, spec);
        client.open(&y, spec);
        assert_eq!(client.diagnostics(&x), []);
        assert_eq!(client.diagnostics(&y), []);
        assert_eq!(client.republished(&shared), 0);
        // Open, it is its own home, and reports once.
        client.open(&shared, "object T { go() }\nobject T {}\n");
        assert_eq!(
            client.diagnostics(&shared)[0].2,
            "`T` is already defined as an object"
        );
        assert_eq!(client.republished(&shared), 0);
        // A change to it rechecks the projects that import it.
        client.change(&shared, 2, "object T {}\n");
        let gone = "`go` is not an action of `T`";
        assert_eq!(client.diagnostics(&x)[0].2, gone);
        assert_eq!(client.diagnostics(&y)[0].2, gone);
        client.stop();
    }

    #[test]
    fn says_why_an_open_file_is_not_checked() {
        let (dir, _, _) = project("lsp-unsaved-new");
        let new = uri_of(&dir.join("specs/new.spec.entail")).unwrap();
        let mut client = Client::start(true, false);
        client.open(
            &new,
            "subject Ghost\nrequirement Z { the Ghost shall not go }\n",
        );
        let unsaved = "entail checks only files on disk; save this file to check it";
        let notice = &client.published(&new).diagnostics;
        let zero = json!({"line": 0, "character": 0});
        assert_eq!(
            serde_json::to_value(notice).unwrap(),
            json!([{
                "range": {"start": zero, "end": zero},
                "severity": 2,
                "source": "entail",
                "message": unsaved
            }])
        );
        // The rest of the project is checked as usual.
        let spec = uri_of(&dir.join("specs/d.spec.entail")).unwrap();
        assert_eq!(client.diagnostics(&spec), []);
        // A project that cannot be checked says so in each open file.
        std::fs::write(dir.join("entail.toml"), "[project]\n").unwrap();
        client.open(&spec, SPEC);
        let toml = uri_of(&dir.join("entail.toml")).unwrap();
        assert_eq!(client.diagnostics(&toml).len(), 1);
        let broken = "entail checks this file once `entail.toml` is fixed";
        assert_eq!(client.diagnostics(&spec), [(0, 0, broken.to_string())]);
        assert_eq!(client.diagnostics(&new), [(0, 0, broken.to_string())]);
        // Nor can one with no files at all.
        std::fs::write(dir.join("entail.toml"), TOML).unwrap();
        client.files_changed();
        assert_eq!(client.diagnostics(&spec), []);
        std::fs::create_dir(dir.join("e1")).unwrap();
        std::fs::create_dir(dir.join("e2")).unwrap();
        let empty = format!("{TOML}[paths]\nspecs = [\"e1\"]\nontology = [\"e2\"]\n");
        std::fs::write(dir.join("entail.toml"), empty).unwrap();
        client.files_changed();
        let gone = client.diagnostics(&spec);
        assert!(
            gone[0]
                .2
                .starts_with("entail cannot check this file's project: there are no"),
            "{gone:?}"
        );
        client.stop();
    }

    #[test]
    fn a_change_rechecks_only_the_projects_that_read_the_file() {
        let (_p, _, p) = project("lsp-only-p");
        let (q_dir, _, q) = project("lsp-only-q");
        let mut client = Client::start(true, false);
        client.open(&p, SPEC);
        client.open(&q, SPEC);
        assert_eq!(client.diagnostics(&p), []);
        assert_eq!(client.diagnostics(&q), []);
        // Unknown to the server, so only a recheck of `q` would see it.
        std::fs::write(q_dir.join("ontology/doors.onto.entail"), "object Door {}\n").unwrap();
        client.change(
            &p,
            2,
            "import doors\nsubject Door\nrequirement B { when knock the Door shall open-up }\n",
        );
        assert_eq!(client.republished(&q), 0);
        client.stop();
    }

    #[test]
    fn a_file_in_no_project_is_cleared_when_it_closes() {
        // On disk too, so a check after closing would find the problem.
        let text = "subject Door\nrequirement A { the Door shall not open-up }\n";
        let dir = tree("lsp-alone", &[("a.spec.entail", text)]);
        let spec = uri_of(&dir.join("a.spec.entail")).unwrap();
        let mut client = Client::start(true, false);
        client.open(&spec, text);
        let found = client.diagnostics(&spec);
        assert_eq!(found[0].2, "`Door` is not defined");
        client.close(&spec);
        assert_eq!(client.diagnostics(&spec), []);
        client.stop();
    }
}
