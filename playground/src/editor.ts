// The playground: one CodeMirror view over the files of an example
// project. The whole project is checked after each edit, as in the docs'
// online editor, and verified only when the reader asks. Check's problems
// and verify's findings show in the editor and in lists below it; links
// from the checker give go-to-definition. While the diagrams are open, each
// clean check draws them again, and the possible moves are drawn only when
// the reader asks, since they need z3. Readers add, rename, and delete
// files, so each example is its built-in files plus the reader's changes,
// kept per example as one record, in memory and in localStorage.

import { type ChangeSet, EditorState, Prec, StateEffect } from '@codemirror/state';
import {
	Decoration,
	type DecorationSet,
	drawSelection,
	EditorView,
	highlightActiveLine,
	keymap,
	lineNumbers,
	ViewPlugin,
	type ViewUpdate,
} from '@codemirror/view';
import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands';
import { type Diagnostic, lintGutter, setDiagnostics } from '@codemirror/lint';
import type { HighlighterCore } from 'shiki/core';
import { check, type Checked, type File } from './checker';
import { type Diagram, type Drawing, draw, render } from './diagrams';
import { type Chosen, chosen, dropped, fits, projectLimit, read, save, zip } from './transfer';
import { Cancelled, drawMoves, type Finding, type Related, type Report, type Run, unavailable, verify } from './verifier';

interface Example {
	name: string;
	title: string;
	about: string;
	files: File[];
}

/** What a diagnostic or a finding shows in a tooltip. */
interface Shown {
	from: number;
	to: number;
	message: string;
	label: string;
	notes: string[];
	related: Related[];
}

const SETTINGS = 'entail.toml';
const data = JSON.parse(document.getElementById('playground-data')!.textContent!);
const examples: Example[] = data.examples;

const element = <T extends HTMLElement>(id: string) => document.getElementById(id) as T;
const picker = element<HTMLSelectElement>('example');
const about = element('about');
const reset = element<HTMLButtonElement>('reset');
const fileList = element('files');
const settingsNote = element('settings-note');
const checkStatus = element('check-status');
const problemList = element('problems');
const verifyButton = element<HTMLButtonElement>('verify');
const cancelButton = element<HTMLButtonElement>('cancel');
const slotsPicker = element<HTMLSelectElement>('slots');
const timeoutPicker = element<HTMLSelectElement>('timeout');
const verifyPanel = element('verify-panel');
const verifyStatus = element('verify-status');
const verifyDetail = element('verify-detail');
const productList = element('products');
const findingList = element('findings');
const diagramBox = element<HTMLDetailsElement>('diagrams');
const diagramPicker = element<HTMLSelectElement>('diagram');
const movesButton = element<HTMLButtonElement>('moves');
const download = element<HTMLAnchorElement>('download');
const diagramStatus = element('diagram-status');
const diagramView = element('diagram-view');
const unsaved = element('unsaved');
const keptNote = element('kept');
const newFileButton = element<HTMLButtonElement>('new-file');
const filePath = element('file-path');
const renameButton = element<HTMLButtonElement>('rename');
const deleteButton = element<HTMLButtonElement>('delete');
const fileDialog = element<HTMLDialogElement>('file-dialog');
const fileForm = element<HTMLFormElement>('file-form');
const fileTitle = element('file-title');
const fileKind = element<HTMLSelectElement>('file-kind');
const filePrefix = element('file-prefix');
const fileName = element<HTMLInputElement>('file-name');
const fileSuffix = element('file-suffix');
const fileError = element('file-error');
const fileOk = element<HTMLButtonElement>('file-ok');
const sidebar = element('sidebar');
const uploadFilesButton = element<HTMLButtonElement>('upload-files');
const uploadFolderButton = element<HTMLButtonElement>('upload-folder');
const filesInput = element<HTMLInputElement>('files-input');
const folderInput = element<HTMLInputElement>('folder-input');
const downloadProject = element<HTMLButtonElement>('download-project');
const downloadFile = element<HTMLButtonElement>('download-file');
const transferStatus = element('transfer-status');

let example = examples[0];
/** The project's files now, sorted, as the build sorts an example's. */
let paths: string[] = [];
/** Each file's editor state, kept while another file is open. */
let states = new Map<string, EditorState>();
let current = '';
/** The last check's results, by path. */
let results = new Map<string, Checked>();
/** Edits since the page loaded, and how many the last check saw. */
let edits = 0;
let checkedEdits = -1;
let checks = 0;
let pending: number | undefined;

/** The last verify's findings, by path, moved along with each edit since. */
let findings = new Map<string, Finding[]>();
/** The last verify's report, and how many edits it saw. */
let report: Report | undefined;
let verifiedEdits = -1;
/** The verify running now, and the edits to each file since its snapshot. */
let running: Run | undefined;
let since: Map<string, ChangeSet> | undefined;
const blocked = unavailable();

/** The diagrams drawn last, and how many edits they saw. */
let diagrams: Diagram[] = [];
let drawnEdits = -1;
/** The last moves drawn, and how many edits they saw. */
let moves: Diagram[] = [];
let movesEdits = -1;
/** The drawing of the moves running now, which uses z3 as verify does. */
let moving: Run<Drawing> | undefined;
/** Counts drawings and renders, so only the latest one shows. */
let draws = 0;
let renders = 0;

// Colours from the editors' TextMate grammar, through Shiki, as the docs'
// code blocks have them.
let highlighter: HighlighterCore | undefined;
const highlighterReady = StateEffect.define<null>();

function colours(text: string, lang: string): DecorationSet {
	if (!highlighter) return Decoration.none;
	const { tokens } = highlighter.codeToTokens(text, {
		lang,
		themes: { light: 'night-owl-light', dark: 'night-owl' },
		defaultColor: false,
	});
	const marks = [];
	for (const token of tokens.flat()) {
		const style = token.htmlStyle;
		if (!style || token.content.length === 0) continue;
		const css = Object.entries(style)
			.map(([key, value]) => `${key}:${value}`)
			.join(';');
		const mark = Decoration.mark({ attributes: { style: css } });
		marks.push(mark.range(token.offset, token.offset + token.content.length));
	}
	return Decoration.set(marks, true);
}

function highlighting(lang: string) {
	return ViewPlugin.fromClass(
		class {
			decorations: DecorationSet;
			constructor(view: EditorView) {
				this.decorations = colours(view.state.doc.toString(), lang);
			}
			update(update: ViewUpdate) {
				const ready = update.transactions.some((t) => t.effects.some((e) => e.is(highlighterReady)));
				if (update.docChanged || ready) {
					this.decorations = colours(update.state.doc.toString(), lang);
				}
			}
		},
		{ decorations: (plugin) => plugin.decorations },
	);
}

// Shiki's Night Owl themes colour each token through a variable per
// scheme, so the editor picks the one the page shows.
const theme = EditorView.theme({
	'&': {
		height: '100%',
		color: 'var(--fg)',
		backgroundColor: 'var(--bg)',
		fontSize: '0.875rem',
	},
	'&.cm-focused': { outline: 'none' },
	'.cm-scroller': { fontFamily: 'var(--mono)', lineHeight: '1.6' },
	'.cm-content': { caretColor: 'var(--fg)' },
	'.cm-gutters': { backgroundColor: 'var(--bg)', color: 'var(--muted)', border: 'none' },
	'.cm-activeLine, .cm-activeLineGutter': { backgroundColor: 'var(--panel)' },
	'&.cm-focused .cm-selectionBackground, .cm-selectionBackground': {
		backgroundColor: 'color-mix(in srgb, var(--accent) 25%, transparent)',
	},
	'.cm-tooltip': {
		backgroundColor: 'var(--panel)',
		color: 'var(--fg)',
		border: '1px solid var(--border)',
		maxWidth: '36rem',
	},
	'.cm-diagnostic-error': { borderLeftColor: 'var(--error)' },
	'.cm-diagnostic-warning': { borderLeftColor: 'var(--warning)' },
});
const schemes = EditorView.baseTheme({
	'.cm-content span[style]': { color: 'var(--shiki-dark)' },
	'@media (prefers-color-scheme: light)': {
		'.cm-content span[style]': { color: 'var(--shiki-light)' },
	},
});

/** The text of `path` as it stands now. */
function textOf(path: string): string {
	const state = path === current ? view.state : states.get(path);
	return state ? state.doc.toString() : '';
}

/**
 * The line and column of UTF-16 offset `at` in `text`, both from 1, with
 * the column in characters, as `entail check` counts them.
 */
function place(text: string, at: number): string {
	const before = text.slice(0, at);
	const line = before.split('\n').length;
	const column = [...before.slice(before.lastIndexOf('\n') + 1)].length + 1;
	return `${line}:${column}`;
}

/** Goes to the definition the name at `pos` in the open file names. */
function goTo(pos: number): boolean {
	// Links are offsets into the text the last check saw.
	if (checkedEdits !== edits) return false;
	const link = results.get(current)?.links.find((l) => l.from <= pos && pos <= l.to);
	if (!link) return false;
	open(link.path, link.target, link.target);
	return true;
}

const definitionKeys = keymap.of([{ key: 'F12', run: (v) => goTo(v.state.selection.main.head) }]);

// Ahead of the default keymap, which binds Mod-Enter to a new line.
const verifyKeys = Prec.highest(
	keymap.of([
		{
			key: 'Mod-Enter',
			run: () => {
				startVerify();
				return true;
			},
		},
	]),
);

const definitionClicks = EditorView.domEventHandlers({
	mousedown(event, v) {
		if (!(event.metaKey || event.ctrlKey)) return false;
		const pos = v.posAtCoords(event);
		if (pos === null || !goTo(pos)) return false;
		event.preventDefault();
		return true;
	},
});

/** `change`, at `from` to `to`, moved through `changes`. */
function moved<T extends { from: number; to: number }>(item: T, changes: ChangeSet): T {
	const from = changes.mapPos(item.from, 1);
	return { ...item, from, to: Math.max(from, changes.mapPos(item.to, -1)) };
}

/**
 * `finding`, in `path`, with its own place and each related place moved
 * through the edits to their files that `changes` gives.
 */
function follow(finding: Finding, path: string, changes: (file: string) => ChangeSet | undefined): Finding {
	const own = changes(path);
	const related = finding.related.map((r) => {
		const theirs = changes(r.path);
		return theirs ? moved(r, theirs) : r;
	});
	return { ...(own ? moved(finding, own) : finding), related };
}

const changes = EditorView.updateListener.of((update) => {
	if (!update.docChanged) return;
	edits += 1;
	const path = current;
	const edit = (file: string) => (file === path ? update.changes : undefined);
	findings = new Map([...findings].map(([file, found]) => [file, found.map((f) => follow(f, file, edit))]));
	// A run in progress shows no list; its findings arrive moved.
	if (report && !running) renderFindings();
	if (since) {
		const before = since.get(path);
		since.set(path, before ? before.compose(update.changes) : update.changes);
	}
	persist();
	renderVerify();
	schedule();
});

function makeState(path: string, text: string): EditorState {
	const settings = path === SETTINGS;
	return EditorState.create({
		doc: text,
		extensions: [
			lineNumbers(),
			history(),
			drawSelection(),
			highlightActiveLine(),
			lintGutter(),
			definitionKeys,
			verifyKeys,
			keymap.of([indentWithTab, ...defaultKeymap, ...historyKeymap]),
			EditorView.lineWrapping,
			highlighting(settings ? 'toml' : 'entail'),
			definitionClicks,
			changes,
			theme,
			schemes,
		],
	});
}

const view = new EditorView({ parent: element('code') });

/** Where an example's files are stored while they differ from its own. */
const key = (name: string) => `entail-playground:${name}`;

/**
 * Each changed example's files, by name, for as long as the page is open,
 * so changes survive a switch of example even when localStorage is off or
 * full.
 */
const kept = new Map<string, File[]>();

/** `value` as a file list, if it is one. */
function asFiles(value: unknown): File[] | undefined {
	if (!Array.isArray(value)) return undefined;
	const files = value.filter(
		(f): f is File => typeof f?.path === 'string' && typeof f?.text === 'string',
	);
	return files.length === value.length ? files : undefined;
}

/**
 * The files stored for `of`, if any. Before files could be added, each
 * edited file had a key of its own, `entail-playground:<example>:<path>`;
 * those become one record the first time the example is read.
 */
function stored(of: Example): File[] | undefined {
	if (kept.has(of.name)) return kept.get(of.name);
	try {
		const record = localStorage.getItem(key(of.name));
		if (record !== null) return asFiles(JSON.parse(record)?.files);
		const old = of.files.map(({ path }) => `${key(of.name)}:${path}`);
		if (old.every((k) => localStorage.getItem(k) === null)) return undefined;
		const files = of.files.map(({ path, text }, i) => ({ path, text: localStorage.getItem(old[i]) ?? text }));
		localStorage.setItem(key(of.name), JSON.stringify({ files }));
		for (const k of old) localStorage.removeItem(k);
		return files;
	} catch {
		// Storage is off, full, or holds something else under the key.
		return undefined;
	}
}

/** The project's files as they stand now. */
const currentFiles = (): File[] => paths.map((path) => ({ path, text: textOf(path) }));

/** Whether the files are the example's own, unchanged. */
function pristine(files: File[]): boolean {
	return (
		files.length === example.files.length &&
		files.every((f, i) => f.path === example.files[i].path && f.text === example.files[i].text)
	);
}

/** Keeps the project's files, or forgets them once they are the example's own again. */
function persist() {
	const files = currentFiles();
	const same = pristine(files);
	if (same) kept.delete(example.name);
	else kept.set(example.name, files);
	try {
		if (same) localStorage.removeItem(key(example.name));
		else localStorage.setItem(key(example.name), JSON.stringify({ files }));
		unsaved.hidden = true;
	} catch {
		// Storage is off, as in some private windows, or full.
		unsaved.hidden = false;
	}
	keptNote.hidden = !unsaved.hidden;
}

/** Whether `path` is new or differs from the example's own file. */
function edited(path: string): boolean {
	return textOf(path) !== example.files.find((f) => f.path === path)?.text;
}

/** Whether the files changed since the verify that found `findings`. */
const stale = () => report !== undefined && verifiedEdits !== edits;

/** The open file's problems and findings, in CodeMirror's form. */
function diagnostics(path: string): Diagnostic[] {
	const length = textOf(path).length;
	const clamp = (n: number) => Math.min(n, length);
	const problems: Diagnostic[] = (results.get(path)?.diagnostics ?? []).map((problem) => ({
		from: clamp(problem.from),
		to: clamp(problem.to),
		severity: 'error',
		message: problem.message,
		renderMessage: () => explain({ ...problem, notes: [] }),
	}));
	const old = stale();
	const found: Diagnostic[] = (findings.get(path) ?? []).map((finding) => ({
		from: clamp(finding.from),
		to: clamp(finding.to),
		severity: finding.severity,
		message: finding.message,
		markClass: old ? 'cm-stale' : undefined,
		renderMessage: () => explain(finding, old),
	}));
	return [...problems, ...found];
}

/** `text` as nodes, with each name in backticks shown as code. */
function inline(text: string): Node[] {
	return text.split('`').map((part, i) => {
		if (i % 2 === 0) return document.createTextNode(part);
		const code = document.createElement('code');
		code.textContent = part;
		return code;
	});
}

/** A problem's message, its label, its notes, and the places that explain it. */
function explain(shown: Shown, old = false): HTMLElement {
	const box = document.createElement('div');
	box.className = 'entail-problem';
	const message = document.createElement('strong');
	message.append(...inline(shown.message));
	const label = document.createElement('span');
	label.className = 'label';
	label.append(...inline(shown.label));
	box.append(message, label);
	if (shown.notes.length > 0) box.append(notes(shown.notes));
	for (const related of shown.related) {
		const link = document.createElement('button');
		link.type = 'button';
		link.className = 'related';
		const at = place(textOf(related.path), related.from);
		link.textContent = `${related.path}:${at}: ${related.label}`;
		link.addEventListener('click', () => open(related.path, related.from, related.to));
		box.append(link);
	}
	if (old) {
		const note = document.createElement('span');
		note.className = 'label stale';
		note.textContent = 'From the last verify, before your edits. Verify again to update it.';
		box.append(note);
	}
	return box;
}

function notes(lines: string[]): HTMLElement {
	const list = document.createElement('ul');
	list.className = 'notes';
	list.append(
		...lines.map((line) => {
			const item = document.createElement('li');
			item.append(...inline(line));
			return item;
		}),
	);
	return list;
}

/** Shows the open file's problems and findings in the editor. */
function mark() {
	view.dispatch(setDiagnostics(view.state, diagnostics(current)));
}

/** Opens `path`, selecting `from` to `to` when given. */
function open(path: string, from?: number, to?: number) {
	if (path !== current) {
		if (current) states.set(current, view.state);
		current = path;
		view.setState(states.get(path)!);
		settingsNote.hidden = path !== SETTINGS;
		renderFiles();
	}
	mark();
	if (from !== undefined) {
		const length = view.state.doc.length;
		view.dispatch({
			selection: { anchor: Math.min(from, length), head: Math.min(to ?? from, length) },
			scrollIntoView: true,
		});
		view.focus();
	}
}

function renderFiles() {
	let folder = '';
	fileList.replaceChildren(
		...paths.flatMap((path) => {
			const slash = path.lastIndexOf('/');
			const heading = [];
			if (path.slice(0, slash + 1) !== folder) {
				folder = path.slice(0, slash + 1);
				const title = document.createElement('span');
				title.className = 'folder';
				title.textContent = folder;
				heading.push(title);
			}
			const button = document.createElement('button');
			button.type = 'button';
			button.title = path;
			button.setAttribute('aria-current', String(path === current));
			const name = document.createElement('span');
			name.textContent = path.slice(slash + 1);
			name.classList.toggle('edited', edited(path));
			button.append(name);
			const found = findings.get(path) ?? [];
			const errors =
				(results.get(path)?.diagnostics.length ?? 0) + found.filter((f) => f.severity === 'error').length;
			const count = errors || found.length;
			if (count > 0) {
				const badge = document.createElement('span');
				badge.className = errors > 0 ? 'count' : 'count warning';
				badge.textContent = String(count);
				const kind = errors > 0 ? 'error' : 'warning';
				badge.title = count === 1 ? `1 ${kind}` : `${count} ${kind}s`;
				button.append(badge);
			}
			button.addEventListener('click', () => {
				open(path);
				view.focus();
			});
			return [...heading, button];
		}),
	);
	reset.disabled = pristine(currentFiles());
	renderFileBar();
}

/** The open file's path, and the buttons that add, rename, and delete files. */
function renderFileBar() {
	filePath.textContent = current;
	renameButton.hidden = deleteButton.hidden = current === SETTINGS;
	const why = busy();
	newFileButton.title = why ?? 'Add an ontology or spec file to this project';
	renameButton.title = why ?? `Rename ${current}`;
	deleteButton.title = why ?? `Delete ${current}`;
	uploadFilesButton.title = why ?? 'Add .entail files, entail.toml, or a zip; or drop them, or a folder, on the file list';
	uploadFolderButton.title = why ?? 'Add a project folder, or any folder of .entail files';
	downloadFile.title = `Download ${current}`;
	const locked = [newFileButton, renameButton, deleteButton, uploadFilesButton, uploadFolderButton];
	for (const button of locked) button.disabled = why !== undefined;
}

/** A list item that opens `path` at `shown` when clicked. */
function item(path: string, shown: Shown, kind: 'error' | 'warning'): HTMLElement {
	const entry = document.createElement('li');
	const button = document.createElement('button');
	button.type = 'button';
	button.className = kind;
	const where = document.createElement('span');
	where.className = 'where';
	where.textContent = `${path}:${place(textOf(path), shown.from)}`;
	const message = document.createElement('span');
	message.append(...inline(shown.message));
	const label = document.createElement('span');
	label.className = 'label';
	label.append(...inline(shown.label));
	button.append(where, message, label);
	if (shown.notes.length > 0) button.append(notes(shown.notes));
	button.addEventListener('click', () => open(path, shown.from, shown.to));
	entry.append(button);
	return entry;
}

function renderProblems() {
	const all = [...results.values()].flatMap((file) =>
		file.diagnostics.map((problem) => ({ path: file.path, problem })),
	);
	const files = paths.length;
	checkStatus.textContent =
		all.length === 0
			? `Check: no problems in ${files} files`
			: all.length === 1
				? 'Check: 1 problem'
				: `Check: ${all.length} problems`;
	problemList.replaceChildren(
		...all.map(({ path, problem }) => item(path, { ...problem, notes: [] }, 'error')),
	);
	renderVerify();
}

/** Whether the last check saw the files as they are, and found nothing. */
function checkedClean(): boolean {
	return checkedEdits === edits && [...results.values()].every((f) => f.diagnostics.length === 0);
}

/** `n` of `thing`, as "1 error" or "3 errors". */
const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;

/** The verify button, and the panel's state, as things stand. */
function renderVerify() {
	renderDiagramBar();
	renderFileBar();
	cancelButton.hidden = !running;
	verifyButton.hidden = !!running;
	const why =
		blocked ??
		(checkedClean()
			? moving
				? 'Drawing the moves is using z3; wait for it to finish.'
				: undefined
			: 'Fix what check reports first: verify runs on a project that passes it.');
	verifyButton.disabled = !!running || why !== undefined;
	verifyButton.title = why ?? 'Verify this project (Ctrl-Enter or ⌘-Enter)';
	if (running) return;
	if (blocked) {
		verifyStatus.textContent = 'Verify cannot run in this browser.';
		verifyDetail.textContent = blocked;
		return;
	}
	verifyPanel.classList.toggle('stale', stale());
	if (!report) return;
	if (stale()) {
		verifyStatus.textContent = 'You edited the project after this verify. Verify again to update it.';
	}
}

/** Shows the results of a verify that took `seconds` and `queries`. */
function showReport(done: Report, seconds: number, queries: number) {
	productList.replaceChildren();
	findingList.replaceChildren();
	if (done.error) {
		report = undefined;
		findings = new Map();
		verifyStatus.textContent = 'Verify stopped.';
		verifyDetail.textContent = done.error;
		return;
	}
	report = done;
	const all = done.files.flatMap((f) => f.findings);
	const errors = all.filter((f) => f.severity === 'error').length;
	const warnings = all.length - errors;
	verifyStatus.textContent =
		all.length === 0
			? 'Verify: no conflicts, and every requirement can apply'
			: `Verify: ${[errors && count(errors, 'error'), warnings && count(warnings, 'warning')].filter(Boolean).join(' and ')}`;
	const kinds = done.slots.map(([kind, n]) => `${n} ${kind}`).join(' and ');
	const covers = kinds ? `, for every tree of up to ${kinds} instances` : '';
	verifyDetail.textContent = `${count(queries, 'query', 'queries')} in ${seconds.toFixed(1)} s${covers}.`;
	productList.replaceChildren(
		...done.products.map((product) => {
			const entry = document.createElement('li');
			entry.className = product.conflict;
			entry.append(...inline(product.summary));
			return entry;
		}),
	);
	renderFindings();
}

/** The list of the last verify's findings, where they stand after edits. */
function renderFindings() {
	findingList.replaceChildren(
		...[...findings].flatMap(([path, found]) => found.map((finding) => item(path, finding, finding.severity))),
	);
}

async function startVerify() {
	if (running || moving || blocked || !checkedClean()) return;
	const snapshot = currentFiles();
	const seen = edits;
	const name = example.name;
	since = new Map();
	const slots = Number(slotsPicker.value);
	const timeout = Number(timeoutPicker.value) * 1000;
	let queries = 0;
	const started = performance.now();
	const progress = () => {
		const seconds = (performance.now() - started) / 1000;
		verifyStatus.textContent = `Verifying… ${count(queries, 'query', 'queries')} answered, ${seconds.toFixed(0)} s`;
		verifyDetail.textContent =
			queries === 0 && seconds < 20
				? 'The first verify downloads z3, about 9 MB, and starts it.'
				: seconds >= 20 && slots > 1
					? 'Taking a while? Fewer instances of each kind make each query smaller.'
					: '';
	};
	const run = verify(snapshot, slots, timeout, (n) => {
		queries = n;
		progress();
	});
	running = run;
	verifyPanel.classList.remove('stale');
	productList.replaceChildren();
	findingList.replaceChildren();
	progress();
	const ticking = window.setInterval(progress, 500);
	renderVerify();
	try {
		const done = await run.result;
		if (running !== run || example.name !== name) return;
		const moves = since;
		findings = new Map(
			done.files.map((file) => [file.path, file.findings.map((f) => follow(f, file.path, (p) => moves?.get(p)))]),
		);
		verifiedEdits = seen;
		showReport(done, (performance.now() - started) / 1000, queries);
	} catch (error) {
		if (running !== run) return;
		report = undefined;
		findings = new Map();
		productList.replaceChildren();
		findingList.replaceChildren();
		if (error instanceof Cancelled) {
			verifyStatus.textContent = 'Verify cancelled.';
			verifyDetail.textContent = 'Fewer instances of each kind, or less time per query, make it finish sooner.';
		} else {
			verifyStatus.textContent = 'Verify stopped.';
			verifyDetail.textContent = String((error as Error)?.message ?? error);
			console.error(error);
		}
	} finally {
		window.clearInterval(ticking);
		if (running === run) {
			running = undefined;
			since = undefined;
			mark();
			renderFiles();
			renderVerify();
		}
	}
}

function cancelVerify() {
	const run = running;
	run?.cancel();
}

/** The diagrams' controls, as things stand. */
function renderDiagramBar() {
	const why =
		blocked ??
		(checkedClean() ? (running ? 'Verify is using z3; wait for it to finish.' : undefined) : 'Fix what check reports first.');
	movesButton.disabled = !moving && why !== undefined;
	movesButton.title = moving ? 'Stop drawing the moves' : (why ?? 'Ask z3 which moves each product can make');
	movesButton.textContent = moving ? 'Cancel' : 'Draw possible moves';
	diagramPicker.disabled = diagrams.length === 0;
	diagramView.classList.toggle('stale', drawnEdits !== edits);
}

/** Draws the diagrams again, with the moves last drawn if nothing changed since. */
async function drawDiagrams() {
	if (!diagramBox.open) return;
	renderDiagramBar();
	if (!checkedClean()) {
		diagramStatus.textContent =
			diagrams.length > 0
				? 'You edited the project, and check reports a problem. Fix it to draw the diagrams again.'
				: 'Fix what check reports first: diagrams are drawn from a project that passes it.';
		return;
	}
	const run = ++draws;
	const seen = edits;
	const files = currentFiles();
	let drawing: Drawing;
	try {
		drawing = await draw(files);
	} catch (error) {
		diagramStatus.textContent = `Drawing stopped: ${String((error as Error)?.message ?? error)}`;
		console.error(error);
		return;
	}
	if (run !== draws || seen !== edits) return;
	if (drawing.error) {
		diagramStatus.textContent = drawing.error;
		return;
	}
	if (movesEdits !== seen) moves = [];
	showDiagrams([...drawing.diagrams, ...moves], seen);
}

/** Lists `drawn`, which saw `seen` edits, keeping the diagram picked if it is still there. */
function showDiagrams(drawn: Diagram[], seen: number, pick = diagramPicker.value) {
	diagrams = drawn;
	drawnEdits = seen;
	diagramPicker.replaceChildren(
		...drawn.map(({ name }) => {
			const option = document.createElement('option');
			option.value = name;
			option.textContent = name;
			return option;
		}),
	);
	diagramPicker.value = drawn.some((d) => d.name === pick) ? pick : (drawn[0]?.name ?? '');
	renderDiagramBar();
	renderDiagram();
}

/** Renders the diagram picked. */
async function renderDiagram() {
	const diagram = diagrams.find((d) => d.name === diagramPicker.value);
	URL.revokeObjectURL(download.href);
	download.hidden = !diagram;
	if (!diagram) {
		diagramView.replaceChildren();
		diagramStatus.textContent = 'This project has nothing to draw.';
		return;
	}
	download.href = URL.createObjectURL(new Blob([diagram.text], { type: 'text/plain' }));
	download.download = diagram.name;
	const run = ++renders;
	const slow = window.setTimeout(() => {
		if (run === renders) diagramStatus.textContent = 'Loading D2, about 4 MB…';
	}, 300);
	try {
		const svg = await render(diagram.text);
		if (run !== renders) return;
		diagramView.innerHTML = svg;
		// D2's SVG fills its box; show it at its own size, narrowed to fit.
		const drawn = diagramView.querySelector('svg');
		if (drawn) drawn.style.width = `${drawn.viewBox.baseVal.width}px`;
		diagramStatus.textContent = diagram.name.endsWith('.steps.d2')
			? 'The moves z3 found a step can make, with every requirement holding. Faded values are ones no state that meets the invariants holds.'
			: '';
	} catch (error) {
		if (run !== renders) return;
		diagramView.replaceChildren();
		diagramStatus.textContent = `D2 could not render ${diagram.name}: ${String((error as Error)?.message ?? error)}`;
	} finally {
		window.clearTimeout(slow);
	}
}

async function startMoves() {
	if (moving) {
		moving.cancel();
		return;
	}
	if (running || blocked || !checkedClean()) return;
	const snapshot = currentFiles();
	const seen = edits;
	const slots = Number(slotsPicker.value);
	const timeout = Number(timeoutPicker.value) * 1000;
	let queries = 0;
	const progress = () => {
		diagramStatus.textContent =
			queries === 0
				? 'Drawing the moves… z3 is starting; the first time, it downloads about 9 MB.'
				: `Drawing the moves… ${count(queries, 'query', 'queries')} answered`;
	};
	const run = drawMoves(snapshot, slots, timeout, (n) => {
		queries = n;
		progress();
	});
	moving = run;
	progress();
	renderVerify();
	try {
		const drawing = await run.result;
		if (moving !== run) return;
		if (drawing.error) {
			diagramStatus.textContent = drawing.error;
			return;
		}
		if (seen !== edits) {
			diagramStatus.textContent = 'You edited the project while the moves were drawn. Draw them again.';
			return;
		}
		moves = drawing.diagrams.filter((d) => d.name.endsWith('.steps.d2'));
		movesEdits = seen;
		showDiagrams(drawing.diagrams, seen, moves[0]?.name);
	} catch (error) {
		if (moving !== run) return;
		diagramStatus.textContent =
			error instanceof Cancelled
				? 'Drawing the moves cancelled. Fewer instances of each kind, or less time per query, make it finish sooner.'
				: `Drawing the moves stopped: ${String((error as Error)?.message ?? error)}`;
	} finally {
		if (moving === run) {
			moving = undefined;
			renderVerify();
		}
	}
}

/** Forgets the diagrams, and stops drawing the moves. */
function clearDiagrams() {
	const run = moving;
	moving = undefined;
	run?.cancel();
	diagrams = [];
	moves = [];
	drawnEdits = -1;
	movesEdits = -1;
	draws += 1;
	renders += 1;
	diagramPicker.replaceChildren();
	diagramView.replaceChildren();
	download.hidden = true;
	diagramStatus.textContent = '';
}

/** Forgets the last verify, and stops one that is running. */
function clearVerify() {
	const run = running;
	running = undefined;
	since = undefined;
	run?.cancel();
	report = undefined;
	findings = new Map();
	verifiedEdits = -1;
	verifyPanel.classList.remove('stale');
	verifyStatus.textContent = 'Press Verify to run entail verify on this project.';
	verifyDetail.textContent = '';
	productList.replaceChildren();
	findingList.replaceChildren();
}

function schedule() {
	clearTimeout(pending);
	pending = window.setTimeout(runCheck, 150);
}

async function runCheck() {
	const run = ++checks;
	const seen = edits;
	const files = currentFiles();
	let checked: Checked[];
	try {
		checked = await check(files);
	} catch (error) {
		checkStatus.textContent = 'The checker stopped. Edit a file to run it again.';
		console.error(error);
		return;
	}
	// A newer check, or another example, replaces this one.
	if (run !== checks) return;
	results = new Map(checked.map((file) => [file.path, file]));
	checkedEdits = seen;
	mark();
	renderFiles();
	renderProblems();
	drawDiagrams();
}

/** Sorts paths as the build sorts an example's files. */
const byPath = (a: string, b: string) => (a < b ? -1 : a > b ? 1 : 0);

/** Why files cannot be added, renamed, or deleted now, if they cannot. */
function busy(): string | undefined {
	if (running) return 'Wait for verify to finish, or cancel it.';
	if (moving) return 'Wait for the moves to be drawn, or cancel them.';
	return undefined;
}

/**
 * The folder and extension each kind of file takes, as `entail check`
 * finds files by default, and what each part of a name may be. An import
 * names an ontology file by its path, so its parts are names the lexer
 * reads; a spec is never imported, so its parts may also hold `-`.
 */
const kinds = {
	ontology: {
		folder: 'ontology/',
		suffix: '.onto.entail',
		part: /^[A-Za-z][A-Za-z0-9_]*$/,
		example: 'hvac/sensors',
		rule: 'An import names this file by its path, so each part must start with a letter and hold only letters, digits, and `_`, as in `hvac/sensors`.',
	},
	specs: {
		folder: 'specs/',
		suffix: '.spec.entail',
		part: /^[A-Za-z0-9_][A-Za-z0-9_-]*$/,
		example: 'heating',
		rule: 'Each part of the name may hold only letters, digits, `_`, and `-`, as in `heating` or `rooms/kitchen`.',
	},
};
type Kind = keyof typeof kinds;

/** The file the dialog renames, or none when it adds one. */
let renaming: string | undefined;

/** Shows the folder and extension of the kind picked. */
function describeName() {
	const kind = kinds[fileKind.value as Kind];
	filePrefix.textContent = kind.folder;
	fileSuffix.textContent = kind.suffix;
	fileName.placeholder = kind.example;
}

/** Opens the dialog that names a new file, or renames `from`. */
function ask(from?: string) {
	if (busy()) return;
	renaming = from;
	const kind: Kind = from ? (from.startsWith(kinds.ontology.folder) ? 'ontology' : 'specs') : (fileKind.value as Kind);
	const { folder, suffix } = kinds[kind];
	fileKind.value = kind;
	fileKind.disabled = from !== undefined;
	fileTitle.textContent = from ? `Rename ${from}` : 'New file';
	fileOk.textContent = from ? 'Rename' : 'Create';
	fileName.value = from ? from.slice(folder.length, from.length - suffix.length) : '';
	fileError.replaceChildren();
	describeName();
	fileDialog.showModal();
	fileName.select();
}

/** The path the dialog names, and what is wrong with it, if anything. */
function proposed(): [string, string?] {
	const kind = kinds[fileKind.value as Kind];
	let name = fileName.value.trim();
	if (name.startsWith(kind.folder)) name = name.slice(kind.folder.length);
	for (const end of [kind.suffix, '.entail']) {
		if (name.endsWith(end)) {
			name = name.slice(0, -end.length);
			break;
		}
	}
	const path = `${kind.folder}${name}${kind.suffix}`;
	if (name === '') return [path, 'Give the file a name.'];
	if (!name.split('/').every((part) => kind.part.test(part))) return [path, kind.rule];
	if (path !== renaming && paths.includes(path)) return [path, `\`${path}\` already exists.`];
	return [path];
}

/** After files are added, renamed, or deleted: keep them, and check again. */
function reshaped() {
	edits += 1;
	persist();
	mark();
	renderFiles();
	renderProblems();
	if (report && !running) renderFindings();
	schedule();
}

/**
 * Adds `files`, replacing any at the same paths, with what was checked or
 * found in those, and opens the open file again if it was replaced, else
 * the first added.
 */
function addFiles(files: File[]) {
	const added = files.map((f) => f.path);
	for (const { path, text } of files) {
		states.set(path, makeState(path, text));
		results.delete(path);
		findings.delete(path);
	}
	paths = [...new Set([...paths, ...added])].sort(byPath);
	const reopen = added.includes(current) ? current : added[0];
	// So `open` does not keep the replaced file's state over the new one.
	if (added.includes(current)) current = '';
	if (reopen) open(reopen);
	reshaped();
}

/** Adds an empty file at `path` and opens it. */
function add(path: string) {
	addFiles([{ path, text: '' }]);
	view.focus();
}

/** Shows what an upload or download did, with each name in backticks as code. */
function tell(lines: string[]) {
	transferStatus.replaceChildren(
		...lines.map((line) => {
			const item = document.createElement('li');
			item.append(...inline(line));
			return item;
		}),
	);
}

/** `path` under a name no file has, as `specs/door_2.spec.entail` for `specs/door.spec.entail`. */
function fresh(path: string, taken: Set<string>): string {
	const end = ['.onto.entail', '.spec.entail', '.entail', '.toml'].find((e) => path.endsWith(e)) ?? '';
	const stem = path.slice(0, path.length - end.length);
	for (let n = 2; ; n += 1) {
		const name = `${stem}_${n}${end}`;
		if (!taken.has(name)) return name;
	}
}

/** Adds the project files in `chosen`, asking what to do with any that clash. */
async function upload(files: Chosen[]) {
	const why = busy();
	if (why) {
		tell([why]);
		return;
	}
	if (files.length === 0) return;
	const { files: incoming, skipped } = await read(files);
	const lines = skipped.map((reason) => `Left out: ${reason}.`);
	// A file already here with the same text needs nothing.
	const changed = incoming.filter((f) => !(paths.includes(f.path) && textOf(f.path) === f.text));
	const clashes = changed.filter((f) => paths.includes(f.path));
	let replace = true;
	if (clashes.length > 0) {
		const names = clashes.map((f) => f.path).join(', ');
		const these = clashes.length === 1 ? 'a file at that path' : 'files at those paths';
		replace = confirm(
			`This project already has ${these}: ${names}.\n\nOK replaces ${clashes.length === 1 ? 'it' : 'them'}. Cancel keeps both, adding the uploaded ${clashes.length === 1 ? 'file under a new name' : 'files under new names'}.`,
		);
	}
	const taken = new Set([...paths, ...changed.map((f) => f.path)]);
	const adding: File[] = [];
	for (const file of changed) {
		if (replace || !paths.includes(file.path)) adding.push(file);
		else if (file.path === SETTINGS) lines.push('Kept this project\'s `entail.toml`: a project has only one.');
		else {
			const path = fresh(file.path, taken);
			taken.add(path);
			adding.push({ ...file, path });
		}
	}
	const kept = currentFiles().filter((f) => !adding.some((a) => a.path === f.path));
	if (!fits([...kept, ...adding])) {
		tell([`Nothing added: the project would hold over ${projectLimit}, more than this browser keeps.`, ...lines]);
		return;
	}
	if (adding.length > 0) addFiles(adding);
	const count = adding.length === 1 ? '1 file' : `${adding.length} files`;
	const same = incoming.length - changed.length;
	const unchanged = same > 0 ? `; ${same === 1 ? '1 was' : `${same} were`} here already, unchanged` : '';
	if (adding.length > 0) lines.unshift(`Added ${count}${unchanged}.`);
	else if (same > 0) lines.unshift('Nothing added: the project already has these files, unchanged.');
	tell(lines);
}

/**
 * Moves the file at `from` to `to`, with its edit history, and every
 * problem, finding, and link that points into it.
 */
function rename(from: string, to: string) {
	if (from === to) return;
	const move = (path: string) => (path === from ? to : path);
	const related = <T extends { related: Related[] }>(item: T): T => ({
		...item,
		related: item.related.map((r) => ({ ...r, path: move(r.path) })),
	});
	states.set(to, from === current ? view.state : states.get(from)!);
	states.delete(from);
	if (current === from) current = to;
	paths = paths.map(move).sort(byPath);
	results = new Map(
		[...results.values()].map((file) => [
			move(file.path),
			{
				path: move(file.path),
				diagnostics: file.diagnostics.map(related),
				links: file.links.map((link) => ({ ...link, path: move(link.path) })),
			},
		]),
	);
	findings = new Map([...findings].map(([path, found]) => [move(path), found.map(related)]));
	reshaped();
}

/** Deletes the file at `path`, and everything that points into it. */
function remove(path: string) {
	const related = <T extends { related: Related[] }>(item: T): T => ({
		...item,
		related: item.related.filter((r) => r.path !== path),
	});
	states.delete(path);
	paths = paths.filter((p) => p !== path);
	results.delete(path);
	results = new Map(
		[...results].map(([file, checked]) => [
			file,
			{
				...checked,
				diagnostics: checked.diagnostics.map(related),
				links: checked.links.filter((link) => link.path !== path),
			},
		]),
	);
	findings.delete(path);
	findings = new Map([...findings].map(([file, found]) => [file, found.map(related)]));
	if (current === path) {
		current = '';
		open(firstFile());
	}
	reshaped();
}

/** The spec named after the example, else its first spec. */
function firstFile(): string {
	const specs = paths.filter((path) => path.startsWith('specs/'));
	const named = specs.find((path) => path === `specs/${example.name}.spec.entail`);
	return named ?? specs[0] ?? paths[0] ?? '';
}

function choose(name: string) {
	example = examples.find((e) => e.name === name) ?? examples[0];
	picker.value = example.name;
	about.textContent = example.about;
	window.history.replaceState(null, '', `#${example.name}`);
	clearVerify();
	clearDiagrams();
	transferStatus.replaceChildren();
	const files = stored(example) ?? example.files;
	paths = files.map((f) => f.path).sort(byPath);
	states = new Map(files.map((f) => [f.path, makeState(f.path, f.text)]));
	results = new Map();
	// Not checked yet, so nothing runs on it until its first check returns.
	checkedEdits = -1;
	current = '';
	checks += 1;
	open(firstFile());
	renderProblems();
	checkStatus.textContent = 'Checking…';
	runCheck();
}

picker.append(
	...examples.map(({ name, title }) => {
		const option = document.createElement('option');
		option.value = name;
		option.textContent = title;
		return option;
	}),
);
picker.addEventListener('change', () => choose(picker.value));
window.addEventListener('hashchange', () => {
	const name = location.hash.slice(1);
	if (name !== example.name && examples.some((e) => e.name === name)) choose(name);
});
verifyButton.addEventListener('click', startVerify);
// The editor's own keymap takes the shortcut while it has focus; this
// takes it anywhere else on the page.
document.addEventListener('keydown', (event) => {
	if (event.key !== 'Enter' || !(event.ctrlKey || event.metaKey) || event.defaultPrevented) return;
	event.preventDefault();
	startVerify();
});
cancelButton.addEventListener('click', cancelVerify);
diagramBox.addEventListener('toggle', drawDiagrams);
diagramPicker.addEventListener('change', renderDiagram);
movesButton.addEventListener('click', startMoves);

reset.addEventListener('click', () => {
	if (!confirm(`Discard your changes to the ${example.title} example, and the files you added to it?`)) return;
	kept.delete(example.name);
	try {
		localStorage.removeItem(key(example.name));
	} catch {
		// Nothing was stored.
	}
	choose(example.name);
});

newFileButton.addEventListener('click', () => ask());
uploadFilesButton.addEventListener('click', () => filesInput.click());
uploadFolderButton.addEventListener('click', () => folderInput.click());
for (const input of [filesInput, folderInput]) {
	input.addEventListener('change', async () => {
		const files = input.files ? chosen(input.files) : [];
		// So choosing the same files again fires another change.
		input.value = '';
		await upload(files);
	});
}
sidebar.addEventListener('dragover', (event) => {
	if (!event.dataTransfer?.types.includes('Files')) return;
	event.preventDefault();
	event.dataTransfer.dropEffect = busy() ? 'none' : 'copy';
	sidebar.classList.add('dropping');
});
sidebar.addEventListener('dragleave', (event) => {
	if (!sidebar.contains(event.relatedTarget as Node | null)) sidebar.classList.remove('dropping');
});
sidebar.addEventListener('drop', async (event) => {
	if (!event.dataTransfer?.types.includes('Files')) return;
	event.preventDefault();
	sidebar.classList.remove('dropping');
	await upload(await dropped(event.dataTransfer));
});
downloadFile.addEventListener('click', () => {
	save(current.slice(current.lastIndexOf('/') + 1), textOf(current), 'text/plain');
});
downloadProject.addEventListener('click', () => {
	save(`${example.name}.zip`, zip(example.name, currentFiles()), 'application/zip');
	tell([`Downloaded \`${example.name}.zip\`. Unzip it and run \`entail check\` in its folder.`]);
});
renameButton.addEventListener('click', () => ask(current));
deleteButton.addEventListener('click', () => {
	const own = example.files.some((f) => f.path === current);
	const undo = own ? ' Reset brings it back.' : '';
	if (busy() || !confirm(`Delete ${current}?${undo}`)) return;
	remove(current);
});
fileKind.addEventListener('change', () => {
	describeName();
	fileError.replaceChildren();
});
fileName.addEventListener('input', () => fileError.replaceChildren());
element('file-cancel').addEventListener('click', () => fileDialog.close());
fileForm.addEventListener('submit', (event) => {
	const [path, problem] = proposed();
	if (problem) {
		event.preventDefault();
		fileError.replaceChildren(...inline(problem));
		fileName.focus();
		return;
	}
	if (renaming) rename(renaming, path);
	else add(path);
});

choose(location.hash.slice(1));

// Shiki is most of the page's script, so it loads after the editor works,
// and colours follow.
const [{ createHighlighterCore }, { createJavaScriptRegexEngine }, nightOwl, nightOwlLight, toml] =
	await Promise.all([
		import('shiki/core'),
		import('shiki/engine/javascript'),
		import('shiki/themes/night-owl.mjs'),
		import('shiki/themes/night-owl-light.mjs'),
		import('shiki/langs/toml.mjs'),
	]);
highlighter = await createHighlighterCore({
	themes: [nightOwl.default, nightOwlLight.default],
	langs: [data.grammar, toml.default],
	engine: createJavaScriptRegexEngine(),
});
view.dispatch({ effects: highlighterReady.of(null) });
