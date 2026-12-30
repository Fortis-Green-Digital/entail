// The online editor: one CodeMirror view over the files of an example
// project, checked as a whole after each edit. Diagnostics show in the
// editor and in a list of every file's problems; links from the checker
// give go-to-definition. Edits are kept per example, in memory and in
// localStorage.

import { EditorState, StateEffect } from '@codemirror/state';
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
import { check, type Checked, type File, type Problem } from './checker';

interface Example {
	name: string;
	title: string;
	about: string;
	files: File[];
}

const SETTINGS = 'entail.toml';
const data = JSON.parse(document.getElementById('entail-editor-data')!.textContent!);
const examples: Example[] = data.examples;

const element = <T extends HTMLElement>(id: string) => document.getElementById(id) as T;
const picker = element<HTMLSelectElement>('entail-example');
const about = element('entail-about');
const reset = element<HTMLButtonElement>('entail-reset');
const fileList = element('entail-files');
const note = element('entail-note');
const status = element('entail-status');
const problemList = element('entail-problems');
const unsaved = element('entail-unsaved');
const keptNote = element('entail-kept');

let example = examples[0];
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

const theme = EditorView.theme({
	'&': {
		height: '100%',
		color: 'var(--sl-color-white)',
		backgroundColor: 'var(--sl-color-black)',
		fontSize: 'var(--sl-text-sm)',
	},
	'&.cm-focused': { outline: 'none' },
	'.cm-scroller': { fontFamily: 'var(--__sl-font-mono)', lineHeight: '1.6' },
	'.cm-content': { caretColor: 'var(--sl-color-white)' },
	'.cm-gutters': {
		backgroundColor: 'var(--sl-color-black)',
		color: 'var(--sl-color-gray-4)',
		border: 'none',
	},
	'.cm-activeLine, .cm-activeLineGutter': { backgroundColor: 'var(--sl-color-gray-6)' },
	'&.cm-focused .cm-selectionBackground, .cm-selectionBackground': {
		backgroundColor: 'var(--sl-color-accent-low)',
	},
	'.cm-tooltip': {
		backgroundColor: 'var(--sl-color-gray-6)',
		color: 'var(--sl-color-white)',
		border: '1px solid var(--sl-color-gray-5)',
		maxWidth: '36rem',
	},
	'.cm-diagnostic-error': { borderLeftColor: 'var(--sl-color-red, #f55)' },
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

const definitionClicks = EditorView.domEventHandlers({
	mousedown(event, v) {
		if (!(event.metaKey || event.ctrlKey)) return false;
		const pos = v.posAtCoords(event);
		if (pos === null || !goTo(pos)) return false;
		event.preventDefault();
		return true;
	},
});

const changes = EditorView.updateListener.of((update) => {
	if (!update.docChanged) return;
	edits += 1;
	save(current, update.state.doc.toString());
	schedule();
});

function makeState(file: File, text: string): EditorState {
	const settings = file.path === SETTINGS;
	return EditorState.create({
		doc: text,
		extensions: [
			lineNumbers(),
			history(),
			drawSelection(),
			highlightActiveLine(),
			lintGutter(),
			definitionKeys,
			keymap.of([indentWithTab, ...defaultKeymap, ...historyKeymap]),
			EditorView.lineWrapping,
			highlighting(settings ? 'toml' : 'entail'),
			settings ? [EditorState.readOnly.of(true), EditorView.editable.of(false)] : [],
			definitionClicks,
			changes,
			theme,
		],
	});
}

const view = new EditorView({ parent: element('entail-code') });

const key = (path: string) => `entail-editor:${example.name}:${path}`;

/**
 * Every edited file's text, by storage key, for as long as the page is
 * open, so edits survive a switch of example even when localStorage is off
 * or full.
 */
const kept = new Map<string, string>();

function stored(path: string): string | undefined {
	if (kept.has(key(path))) return kept.get(key(path));
	try {
		return localStorage.getItem(key(path)) ?? undefined;
	} catch {
		return undefined;
	}
}

function save(path: string, text: string) {
	const original = example.files.find((f) => f.path === path)?.text;
	if (text === original) kept.delete(key(path));
	else kept.set(key(path), text);
	try {
		if (text === original) localStorage.removeItem(key(path));
		else localStorage.setItem(key(path), text);
		unsaved.hidden = true;
	} catch {
		// Storage is off, as in some private windows, or full.
		unsaved.hidden = false;
	}
	keptNote.hidden = !unsaved.hidden;
}

function edited(path: string): boolean {
	return textOf(path) !== example.files.find((f) => f.path === path)?.text;
}

/** The open file's diagnostics, from the last check, in CodeMirror's form. */
function diagnostics(path: string): Diagnostic[] {
	const length = textOf(path).length;
	return (results.get(path)?.diagnostics ?? []).map((problem) => ({
		from: Math.min(problem.from, length),
		to: Math.min(problem.to, length),
		severity: 'error',
		message: problem.message,
		renderMessage: () => explain(problem),
	}));
}

/** A diagnostic's message, its label, and the places that explain it. */
function explain(problem: Problem): HTMLElement {
	const box = document.createElement('div');
	box.className = 'entail-problem';
	const message = document.createElement('strong');
	message.textContent = problem.message;
	const label = document.createElement('span');
	label.className = 'label';
	label.textContent = problem.label;
	box.append(message, label);
	for (const related of problem.related) {
		const link = document.createElement('button');
		link.type = 'button';
		link.className = 'related';
		const at = place(textOf(related.path), related.from);
		link.textContent = `${related.path}:${at}: ${related.label}`;
		link.addEventListener('click', () => open(related.path, related.from, related.to));
		box.append(link);
	}
	return box;
}

/** Opens `path`, selecting `from` to `to` when given. */
function open(path: string, from?: number, to?: number) {
	if (path !== current) {
		if (current) states.set(current, view.state);
		current = path;
		view.setState(states.get(path)!);
		note.hidden = path !== SETTINGS;
		renderFiles();
	}
	view.dispatch(setDiagnostics(view.state, diagnostics(path)));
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
		...example.files.flatMap(({ path }) => {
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
			const count = results.get(path)?.diagnostics.length ?? 0;
			if (count > 0) {
				const badge = document.createElement('span');
				badge.className = 'count';
				badge.textContent = String(count);
				badge.title = count === 1 ? '1 problem' : `${count} problems`;
				button.append(badge);
			}
			button.addEventListener('click', () => {
				open(path);
				view.focus();
			});
			return [...heading, button];
		}),
	);
	reset.disabled = !example.files.some((f) => edited(f.path));
}

function renderProblems() {
	const all = [...results.values()].flatMap((file) =>
		file.diagnostics.map((problem) => ({ path: file.path, problem })),
	);
	const files = example.files.length;
	status.textContent =
		all.length === 0
			? `No problems in ${files} files`
			: all.length === 1
				? '1 problem'
				: `${all.length} problems`;
	problemList.replaceChildren(
		...all.map(({ path, problem }) => {
			const item = document.createElement('li');
			const button = document.createElement('button');
			button.type = 'button';
			const where = document.createElement('span');
			where.className = 'where';
			where.textContent = `${path}:${place(textOf(path), problem.from)}`;
			const message = document.createElement('span');
			message.textContent = problem.message;
			const label = document.createElement('span');
			label.className = 'label';
			label.textContent = problem.label;
			button.append(where, message, label);
			button.addEventListener('click', () => open(path, problem.from, problem.to));
			item.append(button);
			return item;
		}),
	);
}

function schedule() {
	clearTimeout(pending);
	pending = window.setTimeout(run, 150);
}

async function run() {
	const run = ++checks;
	const seen = edits;
	const files = example.files.map(({ path }) => ({ path, text: textOf(path) }));
	let checked: Checked[];
	try {
		checked = await check(files);
	} catch (error) {
		status.textContent = 'The checker stopped. Edit a file to run it again.';
		console.error(error);
		return;
	}
	// A newer check, or another example, replaces this one.
	if (run !== checks) return;
	results = new Map(checked.map((file) => [file.path, file]));
	checkedEdits = seen;
	view.dispatch(setDiagnostics(view.state, diagnostics(current)));
	renderFiles();
	renderProblems();
}

/** The spec named after the example, else its first spec. */
function firstFile(): string {
	const specs = example.files.filter((f) => f.path.startsWith('specs/'));
	const named = specs.find((f) => f.path === `specs/${example.name}.spec.entail`);
	return (named ?? specs[0] ?? example.files[0]).path;
}

function choose(name: string) {
	example = examples.find((e) => e.name === name) ?? examples[0];
	picker.value = example.name;
	about.textContent = example.about;
	window.history.replaceState(null, '', `#${example.name}`);
	states = new Map(example.files.map((f) => [f.path, makeState(f, stored(f.path) ?? f.text)]));
	results = new Map();
	current = '';
	checks += 1;
	open(firstFile());
	renderProblems();
	status.textContent = 'Checking…';
	run();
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
// Only a hash that names another example switches to it: the page has
// other anchors, such as Starlight's skip link to `#_top`.
window.addEventListener('hashchange', () => {
	const name = location.hash.slice(1);
	if (name !== example.name && examples.some((e) => e.name === name)) choose(name);
});

reset.addEventListener('click', () => {
	if (!confirm(`Discard your edits to the ${example.title} example?`)) return;
	for (const file of example.files) {
		kept.delete(key(file.path));
		try {
			localStorage.removeItem(key(file.path));
		} catch {
			// Nothing was stored.
		}
	}
	choose(example.name);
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
