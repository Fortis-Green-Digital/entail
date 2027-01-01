// `entail diagram` in the browser. apps/play draws each diagram as D2 text,
// here on the page's thread for the ontology and states, which need no z3,
// and D2.js, D2's own WebAssembly build, renders each to SVG in a worker of
// its own. D2.js 0.5.2 bundles D2 0.12.2, the D2 that draws the docs'
// diagrams, so with the same options an SVG here is the docs' SVG.

import type { File } from './checker';
import wasmUrl from './wasm/entail_play.wasm?url';

/** One diagram, as `entail diagram` names its file. */
export interface Diagram {
	name: string;
	text: string;
}

/** What apps/play's `entail_diagram` returns. */
export interface Drawing {
	diagrams: Diagram[];
	error: string | null;
}

interface Exports {
	memory: WebAssembly.Memory;
	entail_input(len: number): number;
	entail_diagram(): number;
	entail_output(): number;
}

let module: Promise<Exports> | undefined;

async function load(): Promise<Exports> {
	const response = await fetch(wasmUrl);
	if (!response.ok) throw new Error(`cannot load the diagrams: ${response.status}`);
	// Drawing without the moves never asks z3.
	const solve = () => {
		throw new Error('drawing without the moves asked z3');
	};
	const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), { entail: { solve } });
	return instance.exports as unknown as Exports;
}

/** The diagrams of `files`, a project `entail check` passes, without the moves. */
export async function draw(files: File[]): Promise<Drawing> {
	module ??= load();
	try {
		const exports = await module;
		const input = new TextEncoder().encode(JSON.stringify({ files, slots: 0 }));
		const at = exports.entail_input(input.length);
		new Uint8Array(exports.memory.buffer, at, input.length).set(input);
		const len = exports.entail_diagram();
		// Read the memory again: drawing may have grown it.
		const output = new Uint8Array(exports.memory.buffer, exports.entail_output(), len);
		return JSON.parse(new TextDecoder().decode(output));
	} catch (error) {
		// A failed download, or a panic that leaves the module unusable:
		// load a fresh one next time.
		module = undefined;
		throw error;
	}
}

type D2 = InstanceType<typeof import('@d2lang/d2').D2>;
let d2: Promise<D2> | undefined;

/**
 * `text`, D2, as an SVG, with the options `site/scripts/render-diagrams.sh`
 * gives the docs' diagrams. D2.js is about 4 MB, so it loads on first use.
 */
export async function render(text: string): Promise<string> {
	d2 ??= import('@d2lang/d2').then(({ D2 }) => new D2());
	try {
		return await (await d2).renderSVG(text, { layout: 'dagre', themeID: 0, pad: 24 });
	} catch (error) {
		// D2 reports a problem in the text by rejecting; a D2 that failed
		// to load is loaded again next time.
		if (!(await d2.then(() => true, () => false))) d2 = undefined;
		throw error;
	}
}
