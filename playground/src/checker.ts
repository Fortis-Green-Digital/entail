// `entail check` in the browser: apps/web, the module the docs' online
// editor runs, compiled to WebAssembly by scripts/build-wasm.mjs. It takes
// a whole project as JSON and returns each file's diagnostics and links,
// with offsets in UTF-16 units, as strings count them here.

import wasmUrl from './wasm/entail_web.wasm?url';

export interface File {
	path: string;
	text: string;
}

export interface Related {
	path: string;
	from: number;
	to: number;
	label: string;
}

export interface Problem {
	from: number;
	to: number;
	message: string;
	label: string;
	related: Related[];
}

/** A name, and the definition it names in `path` at `target`. */
export interface Link {
	from: number;
	to: number;
	path: string;
	target: number;
}

export interface Checked {
	path: string;
	diagnostics: Problem[];
	links: Link[];
}

interface Exports {
	memory: WebAssembly.Memory;
	entail_input(len: number): number;
	entail_check(): number;
	entail_output(): number;
}

let module: Promise<Exports> | undefined;

async function load(): Promise<Exports> {
	const response = await fetch(wasmUrl);
	if (!response.ok) throw new Error(`cannot load the checker: ${response.status}`);
	const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {});
	return instance.exports as unknown as Exports;
}

/** Checks `files` together, as `entail check` checks a project. */
export async function check(files: File[]): Promise<Checked[]> {
	module ??= load();
	try {
		const exports = await module;
		const input = new TextEncoder().encode(JSON.stringify({ files }));
		const at = exports.entail_input(input.length);
		new Uint8Array(exports.memory.buffer, at, input.length).set(input);
		const len = exports.entail_check();
		// Read the memory again: checking may have grown it.
		const output = new Uint8Array(exports.memory.buffer, exports.entail_output(), len);
		return JSON.parse(new TextDecoder().decode(output)).files;
	} catch (error) {
		// A failed download, or a panic that leaves the module unusable:
		// load a fresh one next time.
		module = undefined;
		throw error;
	}
}
