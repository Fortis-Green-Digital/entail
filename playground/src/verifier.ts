// `entail verify` in the browser. A verify worker runs apps/play, and a z3
// worker runs z3's WebAssembly build; they share two SharedArrayBuffers,
// so the verify worker can wait on each answer. The z3 worker stays loaded
// between verifies. Cancelling ends both workers, which frees the 2 GiB z3
// reserves, so no more than one z3 is ever alive; the browser frees it a
// moment later, so a z3 started soon after retries its load. A z3 that
// stops, or leaves a run with an error, is ended too, so the next verify
// starts from a fresh one.

import type { File } from './checker';
import type { Drawing } from './diagrams';
import wasmUrl from './wasm/entail_play.wasm?url';
import type { Message, Start } from './verify-worker';

export interface Related {
	path: string;
	from: number;
	to: number;
	label: string;
}

/** A finding at a requirement, with UTF-16 offsets into its file. */
export interface Finding {
	from: number;
	to: number;
	severity: 'error' | 'warning';
	message: string;
	label: string;
	notes: string[];
	related: Related[];
}

export interface Product {
	name: string | null;
	conflict: 'none' | 'found' | 'unknown' | 'empty';
	/** The line `entail verify` prints for it. */
	summary: string;
}

/** What `entail verify --format json` says, and why it stopped if it did. */
export interface Report {
	slots: [string, number][];
	products: Product[];
	files: { path: string; findings: Finding[] }[];
	error: string | null;
}

/** Why this browser cannot verify, or `undefined` when it can. */
export function unavailable(): string | undefined {
	if (!self.crossOriginIsolated || typeof SharedArrayBuffer === 'undefined') {
		return 'This page is not cross-origin isolated, so z3 cannot start its threads here.';
	}
	return undefined;
}

interface Z3 {
	worker: Worker;
	ctl: Int32Array;
	data: Uint8Array;
	ready: Promise<void>;
	/** Ends the run that is using z3, when z3 stops under it. */
	fail?: (error: Error) => void;
}

let z3: Z3 | undefined;
/** When the last z3 was ended, by `performance.now()`. */
let stopped = -Infinity;

/**
 * A browser frees an ended z3's 2 GiB a moment after the worker ends, so
 * a z3 started within this long of one may not get its memory at first.
 */
const FREEING_MS = 8_000;
const RETRY_MS = 1_500;

const pause = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms));

function startZ3(): Z3 {
	const ctl = new Int32Array(new SharedArrayBuffer(8));
	const data = new Uint8Array(new SharedArrayBuffer(4 << 20));
	const solver: Z3 = { worker: undefined!, ctl, data, ready: Promise.resolve() };
	const load = () =>
		new Promise<void>((resolve, reject) => {
			const worker = new Worker('/z3-worker.js');
			solver.worker = worker;
			let loaded = false;
			worker.onmessage = (event) => {
				if (event.data.ready) {
					loaded = true;
					resolve();
				} else reject(new Error(event.data.failed));
			};
			worker.onerror = (event) => {
				const why = event.message || 'z3 stopped';
				if (!loaded) reject(new Error(why));
				else {
					// z3 crashed under a run, which would otherwise wait on
					// an answer that never comes.
					if (z3 === solver) stopZ3();
					solver.fail?.(new Error(`z3 stopped: ${why}`));
				}
			};
			worker.postMessage({ ctl, data });
		});
	solver.ready = (async () => {
		for (;;) {
			try {
				return await load();
			} catch (error) {
				const failed = String((error as Error)?.message ?? error);
				solver.worker.terminate();
				// Out of memory just after another z3 ended: wait for the
				// browser to free that one's memory, and try again.
				const freeing = performance.now() - stopped < FREEING_MS;
				if (!/memory/i.test(failed) || !freeing || z3 !== solver) throw new Error(memory(failed));
				await pause(RETRY_MS);
			}
		}
	})();
	return solver;
}

/** A failure to load z3, said for the reader. */
function memory(failed: string): string {
	if (/memory/i.test(failed)) {
		return 'z3 needs 2 GiB of memory, which this browser would not give it. Verify on a desktop browser.';
	}
	return `z3 could not start: ${failed}`;
}

function stopZ3() {
	if (!z3) return;
	z3.worker.terminate();
	z3 = undefined;
	stopped = performance.now();
}

export interface Run<T = Report> {
	/** The task's output, or why it could not run. */
	result: Promise<T>;
	/** Stops the run; its result then rejects with `Cancelled`. */
	cancel(): void;
}

export class Cancelled extends Error {}

/**
 * Verifies `files`, a project `entail check` passes, with up to `slots`
 * instances of each kind and `timeoutMs` per query (0 for none), calling
 * `progress` with the number of queries answered so far.
 */
export function verify(files: File[], slots: number, timeoutMs: number, progress: (queries: number) => void): Run {
	return start('verify', files, slots, timeoutMs, progress);
}

/**
 * Draws the diagrams of `files` with the moves z3 finds possible, as
 * `entail diagram --solve` does, with the same limits as `verify`.
 */
export function drawMoves(
	files: File[],
	slots: number,
	timeoutMs: number,
	progress: (queries: number) => void,
): Run<Drawing> {
	return start('diagram', files, slots, timeoutMs, progress);
}

/** Runs `task` in a verify worker beside z3, as `verify` describes. */
function start<T extends { error: string | null }>(
	task: Start['task'],
	files: File[],
	slots: number,
	timeoutMs: number,
	progress: (queries: number) => void,
): Run<T> {
	const solver = (z3 ??= startZ3());
	let verifier: Worker | undefined;
	let stop: (error: Error) => void = () => {};
	const result = new Promise<T>((resolve, reject) => {
		stop = reject;
		solver.ready.then(() => {
			if (z3 !== solver) return;
			solver.fail = (error) => {
				verifier?.terminate();
				reject(error);
			};
			const channel = new MessageChannel();
			solver.worker.postMessage({ port: channel.port1, timeoutMs }, [channel.port1]);
			verifier = new Worker(new URL('./verify-worker.ts', import.meta.url), { type: 'module' });
			verifier.onmessage = (event: MessageEvent<Message>) => {
				const message = event.data;
				if ('queries' in message) {
					progress(message.queries);
					return;
				}
				verifier?.terminate();
				solver.fail = undefined;
				if ('output' in message) {
					const report: T = JSON.parse(message.output);
					// z3 may be left broken, or still busy with a question
					// the verifier stopped waiting on.
					if (report.error && z3 === solver) stopZ3();
					resolve(report);
				} else {
					// A trap may leave z3 waiting on a question no one asks.
					stopZ3();
					reject(new Error(`The verifier stopped: ${message.failed}`));
				}
			};
			// A worker that fails to load, or dies, sends no message.
			verifier.onerror = (event) => {
				verifier?.terminate();
				solver.fail = undefined;
				// z3 may still be answering a question for it.
				if (z3 === solver) stopZ3();
				reject(new Error(`The verifier stopped: ${event.message || 'its script could not load'}`));
			};
			const begin: Start = { task, wasmUrl, ctl: solver.ctl, data: solver.data, port: channel.port2, files, slots, timeoutMs };
			verifier.postMessage(begin, [channel.port2]);
		}, (error) => {
			stopZ3();
			reject(error);
		});
	});
	return {
		result,
		cancel() {
			verifier?.terminate();
			solver.fail = undefined;
			if (z3 === solver) stopZ3();
			stop(new Cancelled('cancelled'));
		},
	};
}
