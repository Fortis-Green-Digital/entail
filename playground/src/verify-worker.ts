// Runs `entail verify`, or `entail diagram --solve`, apps/play compiled to
// WebAssembly, in a worker of its own, so the page stays responsive while
// it waits on z3. The module's one import, `solve`, sends z3's input to
// the z3 worker on a port and blocks on a SharedArrayBuffer until z3
// answers, so verify reads each answer as the CLI does, without waiting
// on promises.

/** What the page sends to start a verify or a drawing of the moves. */
export interface Start {
	task: 'verify' | 'diagram';
	/** apps/play's module, which the page loads too, so it downloads once. */
	wasmUrl: string;
	ctl: Int32Array;
	data: Uint8Array;
	port: MessagePort;
	files: { path: string; text: string }[];
	slots: number;
	/** How long z3 may take per query, in milliseconds; 0 for no limit. */
	timeoutMs: number;
}

/**
 * How much longer than z3's own limit to wait for its answer, before
 * taking z3 for stopped.
 */
const GRACE_MS = 10_000;

/** What this worker posts back: progress, then the task's JSON or a failure. */
export type Message = { queries: number } | { output: string } | { failed: string };

interface Exports {
	memory: WebAssembly.Memory;
	entail_input(len: number): number;
	entail_answer(len: number): number;
	entail_verify(): number;
	entail_diagram(): number;
	entail_output(): number;
}

const post = (message: Message) => self.postMessage(message);

self.onmessage = async (event: MessageEvent<Start>) => {
	const { task, wasmUrl, ctl, data, port, files, slots, timeoutMs } = event.data;
	// With no limit, z3 may take as long as it needs.
	const wait = timeoutMs > 0 ? timeoutMs + GRACE_MS : Infinity;
	const decoder = new TextDecoder();
	const encoder = new TextEncoder();
	let exports: Exports;
	let queries = 0;
	function solve(at: number, len: number): number {
		const input = decoder.decode(new Uint8Array(exports.memory.buffer, at, len));
		Atomics.store(ctl, 0, 0);
		port.postMessage(input);
		const waited = Atomics.wait(ctl, 0, 0, wait);
		const size = Atomics.load(ctl, 1);
		// TextDecoder takes no view of shared memory, so copy the answer out.
		const answer =
			waited === 'timed-out'
				? encoder.encode(`(error "z3 stopped answering")`)
				: size >= 0
					? data.slice(0, size)
					: encoder.encode(`(error "z3's answer of ${-size} bytes is too large for the playground")`);
		const into = exports.entail_answer(answer.length);
		new Uint8Array(exports.memory.buffer, into, answer.length).set(answer);
		queries += 1;
		post({ queries });
		return answer.length;
	}
	try {
		const response = await fetch(wasmUrl);
		if (!response.ok) throw new Error(`cannot load the verifier: ${response.status}`);
		const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {
			entail: { solve },
		});
		exports = instance.exports as unknown as Exports;
		const input = encoder.encode(JSON.stringify({ files, slots, solve: true }));
		const at = exports.entail_input(input.length);
		new Uint8Array(exports.memory.buffer, at, input.length).set(input);
		const len = task === 'verify' ? exports.entail_verify() : exports.entail_diagram();
		// Read the memory again: the task may have grown it.
		const output = new Uint8Array(exports.memory.buffer, exports.entail_output(), len);
		post({ output: decoder.decode(output) });
	} catch (error) {
		post({ failed: String((error as Error)?.message ?? error) });
	}
};
