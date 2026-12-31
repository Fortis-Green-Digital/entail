// Hosts z3 for the playground, in a worker of its own, because z3's module
// reserves 2 GiB of shared memory that only ending this worker frees.
//
// The page sends `{ ctl, data }`, two views of SharedArrayBuffers, once;
// then, for each verify, `{ port, timeoutMs }` with the port the verify
// worker asks on. Each question is the text z3 reads. The answer's length
// goes in ctl[1], or minus it when it does not fit in `data`, its UTF-8
// bytes in `data`, and then ctl[0] becomes 1 and wakes the verify worker,
// which waits on it.

let em;
let config;
let ctl;
let data;
const encoder = new TextEncoder();

async function load() {
	const files = await (await fetch('/z3/files.json')).json();
	const parts = await Promise.all(
		files.parts.map(async (name) => {
			const response = await fetch(`/z3/${name}`);
			if (!response.ok) throw new Error(`cannot download z3: ${response.status}`);
			return new Uint8Array(await response.arrayBuffer());
		}),
	);
	const wasm = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
	let at = 0;
	for (const part of parts) {
		wasm.set(part, at);
		at += part.length;
	}
	const script = new URL(`/z3/${files.script}`, self.location).href;
	importScripts(script);
	// Emscripten starts z3's threads from the same script, and hands them
	// the compiled module, so they download nothing.
	em = await initZ3({ wasmBinary: wasm.buffer, mainScriptUrlOrBlob: script });
	config = em._Z3_mk_config();
}

/** z3's output for `text`, in a fresh context. */
async function run(text) {
	const context = em._Z3_mk_context(config);
	em._set_noop_error_handler(context);
	// eval_smtlib2_string frees its own copy of a string before z3 has read
	// it (Z3Prover/z3#12490), so z3 gets one that lives until it answers.
	const bytes = encoder.encode(text);
	const pointer = em._malloc(bytes.length + 1);
	em.HEAPU8.set(bytes, pointer);
	em.HEAPU8[pointer + bytes.length] = 0;
	try {
		return String(await em.async_call(() => em._async_Z3_eval_smtlib2_string(context, pointer)));
	} finally {
		em._free(pointer);
		em._Z3_del_context(context);
	}
}

function answer(text) {
	const bytes = encoder.encode(text);
	if (bytes.length > data.length) {
		Atomics.store(ctl, 1, -bytes.length);
	} else {
		data.set(bytes);
		Atomics.store(ctl, 1, bytes.length);
	}
	Atomics.store(ctl, 0, 1);
	Atomics.notify(ctl, 0);
}

let loaded;

self.onmessage = async (event) => {
	if (event.data.ctl) {
		({ ctl, data } = event.data);
		loaded = load().then(
			() => self.postMessage({ ready: true }),
			(error) => self.postMessage({ failed: String(error?.message ?? error) }),
		);
		return;
	}
	await loaded;
	const { port, timeoutMs } = event.data;
	// z3 reads `:timeout` in milliseconds and answers `unknown` when it
	// runs out, as the CLI's `-T` does; 0 sets no limit.
	const limit = timeoutMs > 0 ? `(set-option :timeout ${timeoutMs})\n` : '';
	port.onmessage = async (question) => {
		let output;
		try {
			output = await run(limit + question.data);
		} catch (error) {
			output = `(error "${String(error?.message ?? error).replaceAll('"', "'")}")`;
		}
		answer(output);
	};
};
