// Builds the checker (apps/web) and the verifier (apps/play) as
// WebAssembly into src/wasm/, where the page imports them, and copies z3's
// WebAssembly build from the z3-solver package into public/z3/, and the
// licences of both, z3's MIT licence and D2.js's Mozilla Public License 2.0
// with its third-party notices, into public/licenses/, since the page ships
// them. `npm run dev` and `npm
// run build` run this first.
//
// It needs cargo. Cloudflare Pages has none, so there (it sets CF_PAGES)
// this installs rustup first, with only the toolchain rust-toolchain.toml
// pins and the WebAssembly target, as site/scripts/build-wasm.mjs does.
//
// z3-built.wasm is about 40 MB, and Cloudflare Pages serves no file over
// 25 MiB, so it is copied as two halves that the z3 worker joins. Each
// keeps the .wasm extension, so Cloudflare compresses it, and the version
// in its name lets browsers keep it for good.

import { execFileSync, spawnSync } from 'node:child_process';
import { copyFileSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { delimiter, join } from 'node:path';

const here = new URL('../', import.meta.url).pathname;
const repo = new URL('../../', import.meta.url).pathname;
const target = 'wasm32-unknown-unknown';
const run = (program, args, env = process.env) =>
	execFileSync(program, args, { cwd: repo, stdio: 'inherit', env });
const found = (program) => spawnSync(program, ['--version'], { stdio: 'ignore' }).status === 0;

const env = { ...process.env };
if (!found('cargo')) {
	if (!process.env.CF_PAGES) {
		console.error('The playground needs Rust to build. Install it with rustup: https://rustup.rs');
		process.exit(1);
	}
	const installer = execFileSync('curl', ['--proto', '=https', '--tlsv1.2', '-sSf', 'https://sh.rustup.rs']);
	execFileSync('sh', ['-s', '--', '-y', '--profile', 'minimal', '--default-toolchain', 'none'], {
		input: installer,
		stdio: ['pipe', 'inherit', 'inherit'],
	});
	env.PATH = join(homedir(), '.cargo', 'bin') + delimiter + env.PATH;
	const channel = readFileSync(join(repo, 'rust-toolchain.toml'), 'utf8').match(/^channel = "(.+)"/m)[1];
	run('rustup', ['toolchain', 'install', channel, '--profile', 'minimal', '--target', target], env);
	env.RUSTUP_TOOLCHAIN = channel;
} else if (found('rustup')) {
	// Does nothing when the target is there already.
	run('rustup', ['target', 'add', target]);
}
// One build each, so neither crate's features change the other's module.
for (const crate of ['entail-web', 'entail-play']) {
	run('cargo', ['build', '--release', '--package', crate, '--target', target], env);
}
// Cargo's own answer, so a target folder set by a relative
// CARGO_TARGET_DIR, CARGO_BUILD_TARGET_DIR, or a cargo config is found.
const metadata = execFileSync('cargo', ['metadata', '--format-version', '1', '--no-deps'], {
	cwd: repo,
	env,
	maxBuffer: 64 * 1024 * 1024,
});
const { target_directory } = JSON.parse(metadata.toString());
mkdirSync(join(here, 'src/wasm'), { recursive: true });
for (const name of ['entail_web', 'entail_play']) {
	copyFileSync(join(target_directory, target, 'release', `${name}.wasm`), join(here, `src/wasm/${name}.wasm`));
}

const z3 = join(here, 'node_modules/z3-solver');
const { version } = JSON.parse(readFileSync(join(z3, 'package.json'), 'utf8'));
const out = join(here, 'public/z3');
rmSync(out, { recursive: true, force: true });
mkdirSync(out, { recursive: true });
copyFileSync(join(z3, 'build/z3-built.js'), join(out, `z3-built-${version}.js`));
const wasm = readFileSync(join(z3, 'build/z3-built.wasm'));
const half = Math.ceil(wasm.length / 2);
const parts = [wasm.subarray(0, half), wasm.subarray(half)].map((bytes, i) => {
	const name = `z3-built-${version}-${i}.wasm`;
	writeFileSync(join(out, name), bytes);
	return name;
});
// What the z3 worker loads, by name.
writeFileSync(join(out, 'files.json'), JSON.stringify({ version, script: `z3-built-${version}.js`, parts }));

// The notices the page links to, from the z3 and D2.js it ships.
const licenses = join(here, 'public/licenses');
rmSync(licenses, { recursive: true, force: true });
const notices = { z3: ['LICENSE.txt'], d2: ['LICENSE.txt', 'THIRD_PARTY_NOTICES.txt'] };
const packages = { z3, d2: join(here, 'node_modules/@d2lang/d2') };
for (const [name, files] of Object.entries(notices)) {
	mkdirSync(join(licenses, name), { recursive: true });
	for (const file of files) copyFileSync(join(packages[name], file), join(licenses, name, file));
}
