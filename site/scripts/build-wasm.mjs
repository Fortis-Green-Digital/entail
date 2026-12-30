// Builds the checker, apps/web, as WebAssembly for the online editor and
// copies it to src/editor/entail.wasm, where the page imports it. `npm run
// dev` and `npm run build` run this first.
//
// It needs cargo. Cloudflare Pages has none, so there (it sets CF_PAGES)
// this installs rustup first, with only the toolchain rust-toolchain.toml
// pins and the WebAssembly target, not that file's other components.

import { execFileSync, spawnSync } from 'node:child_process';
import { copyFileSync, readFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { delimiter, join } from 'node:path';

const repo = new URL('../../', import.meta.url).pathname;
const target = 'wasm32-unknown-unknown';
const run = (program, args, env = process.env) =>
	execFileSync(program, args, { cwd: repo, stdio: 'inherit', env });
const found = (program) => spawnSync(program, ['--version'], { stdio: 'ignore' }).status === 0;

const env = { ...process.env };
if (!found('cargo')) {
	if (!process.env.CF_PAGES) {
		console.error('The online editor needs Rust to build. Install it with rustup: https://rustup.rs');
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
run('cargo', ['build', '--release', '--package', 'entail-web', '--target', target], env);
// Cargo's own answer, so a target folder set by a relative
// CARGO_TARGET_DIR, CARGO_BUILD_TARGET_DIR, or a cargo config is found.
const metadata = execFileSync('cargo', ['metadata', '--format-version', '1', '--no-deps'], {
	cwd: repo,
	env,
	maxBuffer: 64 * 1024 * 1024,
});
const { target_directory } = JSON.parse(metadata.toString());
const built = join(target_directory, target, 'release', 'entail_web.wasm');
copyFileSync(built, new URL('../src/editor/entail.wasm', import.meta.url));
