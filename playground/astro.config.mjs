// @ts-check
import { defineConfig } from 'astro/config';

// z3's threads need SharedArrayBuffer, which browsers give only to a page
// that is cross-origin isolated. public/_headers sends these on Cloudflare
// Pages. The dev server takes them from this plugin, which reaches every
// response, Astro's pages included, as Vite's `server.headers` does not;
// `astro preview` takes them from `preview.headers`.
const isolated = {
	name: 'cross-origin-isolated',
	/** @param {{ middlewares: { use: Function } }} server */
	configureServer(server) {
		server.middlewares.use(isolate);
	},
};

/** @type {(req: unknown, res: import('node:http').ServerResponse, next: () => void) => void} */
function isolate(_req, res, next) {
	res.setHeader('Cross-Origin-Opener-Policy', 'same-origin');
	res.setHeader('Cross-Origin-Embedder-Policy', 'require-corp');
	next();
}

export default defineConfig({
	// The public address, for canonical links.
	site: 'https://play.entail.fgdlabs.com',
	server: { port: 4323 },
	vite: {
		plugins: [isolated],
		preview: {
			headers: {
				'Cross-Origin-Opener-Policy': 'same-origin',
				'Cross-Origin-Embedder-Policy': 'require-corp',
			},
		},
		worker: { format: 'es' },
	},
});
