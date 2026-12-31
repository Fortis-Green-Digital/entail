// @ts-check
import { readFileSync } from 'node:fs';
import { defineConfig } from 'astro/config';
import starlight from '@astrojs/starlight';

// The editors' TextMate grammar, as in site/, so code here is coloured the
// same way.
const entail = JSON.parse(
	readFileSync(new URL('../editors/entail/syntaxes/entail.tmLanguage.json', import.meta.url), 'utf8'),
);

// The user documentation, in site/, which `npm run dev` there serves on
// port 4321. Set ENTAIL_DOCS_URL to its public address when you deploy.
const docs = process.env.ENTAIL_DOCS_URL ?? 'http://localhost:4321/';

export default defineConfig({
	// The public address, for canonical links and the sitemap.
	site: 'https://portal.entail.fgdlabs.com',
	server: { port: 4322 },
	// site/'s stylesheet lives outside this project.
	vite: { server: { fs: { allow: ['..'] } } },
	integrations: [
		starlight({
			title: 'entail developers',
			description: 'How entail is built: its architecture, its internals, and the checks every change must pass.',
			customCss: ['../site/src/styles/custom.css', './src/styles/custom.css'],
			social: [{ icon: 'open-book', label: 'User docs', href: docs }],
			components: { SocialIcons: './src/components/SiteLinks.astro' },
			expressiveCode: {
				shiki: { langs: [entail] },
				defaultProps: { wrap: true, overridesByLang: { text: { wrap: false } } },
			},
			sidebar: [{ label: 'Overview', link: '/' }, 'architecture', 'internals', 'slots', 'diagrams', 'checks', 'sites', 'releases'],
		}),
	],
});
