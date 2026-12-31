// @ts-check
import { readFileSync } from 'node:fs';
import { defineConfig } from 'astro/config';
import starlight from '@astrojs/starlight';

// The editors' TextMate grammar, so code on the site is coloured exactly as
// in VS Code and JetBrains IDEs.
const entail = JSON.parse(
	readFileSync(new URL('../editors/entail/syntaxes/entail.tmLanguage.json', import.meta.url), 'utf8'),
);

// The developer portal, in portal/, which `npm run dev` there serves on
// port 4322. Set ENTAIL_PORTAL_URL to its public address when you deploy.
const portal = process.env.ENTAIL_PORTAL_URL ?? 'http://localhost:4322/';

export default defineConfig({
	// The public address, for canonical links and the sitemap.
	site: 'https://entail.fgdlabs.com',
	integrations: [
		starlight({
			title: 'entail',
			description:
				'Write requirements in a strict EARS language, check them as you type, and prove with Z3 that a system can meet them all.',
			customCss: ['./src/styles/custom.css'],
			social: [{ icon: 'open-book', label: 'Contributing', href: portal }],
			components: { SocialIcons: './src/components/SiteLinks.astro' },
			expressiveCode: {
				shiki: { langs: [entail] },
				// Requirements are long single lines, so wrap them. Diagnostics
				// draw boxes and arrows by column, so `text` blocks scroll instead.
				defaultProps: { wrap: true, overridesByLang: { text: { wrap: false } } },
			},
			sidebar: [
				{
					label: 'Start here',
					items: ['start/introduction', 'start/install', 'start/quickstart'],
				},
				{
					label: 'Writing specs',
					items: [
						'guides/requirements',
						'guides/steps',
						'guides/ontology',
						'guides/instances',
						'guides/projects',
						'guides/products',
					],
				},
				{
					label: 'Verifying',
					items: ['verify/overview', 'verify/conflicts', 'verify/trees'],
				},
				{
					label: 'Tools',
					items: [
						{ label: 'Online editor', link: '/editor/' },
						'tools/editors',
						'tools/diagrams',
						'tools/projects',
					],
				},
				{
					label: 'Reference',
					items: ['reference/cli', 'reference/config', 'reference/json', 'reference/language'],
				},
				{
					label: 'Background',
					items: ['background/event-b'],
				},
			],
		}),
	],
});
