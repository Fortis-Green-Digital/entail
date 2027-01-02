// Files in and out of the playground. An upload, whether files, a dropped
// folder, or a zip, becomes a list of project files: where an
// `entail.toml` is, the files under its folder keep their paths from it,
// as on disk, and only those `entail check` would find are kept; otherwise
// each `.entail` file goes to `ontology/` or `specs/` by its extension,
// unless it is there already. Every file left out or renamed is reported. A download of a
// whole project is a zip of one folder, laid out as `entail check` reads
// a project, so it checks unchanged once unzipped.

import { strToU8, unzipSync, zipSync } from 'fflate';
import type { File } from './checker';

/** The most one file, and one project, may hold, so localStorage keeps them. */
export const FILE_LIMIT = 512 * 1024;
export const PROJECT_LIMIT = 2 * 1024 * 1024;

/** A file from an upload, by its path within it. */
export interface Entry {
	path: string;
	bytes: Uint8Array;
}

/** What an upload holds: the project files, why any other file was left out, and which were renamed. */
export interface Upload {
	files: File[];
	skipped: string[];
	renamed: string[];
}

/** `path` under a name `taken` lacks, as `specs/door_2.spec.entail` for `specs/door.spec.entail`. */
export function fresh(path: string, taken: Set<string>): string {
	const end = ['.onto.entail', '.spec.entail', '.entail', '.toml'].find((e) => path.endsWith(e)) ?? '';
	const stem = path.slice(0, path.length - end.length);
	for (let n = 2; ; n += 1) {
		const name = `${stem}_${n}${end}`;
		if (!taken.has(name)) return name;
	}
}

/** `n` bytes in KB, or in MB from 1 MB up. */
const kb = (n: number) => (n < 1024 * 1024 ? `${Math.round(n / 1024)} KB` : `${Math.round(n / 1024 / 1024)} MB`);

/** `path` with `/` between its parts, or none if it climbs out, is hidden, or is empty. */
function clean(path: string): string | undefined {
	const parts = path.replaceAll('\\', '/').split('/').filter((part) => part !== '' && part !== '.');
	if (parts.some((part) => part === '..' || part.startsWith('.') || part === '__MACOSX')) return undefined;
	return parts.join('/') || undefined;
}

/** The entries of `zip`, leaving out folders and any file over the limit. */
export function unzip(name: string, zip: Uint8Array, skipped: string[]): Entry[] {
	let files: Record<string, Uint8Array>;
	try {
		files = unzipSync(zip, {
			filter: (file) => {
				if (file.originalSize <= FILE_LIMIT) return true;
				skipped.push(`${name}: ${file.name} is over ${kb(FILE_LIMIT)}`);
				return false;
			},
		});
	} catch {
		skipped.push(`${name} is not a zip that can be read`);
		return [];
	}
	return Object.entries(files)
		.filter(([path]) => !path.endsWith('/'))
		.map(([path, bytes]) => ({ path, bytes }));
}

/** Whether `path` is a file a project holds: an `.entail` file or `entail.toml`. */
const wanted = (path: string) => path.endsWith('.entail') || path === 'entail.toml' || path.endsWith('/entail.toml');

/** Whether `entail check` finds the file at `placed`, a path from the project's folder. */
const found = (placed: string) =>
	placed === 'entail.toml' || placed.startsWith('specs/') || placed.startsWith('ontology/');

/** The project files in `entries`, placed as the top of this module says. */
export function place(entries: Entry[], skipped: string[]): Upload {
	const kept: Entry[] = [];
	for (const entry of entries) {
		const path = clean(entry.path);
		// Some Windows zip tools write `\` between folders.
		const raw = entry.path.replaceAll('\\', '/');
		if (raw.toLowerCase().endsWith('.zip')) skipped.push(`${entry.path}: a zip inside a zip is not opened`);
		else if (!wanted(raw)) continue;
		else if (!path) skipped.push(`${entry.path} is in a hidden folder, or outside the upload`);
		else kept.push({ ...entry, path });
	}
	// The shallowest `entail.toml` marks the project's folder.
	const settings = kept
		.map((e) => e.path)
		.filter((p) => p === 'entail.toml' || p.endsWith('/entail.toml'))
		.sort((a, b) => a.split('/').length - b.split('/').length)[0];
	const root = settings?.slice(0, -'entail.toml'.length);
	const decoder = new TextDecoder('utf-8', { fatal: true });
	const files = new Map<string, string>();
	const renamed: string[] = [];
	for (const { path, bytes } of kept) {
		let placed: string;
		if (root !== undefined) {
			if (!path.startsWith(root)) {
				skipped.push(`${path} is outside the project folder, the one that holds ${root}entail.toml`);
				continue;
			}
			placed = path.slice(root.length);
			if (!found(placed)) {
				skipped.push(`${path} is outside specs/ and ontology/, where entail check finds files`);
				continue;
			}
		} else {
			const name = path.slice(path.lastIndexOf('/') + 1);
			const inside = path.match(/(?:^|\/)((?:ontology|specs)\/.+)$/)?.[1];
			placed = inside ?? (name.endsWith('.onto.entail') ? `ontology/${name}` : `specs/${name}`);
			// Loose files from two folders can land on one path.
			if (files.has(placed)) {
				const taken = fresh(placed, new Set(files.keys()));
				renamed.push(`Added ${path} as ${taken}: another uploaded file took ${placed}.`);
				placed = taken;
			}
		}
		if (bytes.length > FILE_LIMIT) {
			skipped.push(`${placed} is over ${kb(FILE_LIMIT)}`);
			continue;
		}
		try {
			// The editor keeps `\n` alone, as Windows files may not.
			files.set(placed, decoder.decode(bytes).replace(/\r\n?/g, '\n'));
		} catch {
			skipped.push(`${placed} is not UTF-8 text`);
		}
	}
	return { files: [...files].map(([path, text]) => ({ path, text })), skipped, renamed };
}

/** A file the reader chose or dropped, by its path within what they chose. */
export interface Chosen {
	path: string;
	file: globalThis.File;
}

/** What a file input gives, with a folder's files named by their paths in it. */
export const chosen = (files: FileList): Chosen[] =>
	[...files].map((file) => ({ path: file.webkitRelativePath || file.name, file }));

/** Every file `entry` is or holds, by its path from the drop. */
async function walk(entry: FileSystemEntry): Promise<Chosen[]> {
	if (entry.isFile) {
		const file = await new Promise<globalThis.File>((resolve, reject) =>
			(entry as FileSystemFileEntry).file(resolve, reject),
		);
		return [{ path: entry.fullPath.replace(/^\//, ''), file }];
	}
	const reader = (entry as FileSystemDirectoryEntry).createReader();
	const found: Chosen[] = [];
	// Each read returns a batch, and an empty one at the end.
	for (;;) {
		const batch = await new Promise<FileSystemEntry[]>((resolve, reject) => reader.readEntries(resolve, reject));
		if (batch.length === 0) return found;
		for (const child of batch) found.push(...(await walk(child)));
	}
}

/** The files a drop holds, with folders opened and each file named by its path. */
export async function dropped(data: DataTransfer): Promise<Chosen[]> {
	// Entries must be taken while the drop event runs, before any await.
	const entries = [...data.items].map((item) => item.webkitGetAsEntry?.()).filter((e) => e != null);
	if (entries.length === 0) return chosen(data.files);
	return (await Promise.all(entries.map(walk))).flat();
}

/** The project files in `chosen`, with each zip opened. */
export async function read(files: Chosen[]): Promise<Upload> {
	const skipped: string[] = [];
	const entries: Entry[] = [];
	for (const { path, file } of files) {
		if (path.toLowerCase().endsWith('.zip')) {
			const inner = unzip(file.name, new Uint8Array(await file.arrayBuffer()), skipped);
			// A zip's files sit in the folder the zip was dropped in.
			const folder = path.slice(0, path.lastIndexOf('/') + 1);
			entries.push(...inner.map((e) => ({ ...e, path: folder + e.path })));
		} else if (file.size > FILE_LIMIT && wanted(path)) {
			skipped.push(`${path} is over ${kb(FILE_LIMIT)}`);
		} else if (wanted(path)) {
			entries.push({ path, bytes: new Uint8Array(await file.arrayBuffer()) });
		}
	}
	const upload = place(entries, skipped);
	if (entries.length === 0 && skipped.length === 0) {
		upload.skipped.push('nothing to add: choose .entail files, entail.toml, a folder, or a zip');
	}
	return upload;
}

/** Whether `files` fit the project limit. */
export function fits(files: File[]): boolean {
	const encoder = new TextEncoder();
	return files.reduce((n, f) => n + encoder.encode(f.text).length, 0) <= PROJECT_LIMIT;
}
export const projectLimit = kb(PROJECT_LIMIT);

/** `files` as a zip of the folder `name`. */
export function zip(name: string, files: File[]): Uint8Array {
	return zipSync(Object.fromEntries(files.map((f) => [`${name}/${f.path}`, strToU8(f.text)])));
}

/** Saves `data` as a download named `name`. */
export function save(name: string, data: Uint8Array | string, type: string) {
	const link = document.createElement('a');
	link.href = URL.createObjectURL(new Blob([data as BlobPart], { type }));
	link.download = name;
	link.click();
	// The click starts the download before this runs.
	setTimeout(() => URL.revokeObjectURL(link.href), 0);
}
