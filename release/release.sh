#!/usr/bin/env bash
# Builds entail's release archives on Linux, one per target, each with the
# z3 5.5.0 that `entail verify` runs, and with --publish uploads them to a
# GitHub release for the tag vVERSION, VERSION being apps/cli's version.
#
#   release/release.sh            # build into target/dist/
#   release/release.sh --publish  # build, then create the GitHub release
#
# Needs rustup, zig, cargo-zigbuild, curl, unzip, and npm; --publish also
# needs gh, signed in, and the tag pushed to GitHub. The portal's
# "Releases" page says how to set them up and what to check first.

set -euo pipefail

repo=Fortis-Green-Digital/entail
publish=false
case ${1:-} in
"") ;;
--publish) publish=true ;;
*)
	echo "usage: release/release.sh [--publish]" >&2
	exit 1
	;;
esac

root=$(git rev-parse --show-toplevel)
cd "$root"
version=$(sed -n 's/^version = "\(.*\)"$/\1/p' apps/cli/Cargo.toml)
dist=target/dist
cache=target/dist-cache

if [[ -n $(git status --porcelain) ]]; then
	echo "release: commit or stash your changes first; a release is built from HEAD" >&2
	exit 1
fi
if $publish && ! git tag --points-at HEAD | grep -qx "v$version"; then
	echo "release: tag HEAD v$version and push the tag to GitHub first" >&2
	exit 1
fi

# z3 5.5.0 for each target. Linux takes z3 from the PyPI wheels in z3's own
# release, which need glibc 2.27 (x86_64) or 2.38 (arm64), because z3's
# Linux builds need glibc 2.43. These are the files and sums SETUP.md and
# .agents/setup pin.
z3_url=https://github.com/Z3Prover/z3/releases/download/z3-5.5.0
declare -A z3_asset=(
	[x86_64-unknown-linux-musl]=z3_solver-5.5.0.0-py3-none-manylinux_2_27_x86_64.whl
	[aarch64-unknown-linux-musl]=z3_solver-5.5.0.0-py3-none-manylinux_2_38_aarch64.whl
	[aarch64-apple-darwin]=z3-5.5.0-arm64-osx-13.3.zip
	[x86_64-apple-darwin]=z3-5.5.0-x64-osx-13.3.zip
)
declare -A z3_sha=(
	[x86_64-unknown-linux-musl]=fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060
	[aarch64-unknown-linux-musl]=c5b8e9128dc835a341ab603541e8439af2c8643ee90900f77dc37e8edd6442f4
	[aarch64-apple-darwin]=ee0afc8a316653cf3b81a6aeb715d69fe910b761465d2e9f0d8d42de2e6bc44b
	[x86_64-apple-darwin]=20039fc7c6d9298da5deca1bee8d2f38a5ab820080fbaa9b3df02875f2c286f1
)
targets=(x86_64-unknown-linux-musl aarch64-unknown-linux-musl aarch64-apple-darwin x86_64-apple-darwin)

rm -rf "$dist"
mkdir -p "$dist" "$cache"
rustup target add "${targets[@]}"

for target in "${targets[@]}"; do
	asset=${z3_asset[$target]}
	if [[ ! -f $cache/$asset ]]; then
		curl -fsSL -o "$cache/$asset.part" "$z3_url/$asset"
		mv "$cache/$asset.part" "$cache/$asset"
	fi
	echo "${z3_sha[$target]}  $cache/$asset" | sha256sum --check --quiet
done

for target in "${targets[@]}"; do
	echo "== $target"
	# The macOS builds link against zig's copy of the system libraries, so
	# no Apple SDK is needed; cargo warns that it cannot find one.
	cargo zigbuild --release --locked -p entail --target "$target"
	stage=$dist/stage/entail-$target
	mkdir -p "$stage/bin" "$stage/libexec/entail"
	install -m 755 "target/$target/release/entail" "$stage/bin/entail"
	asset=${z3_asset[$target]}
	case $asset in
	*.whl) member=z3_solver-5.5.0.0.data/data/bin/z3 ;;
	*.zip) member=${asset%.zip}/bin/z3 ;;
	esac
	unzip -q -o -j -d "$dist/stage" "$cache/$asset" "$member"
	install -m 755 "$dist/stage/z3" "$stage/libexec/entail/z3"
	# The wheels carry no licence, so every archive takes the zip's.
	unzip -q -o -p "$cache/${z3_asset[aarch64-apple-darwin]}" z3-5.5.0-arm64-osx-13.3/LICENSE.txt \
		>"$stage/LICENSE-z3.txt"
	cp LICENSE "$stage/LICENSE"
	tar -czf "$dist/entail-$target.tar.gz" -C "$dist/stage" --owner=0 --group=0 --numeric-owner \
		"entail-$target"
done
rm -rf "$dist/stage"

# The editor extension, which starts `entail lsp`.
(cd editors/entail && npm ci --silent && npx --yes @vscode/vsce@3 package --allow-missing-repository -o "../../$dist/entail-vscode.vsix")

cp release/install.sh "$dist/install.sh"
(cd "$dist" && sha256sum -- *.tar.gz *.vsix install.sh >SHA256SUMS)
echo "Built entail $version into $dist:"
ls -l "$dist"

if $publish; then
	# Named, so the release goes to GitHub whichever remote origin is.
	gh release create "v$version" --repo "$repo" --verify-tag --title "entail $version" \
		--generate-notes "$dist"/*
fi
