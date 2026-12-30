#!/bin/sh
# Installs an entail release, with the z3 5.5.0 that `entail verify` runs,
# on macOS or Linux:
#
#   curl -fsSL https://github.com/Fortis-Green-Digital/entail/releases/latest/download/install.sh | sh
#   curl -fsSL https://github.com/Fortis-Green-Digital/entail/releases/download/v0.1.1/install.sh | sh -s -- --version 0.1.1
#
# It downloads the archive for this machine, checks it against the
# release's SHA256SUMS, unpacks it into PREFIX/share/entail/VERSION, and
# links PREFIX/bin/entail to it. It needs curl, tar, and no root.

set -eu

repo=${ENTAIL_REPO:-Fortis-Green-Digital/entail}
version=latest
prefix=${ENTAIL_PREFIX:-$HOME/.local}

usage() {
	cat <<EOF
Usage: install.sh [--version VERSION] [--prefix PREFIX]

  --version VERSION  the release to install, such as 0.1.0 (default: the latest)
  --prefix PREFIX    where to install (default: \$ENTAIL_PREFIX, else ~/.local);
                     the binary goes in PREFIX/bin
EOF
}

fail() {
	echo "entail install: $*" >&2
	exit 1
}

while [ $# -gt 0 ]; do
	case $1 in
	--version)
		[ $# -ge 2 ] || fail "--version needs a version, such as 0.1.0"
		version=${2#v}
		shift 2
		;;
	--prefix)
		[ $# -ge 2 ] || fail "--prefix needs a folder"
		prefix=$2
		shift 2
		;;
	-h | --help)
		usage
		exit 0
		;;
	*)
		usage >&2
		fail "unknown argument: $1"
		;;
	esac
done

os=$(uname -s)
arch=$(uname -m)
case $os in
Linux)
	case $arch in
	x86_64 | amd64) target=x86_64-unknown-linux-musl ;;
	aarch64 | arm64) target=aarch64-unknown-linux-musl ;;
	*) fail "no build for Linux on $arch" ;;
	esac
	;;
Darwin)
	# A shell under Rosetta reports x86_64 on Apple silicon.
	if [ "$arch" = x86_64 ] && [ "$(sysctl -n sysctl.proc_translated 2>/dev/null)" = 1 ]; then
		arch=arm64
	fi
	case $arch in
	arm64) target=aarch64-apple-darwin ;;
	x86_64) target=x86_64-apple-darwin ;;
	*) fail "no build for macOS on $arch" ;;
	esac
	# z3's macOS builds need macOS 13.
	major=$(sw_vers -productVersion | cut -d. -f1)
	[ "$major" -ge 13 ] || fail "entail needs macOS 13 or later"
	;;
*) fail "no build for $os; entail runs on macOS and Linux" ;;
esac

command -v curl >/dev/null 2>&1 || fail "needs curl"
if command -v sha256sum >/dev/null 2>&1; then
	sha256() { sha256sum "$1" | cut -d' ' -f1; }
elif command -v shasum >/dev/null 2>&1; then
	sha256() { shasum -a 256 "$1" | cut -d' ' -f1; }
else
	fail "needs sha256sum or shasum"
fi

# ENTAIL_DOWNLOAD_URL replaces the release's address, for a mirror.
if [ -n "${ENTAIL_DOWNLOAD_URL:-}" ]; then
	base=$ENTAIL_DOWNLOAD_URL
elif [ "$version" = latest ]; then
	base=https://github.com/$repo/releases/latest/download
else
	base=https://github.com/$repo/releases/download/v$version
fi

archive=entail-$target.tar.gz
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT INT TERM

echo "Downloading $base/$archive"
curl -fsSL -o "$tmp/$archive" "$base/$archive" || fail "cannot download $base/$archive"
curl -fsSL -o "$tmp/SHA256SUMS" "$base/SHA256SUMS" || fail "cannot download $base/SHA256SUMS"
expected=$(awk -v name="$archive" '$2 == name { print $1 }' "$tmp/SHA256SUMS")
[ -n "$expected" ] || fail "SHA256SUMS lists no $archive"
[ "$(sha256 "$tmp/$archive")" = "$expected" ] || fail "$archive does not match its SHA-256 in SHA256SUMS"

tar -xzf "$tmp/$archive" -C "$tmp"
unpacked=$tmp/entail-$target
installed=$("$unpacked/bin/entail" --version) || fail "the downloaded entail does not run on this machine"
installed=${installed#entail }
if [ "$version" != latest ] && [ "$installed" != "$version" ]; then
	fail "asked for $version, but the archive holds $installed"
fi
"$unpacked/libexec/entail/z3" --version >/dev/null || fail "the downloaded z3 does not run on this machine"

dest=$prefix/share/entail/$installed
mkdir -p "$prefix/share/entail" "$prefix/bin"
rm -rf "$dest"
mv "$unpacked" "$dest"
ln -sf "$dest/bin/entail" "$prefix/bin/entail.new"
mv -f "$prefix/bin/entail.new" "$prefix/bin/entail"

echo "Installed entail $installed in $dest, linked from $prefix/bin/entail"
case :$PATH: in
*:"$prefix/bin":*) ;;
*) echo "Add $prefix/bin to PATH, for example: export PATH=\"$prefix/bin:\$PATH\"" ;;
esac
