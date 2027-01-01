#!/usr/bin/env bash
# Redraws the diagrams the user docs show, into site/src/assets/diagrams/:
# for each file listed below, the D2 text `entail diagram --solve` writes for
# that example, and the SVG that D2 renders from it, in its light theme.
# Commit both. Run it after changing an example, libs/diagram, how
# libs/verify formalizes requirements or answers can_move, or how a product
# is scoped; nothing in npm, Cargo, or the hook runs it.
#
# It needs z3 5.5.0 and D2 0.12.2 on PATH, as SETUP.md installs them, and
# refuses any other: another Z3 can find other steps, which changes the
# requirements on each label, and another D2 lays the diagrams out
# differently. It ignores ENTAIL_Z3 and D2's environment variables for the
# same reason. The playground's @d2lang/d2 bundles the same D2, so the
# playground draws these diagrams alike; change its pin together with this.
# It replaces the committed files only once every one renders.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."

Z3_VERSION="Z3 version 5.5.0"
D2_VERSION=v0.12.2
if [[ "$(z3 --version 2>/dev/null)" != "$Z3_VERSION "* ]]; then
  echo "error: render-diagrams.sh needs z3 5.5.0 on PATH; SETUP.md says how to install it" >&2
  exit 1
fi
if [ "$(d2 --version 2>/dev/null)" != "$D2_VERSION" ]; then
  echo "error: render-diagrams.sh needs d2 $D2_VERSION on PATH; SETUP.md says how to install it" >&2
  exit 1
fi
unset ENTAIL_Z3
for name in $(compgen -e | grep '^D2_' || true); do
  unset "$name"
done

# Each example, with the files of it the docs show.
diagrams=(
  "access User.states.d2"
  "drive ontology.d2"
  "lifts Car.states.d2 Car.steps.d2"
  "thermostat ontology.d2 Thermostat.states.d2 Thermostat.with-display.steps.d2"
)

cargo build --quiet --release -p entail
entail="$PWD/target/release/entail"
out="$PWD/site/src/assets/diagrams"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for entry in "${diagrams[@]}"; do
  read -r example files <<<"$entry"
  (cd "examples/$example" && "$entail" diagram --solve --out "$work/all/$example" >/dev/null)
  mkdir -p "$work/new/$example"
  for file in $files; do
    cp "$work/all/$example/$file" "$work/new/$example/$file"
    # D2 prints `success:` on stderr for every file; keep everything else.
    d2 --layout dagre --theme 0 --pad 24 "$work/new/$example/$file" "$work/new/$example/${file%.d2}.svg" \
      2> >(grep -v '^success:' >&2)
  done
done
rm -rf "$out"
mv "$work/new" "$out"
find site/src/assets/diagrams -name '*.svg' | sort
