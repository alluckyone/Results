#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/Lean"
LEAN="${LEAN:-lean}"
tmp_dir="$(mktemp -d)"
trap 'rm -rf "$tmp_dir"' EXIT
for f in NPCompleteness PlanarIntervals TreeConvex ThreeLeafTrees AntichainWidth; do
  LEAN_PATH="$tmp_dir" "$LEAN" -j1 -DwarningAsError=true -o "$tmp_dir/$f.olean" "$f.lean" >/dev/null
done
LEAN_PATH="$tmp_dir" "$LEAN" -j1 -DwarningAsError=true ParameterizedWidth.lean
