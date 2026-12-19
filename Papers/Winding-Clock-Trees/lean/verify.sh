#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
version="$("$LEAN" --version)"
echo "$version"
[[ "$version" == 'Lean (version 4.19.0,'* ]] || { echo 'Expected Lean 4.19.0' >&2; exit 1; }
if grep -nE '\b(sorry|sorryAx|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern)\b' ./*.lean; then
  echo 'Disallowed proof shortcut or declaration' >&2
  exit 1
fi
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
while IFS= read -r module; do
  echo "== $module.lean =="
  "$LEAN" -j1 -DwarningAsError=true -o "$build/$module.olean" "$module.lean" < /dev/null
done < modules.txt
