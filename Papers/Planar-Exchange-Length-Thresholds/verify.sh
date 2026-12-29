#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
test "$(lean --version | grep -o 'version 4\.19\.0')" = 'version 4.19.0'
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
(cd checks/planar
 node verify.js > "$tmp/planar.json"
 diff -u verification.json "$tmp/planar.json"
 node prism-audit.js > "$tmp/prism.json"
 diff -u prism-audit.json "$tmp/prism.json")
(cd checks/cube
 node verify.js > "$tmp/cube.json"
 diff -u verification.json "$tmp/cube.json"
 node independent.js > "$tmp/independent.json"
 diff -u independent.json "$tmp/independent.json"
 python3 -B wiring-audit.py > "$tmp/wiring.json"
 diff -u wiring-audit.json "$tmp/wiring.json")
for module in CubeAudit LengthAudit; do
  lean -j1 -DwarningAsError=true "lean/$module.lean" > "$tmp/$module.txt"
  diff -u "lean/$module.txt" "$tmp/$module.txt"
done
echo "All exact finite checks and scoped Lean certificates passed."
