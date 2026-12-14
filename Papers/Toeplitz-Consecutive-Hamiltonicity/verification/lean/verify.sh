#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${LEAN:-}" && -x ../.lean-sdk/lean-4.19.0-linux/bin/lean ]]; then
  LEAN=../.lean-sdk/lean-4.19.0-linux/bin/lean
fi
LEAN="${LEAN:-lean}"
"$LEAN" --version
"$LEAN" --version | grep -q 'version 4\.19\.0'
if grep -nE '\b(sorry|admit|native_decide|axiom|opaque)\b' ./*.lean; then
  echo "Disallowed declaration or placeholder found" >&2; exit 1
fi
build=$(mktemp -d)
log="$build/log"
trap 'rm -rf "$build"' EXIT
for module in ToeplitzAudit ToeplitzCycles ToeplitzGeometry ToeplitzObstruction ToeplitzDiamond ToeplitzPaths ToeplitzLater ToeplitzFill ToeplitzExterior ToeplitzRouting ToeplitzPortLogic ToeplitzPorts ToeplitzCoreBridge ToeplitzAssemble ToeplitzSeed ToeplitzTheorem ToeplitzModelAudit; do
  f="$module.lean"
  echo "== $f =="
  LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" "$LEAN" -DwarningAsError=true -o "$build/$module.olean" "$f" | tee -a "$log"
done
python3 - "$log" <<'PY'
import pathlib,re,sys
allowed={'propext','Classical.choice','Quot.sound'}
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    m=re.search(r'depends on axioms: \[([^\]]*)\]',line)
    if m and not set(m[1].split(', ')) <= allowed:
        sys.exit(f'Unexpected axioms: {line}')
print('Validated all reported axiom sets.')
PY
