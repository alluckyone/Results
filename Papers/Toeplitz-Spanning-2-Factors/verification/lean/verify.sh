#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ! -v LEAN ]]; then LEAN=lean; fi
"$LEAN" --version
"$LEAN" --version | grep -q 'version 4\.19\.0'
if grep -nE '\b(sorry|admit|native_decide|axiom|opaque)\b' ./*.lean; then
  exit 1
fi
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for module in ToeplitzMidpoint ToeplitzDistance ToeplitzSwitch ToeplitzSquareGeometry; do
  echo "== $module =="
  LEAN_PATH="$build" "$LEAN" -DwarningAsError=true -o "$build/$module.olean" "$module.lean" | tee -a "$build/log"
done
python3 - "$build/log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
reports=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
assert reports and all(set(x.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for x in reports)
print(f'Validated {len(reports)} reported axiom sets.')
PY
