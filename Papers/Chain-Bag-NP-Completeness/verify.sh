#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.19.0'
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true NPCompleteness.lean > "$tmp/lean.txt"
diff -u LeanVerification.txt "$tmp/lean.txt"
python3 -I -B audit_np_completeness.py > "$tmp/audit.txt"
diff -u verification.log "$tmp/audit.txt"
node independent_lift.js > "$tmp/lift.txt"
diff -u independent_lift.log "$tmp/lift.txt"
echo 'All Lean, Python and independent JavaScript checks passed.'
