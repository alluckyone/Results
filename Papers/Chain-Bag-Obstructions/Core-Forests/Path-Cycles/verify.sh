#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.19.0'
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true PathCycles.lean > "$tmp/path.txt"
diff -u PathCyclesLeanVerification.txt "$tmp/path.txt"
lean -DwarningAsError=true SplitSeparator.lean > "$tmp/split.txt"
diff -u SplitSeparatorLeanVerification.txt "$tmp/split.txt"
python3 -I -B audit_path_cycles.py > "$tmp/audit.txt"
diff -u path_cycles_verification.log "$tmp/audit.txt"
echo 'All Lean and Python checks passed.'
