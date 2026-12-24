#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN_BIN=${LEAN_BIN:-lean}
"$LEAN_BIN" --version | grep 'version 4.19.0'
"$LEAN_BIN" -j1 -DwarningAsError=true SplitCycles.lean | diff -u LeanVerification.txt -
"$LEAN_BIN" -j1 -DwarningAsError=true Separator.lean | diff -u SeparatorLeanVerification.txt -
python3 -I -B audit_split.py | diff -u verification.log -
python3 -I -B separator_audit.py | diff -u separator_verification.log -
