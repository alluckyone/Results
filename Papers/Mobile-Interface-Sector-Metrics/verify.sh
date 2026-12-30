#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
"$LEAN" --version
for f in CentralKernel SectorMetricArithmetic TwoHubKernel Cap22AuditKernel; do
  "$LEAN" -j1 -DwarningAsError=true "lean/$f.lean" | diff -u "lean/$f.log" -
done
python3 -B checks/twohub.py | diff -u checks/twohub.log -
python3 -B checks/independent.py | diff -u checks/independent.log -
python3 -B checks/partition_check.py | diff -u checks/partition_check.log -
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
g++ -O3 -std=c++17 checks/gadget.cpp -o "$d/gadget"
"$d/gadget" | diff -u checks/gadget-results.txt -
echo 'All scoped Lean and finite replay checks passed.'
