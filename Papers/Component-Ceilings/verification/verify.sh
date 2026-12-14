#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
for f in SquareAudit.lean GateAudit.lean ConcreteDetour.lean; do
  echo "=== $f ==="
  lean -DwarningAsError=true "$f"
done
python3 audit_detours.py
python3 check_ring.py
