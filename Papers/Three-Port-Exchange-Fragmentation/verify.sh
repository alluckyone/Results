#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="$(command -v "${LEAN:-lean}")"
"$lean_bin" --version
(
  cd pair
  "$lean_bin" -DwarningAsError=true LeanAuditVerified.lean | diff -u LeanAuditVerified.log -
  python3 -B verify.py | diff -u verify.log -
)
(
  cd fragmentation
  "$lean_bin" -DwarningAsError=true LeanAuditVerified.lean | diff -u LeanAuditVerified.log -
  python3 -B verify.py | diff -u verify.log -
)
(
  cd ceiling-two
  node verify.js | diff -u verify.log -
  node verify_ring.js | diff -u ring.log -
)
printf '%s\n' 'All local kernel and independent finite replay checks passed.'
