#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-lean}"
LEAN_C_BIN="${LEAN_C_BIN:-leanc}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp lean/*.lean "$tmp/"
(
cd "$tmp"
export LEAN_PATH="$tmp"
"$LEAN_BIN" --version
for mod in DoubleOrder TwoFactors E1Classification; do
  "$LEAN_BIN" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
"$LEAN_BIN" -DwarningAsError=true -o E1Transfer.olean -c E1Transfer.c E1Transfer.lean
"$LEAN_BIN" -DwarningAsError=true E1TransferBridge.lean
"$LEAN_C_BIN" -O3 -o e1transfer E1Transfer.c
./e1transfer
)
node audit142.js
node min-local.js
node min-constructions.js
