#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
LEAN="$(command -v "$LEAN")"
"$LEAN" --version | grep -q 'version 4.19.0'
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp ./*.lean "$tmp/"
(
 cd "$tmp"
 export LEAN_PATH="$tmp"
 "$LEAN" --version
 for x in DoubleOrder JumpThree Residues ResidueFamiliesGeneral Windows ClassGapsGeneral TwoFactors ClassTwoFactors; do
   echo "== $x =="
   "$LEAN" -j1 -DwarningAsError=true -o "$x.olean" "$x.lean"
 done
) > "$tmp/build.log"
diff -u clean-build.log "$tmp/build.log"
python3 -I -B classes/classes.py > "$tmp/classes.log"
diff -u classes/classes.log "$tmp/classes.log"
echo 'Lean and Python logs reproduced.'
