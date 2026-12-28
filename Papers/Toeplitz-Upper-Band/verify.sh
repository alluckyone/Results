#!/usr/bin/env bash
# Lean + finite certificate + saved example record checks by default.
# --full rebuilds all decorated maps, verifies their periods, recomputes every
# representative outcome, and reruns the independent 27-order raw-edge audit.
set -euo pipefail
# Assertions are part of the verification; ignore inherited Python optimization.
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
root="$PWD"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
lean_bin="$(command -v "${LEAN:-lean}")"
"$lean_bin" --version
cp Lean/*.lean "$work/"
(
  cd "$work"
  "$lean_bin" -DwarningAsError=true -o UpperBandGuards.olean UpperBandGuards.lean | diff -u "$root/Lean/UpperBandGuards.log" -
  LEAN_PATH=. "$lean_bin" -DwarningAsError=true UpperGapGuards.lean | diff -u "$root/Lean/UpperGapGuards.log" -
)
(
  cd verification
  python3 -B certificate.py | diff -u verification-certificate.log -
)
python3 -B examples/check_examples.py
if [[ "${1:-}" == --full ]]; then
  (
    cd verification
    # Optional independent build shards, limited by available memory.
    for i in 0 1 2 3; do
      python3 -B component_periods.py 5 0 "$work/maps" --shards 4 --shard "$i" --build-only > "$work/shard-$i.log" &
      pids[$i]=$!
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    python3 -B component_periods.py 5 0 "$work/maps"
    python3 -B upper_band_verdicts.py "$work/maps"
    python3 -B certificate.py --replay "$work/maps/verdicts.tsv" | diff -u verification-certificate.log -
  )
  mkdir "$work/examples"
  (cd "$work/examples"; seq 725 751 | xargs -P 4 -n 1 python3 -B "$root/examples/example_frontier.py")
  python3 -B examples/check_examples.py "$work/examples" --all
fi
