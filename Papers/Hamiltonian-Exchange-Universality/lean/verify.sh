#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
pin="$(<lean-toolchain)"
version="$("$LEAN" --version)"
echo "$version"
if [[ "$version" != "Lean (version ${pin#leanprover/lean4:v},"* ]]; then
  echo "Expected $pin" >&2
  exit 1
fi
if grep -nE '\b(sorry|sorryAx|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern)\b' ./*.lean; then
  echo "Disallowed proof shortcut or declaration" >&2
  exit 1
fi

modules=(Walk Circuits Blocks Product Options Completion Violations Representation
         Selector Words Guards Segment Ladder Peak Detours Weighted Bypass
         Wiring Indexing Routes Factors Readout Components Physical Host Incidence EdgeSets
         Size LadderCNF Exponential WordCNF Splice Projection Padding OptionCycles FixedCeiling
         GraphTests Midpoints Stack Membership Addresses Work ClauseWriter Lookup Compile
         EdgeWriter Tables Labels Rename Instances Construction Growth Packets Binary
         TwoStack Transfer
         BitMachine BitPairs BitControl BitCost BitLoop BitScan BitCases BitRead BitPacket
         BitArithmetic BitLists BitTests BitDispatch BitEvaluate BitTrace BitMembership
         BitWrite BitFormula BitIndex BitWires BitEdges BitGraph Examples
         WrochnaRewrite WrochnaLists WrochnaGates WrochnaProjection WrochnaWords
         WrochnaStream WrochnaTransfer WrochnaMachine WrochnaRun WrochnaCount
         WrochnaPadding WrochnaInterpreter WrochnaVirtual WrochnaControl
         WrochnaLookup WrochnaSimulation WrochnaLoader WrochnaTable Wrochna
         SiteGroups CyclicSites TableLayout HostLayout ShortMoves BitGenerator BitCompleteness
         SeamMetric SeamRows SeamJoin SeamCheck SeamDevices SeamAtlas SeamFactors SeamLengths SeamCable
         SeamChain SeamDistance SeamRoutes SeamMirror SeamTap)
build="$(mktemp -d)"
cleanup() {
  for module in "${modules[@]}"; do rm -f "$build/$module.olean"; done
  rm -f "$build/Fixtures.lean" "$build/log"
  rmdir "$build"
}
trap cleanup EXIT
export LEAN_PATH="$build"
for module in "${modules[@]}"; do
  echo "== $module.lean =="
  "$LEAN" -j1 -DwarningAsError=true -o "$build/$module.olean" "$module.lean" | tee -a "$build/log"
done

# Check that the finite Lean certificates still refer to the constructor's edges.
python3 -B - > "$build/Fixtures.lean" <<'PY'
import sys
sys.path.insert(0, "..")
sys.path.insert(0, "../../Exponential-Seam-Traces")
from construction import build
from chain import CABLE, DOUBLER, DRIVER, PATHS, RING, START, edge

print("import Bypass\nimport SeamCable\nnamespace Exchange.Fixtures\nset_option maxRecDepth 4096")
unit = build([(1,)], depth=0)
parts = unit.connectors, *unit.variables[0]
if unit.edges != frozenset().union(*parts):
    sys.exit("Unexpected edge set for the unit clause")
for name, edges in zip(("wires", "zero", "one"), parts, strict=True):
    print(f"theorem {name} : Blocks.{name} = {sorted(edges)} := by decide")
    print(f"#print axioms {name}")
g = build([(1, -2), (-1, 2)])
for name, edges in (("graph", g.edges), ("start", g.factor((0, 0))),
                    ("mixed", g.factor((1, 0))), ("goal", g.factor((1, 1)))):
    if not all(0 <= u < v < 176 for u, v in edges):
        sys.exit("Invalid labelled edge for the 176-vertex certificate")
    print(f"theorem {name} : Bypass.mask Bypass.{name} = Bypass.mask {sorted(edges)}"
          " := by decide +kernel")
    print(f"#print axioms {name}")

print("open Seam")
for name, piece, states in (("Driver", DRIVER, START), ("Rotor", DOUBLER, RING)):
    edges = sorted(piece.switches()) + piece.wires
    ids = {e: i for i, e in enumerate(edges)}
    if len(ids) != len(edges):
        sys.exit("Repeated edge in a seam core")
    masks = [sum(1 << ids[e] for e in piece.switches(q).union(piece.wires)) for q in states]
    print(f"theorem seam{name} :")
    for color, side in (("white", 1), ("black", 0)):
        rows = [[i for i, e in enumerate(edges) if v in e] for v in range(side, piece.order, 2)]
        print(f"  {name}.g.{color}.Perm {rows} ∧")
    for side, port in enumerate(("out",) if piece == DRIVER else ("out", "inp")):
        v, ns = piece.port(side)
        print(f"  List.ofFn {name}.{port} = {[ids[edge(v, u)] for u in ns]} ∧")
    print(f"  {name}.wires = {[ids[e] for e in piece.wires]} ∧")
    if piece == DRIVER:
        mid = sum(1 << ids[e] for e in piece.switches((0, 1, 0)).union(piece.wires))
        print(f"  (∀ i, Driver.middle i = Check.read {mid} i) ∧")
        print(f"  List.ofFn Driver.code = {masks} := by decide +kernel")
    else:
        print(f"  (pairs 3 4).map Rotor.code = {masks} := by decide +kernel")
    print(f"#print axioms seam{name}")

# Adapter IDs 0,1 are the unchanged options and 2,3 are the two connectors.
rows = [[4+i for i, e in enumerate(sorted(CABLE)) if v in e] for v in range(6)]
rows[0].insert(0, 2)
rows[1].insert(0, 3)
paths = [sum(1 << (4+i) for i, e in enumerate(sorted(CABLE)) if e in p) for p in PATHS]
tags = [next(i for i, v in enumerate((0, 2, 4)) if edge(v, 3) not in p) for p in PATHS]
print("theorem seamCable :")
print(f"  Cable.adapter.white = {[[0, 1, 3]] + rows[::2]} ∧")
print(f"  Cable.adapter.black = {rows[1::2]} ∧ Cable.adapter.cap = [0,1,2] ∧")
print(f"  List.ofFn Cable.tap = {rows[3]} ∧ List.ofFn Cable.tag = {tags} ∧")
print(f"  (pairs 2 4).map Cable.code = {[p+c for c in (14,13) for p in paths]} := by decide +kernel")
print("#print axioms seamCable")
print("end Exchange.Fixtures")
PY
echo "== Fixtures.lean (generated from construction.py and chain.py) =="
"$LEAN" -j1 -DwarningAsError=true --stdin < "$build/Fixtures.lean" | tee -a "$build/log"

python3 - "$build" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

build = Path(sys.argv[1])
modules = sys.argv[2:]
files = list(Path(".").glob("*.lean"))
if sorted(modules) != sorted(f.stem for f in files):
    sys.exit("The module list must include each Lean source exactly once")
reports = (build / "log").read_text().splitlines()
expected = sum(f.read_text().count("#print axioms ") for f in [*files, build / "Fixtures.lean"])
if not reports or len(reports) != expected:
    sys.exit(f"Expected {expected} axiom reports, received {len(reports)} lines")
for line in reports:
    m = re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
    if not m or (m[1] and not set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}):
        sys.exit(f"Unexpected axiom report: {line}")
print(f"Validated {len(reports)} axiom reports.")
PY
