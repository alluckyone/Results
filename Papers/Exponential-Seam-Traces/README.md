# Exponential seam traces in Hamiltonian cycle reconfiguration

**Aliaksei Bondarionok · Unrefereed preprint, v1 · 18 December 2026**

[Manuscript](exponential-seam-traces.pdf) | [LaTeX](exponential-seam-traces.tex) | [Lean proof map](../Hamiltonian-Exchange-Universality/lean/#exponential-seam-traces) | [Lean transcript](../Hamiltonian-Exchange-Universality/lean/LeanVerification.txt) | [Finite audit](verification.log)

Two tours can agree on **every edge of one shore and the cut**, differing only on two disjoint six-cycles on the other shore. Nevertheless every tour-only route must toggle **each of the three cut edges** at least $2^{h+1}$ times. If a spanning factor with two components is allowed, two moves suffice without touching the cut.

A move requires the symmetric difference to be one nonempty alternating cycle, without a length cap. For each $h\ge0$, both graphs below are simple bipartite cubic graphs on $200h+146$ vertices. The cut separates equal shores of $100h+73$ vertices. The endpoints omit edge 0 at both ends. The minimum cut trace is $2^h$ repetitions of `1,2,0` after the initial 0. Even the longest legal tour exchange changes at most 14 edges.

| Construction | Minimum tour moves | Minimum cut changes | Endpoint difference | Height-three certificate |
|---|---:|---:|---|---|
| Left output to right cable (Theorem 1) | $9\cdot2^h-4$ | $3\cdot2^h$ | Two six-cycles, left only | [68 moves and two-move shortcut](tap-3.json) |
| Output to output (Theorem 2) | $15\cdot2^h-8$ | $3\cdot2^h$ | Four six-cycles, two per shore | [112 moves](mirror-3.json) |

**Why the lower bound holds.** The entire reduced tour graph of a driver is a six-state path. A rotor has a twelve-state cycle making two output turns per input turn. With offset $s_i\in\{0,1,2,3\}$ in the input group, the output rank is $r_i=2r_{i-1}+\lceil s_i/2\rceil$; only $r_i\bmod 3$ is visible. Every legal exchange changes a rank by at most one. The marked endpoints have final ranks 0 and $3\cdot2^h$. The proof covers all tours, including arbitrary choices in the cable blocks, not just the displayed routes.

The connected fixed-label sets contract to a path on $5\cdot2^h-1$ vertices. In the reflected join, two tours are reachable from one another **if and only if** they have equal signed differences of the two shore ranks. This gives an actual exterior distinguishing unequal ranks of the same visible color. The path is exponentially long but has a succinct integer description. No general algorithmic space lower bound follows.

## Precisely what was checked

- **End-to-end Lean 4.19.0 in an incidence-row graph model.** [SeamTap](../Hamiltonian-Exchange-Universality/lean/SeamTap.lean) (`Exchange.Seam.balanced_detour`) and [SeamMirror](../Hamiltonian-Exchange-Universality/lean/SeamMirror.lean) (`exponential_seam`) construct the two physical families for every height. The proofs include the literal vertex partitions and cut IDs, shortest lengths and minimum cut and individual-edge activity against arbitrary walks, and the universal 14-edge bound. For Theorem 1 they include equal right restrictions, the two-component intermediate and both distance-two claims. `Graph.Shortcut.split` separates the two length-six moves at every vertex. The same bundle proves the serial metric and diameter, quotient, reflected all-pairs reachability and distance, and the distinguishing context. No search output or external hardness assumption is required.
- **Paper deductions.** These include the explicit bandwidth ordering (at most 203), the rotor-only winding lattice, activity at earlier seams, the full tapped metric outside the chosen right representatives, the reflected component count, the median statement after removing independent cable factors, and the automaton bound. Lean pairs each activity optimum separately with shortest length. Simultaneity for the three edges follows since their lower bounds sum to twice the cut minimum, and every cut change toggles exactly two edges.
- **Finite computation.** [verify.py](verify.py) uses only the complementary-matching and support-connectivity primitives of the [matching helper](matching.py) to recover tour sets and exchanges from edges before comparing with the proposed model. It checks all 1,024 cable patterns, both devices and each single-wire expansion. Reduced chains through height 3 and both joins through height 1 are checked by exhaustive matching search, all-pairs BFS and separate 0/1 searches for label changes and individual edges. In these censuses unexpanded wires are required; only the tapped cable is expanded in the asymmetric join. These are **not** complete enumerations of large expanded graphs.
- **Physical routes.** Fully expanded marked and diameter routes, both shortcut choices and both balanced constructions are checked through height 6. The saved height-three graphs each have 746 vertices and 1,119 edges. Both traces have 24 changes and 16 toggles per cut edge. These replays give upper witnesses; the arbitrary-walk lower bounds come from Lean. Three generated kernel comparisons tie [chain.py](chain.py) to the exact core and adapter data, not to a proof of the Python implementation for all heights.

## Reproduce

From this directory, with Bash and Python 3.10+ (recorded on 3.12.3), no packages and assertions enabled:

```bash
set -eo pipefail
python3 -B verify.py | diff -u verification.log -
python3 -B chain.py | diff -u mirror-3.json -
python3 -B chain.py --tap | diff -u tap-3.json -
```

Each JSON `edges` list indexes undirected edges from zero. Vertices are dense; the first `shore_size` vertices form the left part. `cut` gives ordered edge IDs; `start` and `goal` are selected IDs. Starting at `start`, take the symmetric difference with each entry of `moves` in succession. `shortcut` in the tapped file is an alternative sequence from the same start. The verifier regenerates both files byte for byte and also replays the edge IDs without consulting coordinates.

For the joint Lean build use the official Linux x86-64 Lean 4.19.0 release and bundled Std. `LEAN` may be set to the compiler path. The script starts in an empty build directory and treats warnings as errors.

```bash
set -eo pipefail
cd ../Hamiltonian-Exchange-Universality/lean
bash verify.sh | diff -u LeanVerification.txt -
```

There are 14 new proof modules and 80 named seam reports. The shared build has 119 modules and 500 axiom reports including ten generated comparisons. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.

**Optional discovery replay.** [discover.cpp](discover.cpp) searches for the two desired connectivity tables by swapping wires between paired sites with a decreasing probability of accepting worse scores. The seeds and budgets are fixed. GCC 13.3 with libstdc++ returned the exact printed permutations on attempts 224 and 949; `std::shuffle` can differ between standard libraries. This is neither an exhaustive search nor a verification dependency.

```bash
set -eo pipefail
work="$(mktemp -d)"
g++ -std=c++17 -O3 -Wall -Wextra -Werror discover.cpp -o "$work/discover"
"$work/discover" | diff -u discovery.log -
rm "$work/discover"
rmdir "$work"
```

Build the PDF from this directory with pdfLaTeX (TeX Live with AMS, geometry and hyperref):

```bash
export SOURCE_DATE_EPOCH=1797552000 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error exponential-seam-traces.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error exponential-seam-traces.tex
```

## Research context

The [companion detours paper](../Hamiltonian-Exchange-Universality/) studies exponential total length with a shortcut at ceiling three. This paper requires exponential activity at a specified cut and obtains a shortcut at ceiling two. The explicit rank coordinates give a succinct description despite the exponential trace length.

Unrefereed preprint developed with substantial AI assistance. No priority or complexity-class separation is claimed. Not submitted to arXiv or a journal.
