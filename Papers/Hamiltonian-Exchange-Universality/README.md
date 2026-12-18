# Exponential detours in Hamiltonian cycle reconfiguration

**Aliaksei Bondarionok · Unrefereed preprint, v1 · 18 December 2026**

[Manuscript](hamiltonian-exchanges.pdf) | [LaTeX](hamiltonian-exchanges.tex) | [Lean proofs and scope](lean/) | [Lean transcript](lean/LeanVerification.txt) | [Python transcript](verification.log)

The lead result is an exact finite distance gap: on a bipartite cubic graph with `592h − 112` vertices, a unique shortest tour-only route takes `8 × 2^h − 6` exchanges, versus two when intermediate factors may have three components. The result allows arbitrary-length alternating cycles. Lean checks the distances and uniqueness, and proves the specified-target PSPACE-completeness theorem in a deterministic two-stack model. A separate proof pass found no gap in the fixed-ceiling argument; this is not peer review.

A move changes a spanning 2-factor along **one nonempty alternating cycle of any length**. At ceiling $k$ all states have at most $k$ components. At ceiling one every state is a Hamiltonian cycle (a tour). Without a ceiling, two disjoint difference cycles always take exactly two moves.

## Main results

- **Representation (Theorem 3).** For a CNF with $L$ literal occurrences and $p$ occurring variables, put $W=6L-p$. On $4W$ vertices, a simple bipartite subcubic graph realizes the entire Boolean solution graph as its tour exchange graph. Making the graph cubic at depth $s$ gives $(6s+2)W$ vertices. At each ceiling $1\le k\le s$ the graph of allowed factors is the Boolean cube restricted to at most $\lfloor(k-1)/2\rfloor$ false clauses, times $sW$ independent four-vertex cliques (Cartesian product).
- **Reachability (Theorem 2 and Corollary 9).** For every fixed ceiling, specified-target reachability is PSPACE-complete even for simple bipartite cubic graphs of bounded bandwidth, with a supplied tour and endpoints at the ceiling differing on two cycles. At ceiling one these are two 22-cycles. Reaching *any* tour from two components is also PSPACE-complete at each fixed ceiling of at least two.
- **Distances (Theorem 1).** On $592h-112$ vertices the unique shortest tour route has $8\cdot 2^h-6$ exchanges, versus two if three components are allowed. In the subcubic version the entire tour graph is a path.
- **Peak cost (Section 4).** For tour endpoints, distinguishing peak one from a linear peak is PSPACE-hard on bipartite cubic graphs. With unrestricted distance two, the gap is of order $\sqrt N$ in the cubic case and $N$ in the subcubic case. These growing gaps do not assert bounded bandwidth.

The paper invokes [Wrochna's fixed-digraph word theorem](https://arxiv.org/abs/1405.0847); the Lean proof derives the needed hardness direction independently. The large gaps in Theorem 13 also rely on [Ohsaka's bounded-occurrence reduction](https://arxiv.org/abs/2212.04207) and the proofs of reconfiguration inapproximability by [Guruswami et al.](https://arxiv.org/abs/2312.17140) and [Hirahara and Ohsaka](https://arxiv.org/abs/2401.00474). The exponential distances need no hardness input.

## What Lean proves

For every nonempty signed CNF with nonempty clauses on its occurring variables, Lean constructs the unpadded network and proves the host structure, order and exchange-graph representation. [EdgeSets.lean](lean/EdgeSets.lean) covers **all** spanning degree-two edge subsets, not only simulated moves. [Physical.lean](lean/Physical.lean) proves the completion bound for arbitrary factors, including inactive wires. [Exponential.lean](lean/Exponential.lean) proves the distances and uniqueness above for **every positive height**, directly on edge subsets.

[FixedCeiling.lean](lean/FixedCeiling.lean) proves the prescribed-target reduction in both directions for every $k\ge1$. For legal words of positive length $n$, the padded distance is $4D+2n+2$, including nonreachability. The proof projects arbitrary legal graph walks, verifies the supplied tour, counts exactly $k$ components at both ends and checks both alternating cycles and their lengths. The unrestricted distance is exactly two.

[Growth](lean/Growth.lean) and [Binary](lean/Binary.lean) prove that the executable reduction writes linearly many records and at most quadratically many bits in $O(n^2)$ charged work for fixed $H,k$. Decoding those bits and running the solver returns the original word answer. On any well-formed graph table, [the deterministic search](lean/Addresses.lean) needs at most $96(R+1)^3$ charged cells for $R$ vertex, edge and endpoint records. These are bounds in explicit record and stack models, not measurements of Lean's runtime.

[Wrochna](lean/Wrochna.lean) proves the hardness premise of [Transfer](lean/Transfer.lean). A single finite digraph works for every polynomial-space two-stack decider and input length. The proof constructs a universal interpreter, simulates bounded computations by symmetric rewriting and projects arbitrary legal word walks back to derivations. The clocked transducer emits the two legal words without deciding the language.

**Theorem 2 is verified end to end in the stated machine model.** [BitCompleteness](lean/BitCompleteness.lean) proves `graph_complete` for each $k\ge1$. Starting with raw input bits, the [generator simulation](lean/BitGenerator.lean) and [graph writer](lean/BitGraph.lean) produce the exact packet in polynomially many two-stack transitions. The [decider](lean/BitMembership.lean) uses polynomial total stack space on every input, including decoding, graph validation and scratch space. The machine bounds are polynomial; the sharper charged exponents above are not claimed for these machines.

Both yes and no outputs satisfy the graph promises. [HostLayout](lean/HostLayout.lean) bounds bandwidth on the actual labelled tables, and [ShortMoves](lean/ShortMoves.lean) bounds **every** legal move, not just moves used in a lift. The decider answers reachability without having to recognize these promises. `promise_complete` shows that changing off-promise answers cannot remove hardness.

The [proof map](lean/README.md) distinguishes these results from equivalence with a separately formalized Turing-machine model, the marker reduction for *any* tour, and external approximation hardness, which are not Lean-checked here.

## Reproduce

Run from this directory with Lean 4.19.0, Bash and Python 3.10 or newer (recorded with 3.12.3). Only bundled libraries are required. Assertions must be enabled for the Python audit. Keep the two paper directories together: the shared Lean build generates three additional fixture checks from the sibling seam-traces directory.

```sh
bash lean/verify.sh
python3 -B verify.py
```

[construction.py](construction.py) takes clauses as lists of tuples of signed literals, numbered from 1 without gaps. `build` returns undirected edges as sorted pairs of zero-based vertex IDs. Its `factor` method fixes the same internal block paths at every assignment. `depth=0` selects the subcubic version. For example:

```python
from construction import build, ladder
from verify import cycles

clauses, start, target = ladder(1)
graph = build(clauses)
f, t = graph.factor(start), graph.factor(target)
print(len(graph.edges), cycles(f), cycles(t), cycles(f ^ t))
# 720 [480] [480] [22, 22]
```

[verify.py](verify.py) distinguishes three kinds of finite evidence:

- **Raw:** enumerate complements of factors from the actual edge set. The 40-vertex cubic graph has 6,304 factors; all 523,776 pairs of its 1,024 tours are compared. Raw subcubic searches cover two entire path graphs and three peak examples.
- **Restricted:** eleven searches retain one terminal path per compulsory block, using Lemma 6. A separate search allows an inactive cycle too, testing 601 states and 19,364 exchanges. These are not full cubic enumerations.
- **Formula and witness checks:** 1,174 assignment cycle counts, 316 word distances, 8,736 weighted selector queries, 20 three-move bypasses and six lifted paths through height six. The largest ladder has 3,440 vertices and 506 moves. These witnesses give upper bounds; `Ladder.family` proves the matching lower bounds in the formal construction.

Build the PDF with two passes of pdfLaTeX (TeX Live with Latin Modern, AMS, `geometry` and `hyperref`):

```sh
export SOURCE_DATE_EPOCH=1797552000 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error hamiltonian-exchanges.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error hamiltonian-exchanges.tex
```

## Review priorities

Check that the inverse clause pass counts *all* circuits, that fusion leaves no inconsistent bit choices when the wires are active, and that the product excludes simultaneous shortcuts. Above the protected ceiling, review the completion bound in Lemma 11 against the one-wire counterexample in Proposition 12. In particular, the product claim must not be extended to arbitrary ceilings in the cubic graph.

Neither formal nor computational checks establish publication priority or replace independent review. No planar or 3-connected hardness or complexity-class separation is asserted. The manuscript records material AI assistance. Public GitHub preprint; not submitted to arXiv or a journal.
