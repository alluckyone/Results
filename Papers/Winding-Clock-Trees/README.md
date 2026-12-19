# Exponential cycles in minimum bases of Hamiltonian exchange graphs

**Aliaksei Bondarionok · Unrefereed preprint, v1 · 19 December 2026**

[Manuscript](winding-clock-trees.pdf) | [LaTeX](winding-clock-trees.tex) | [Lean proof map](lean/) | [Lean transcript](lean/LeanVerification.txt) | [Finite audit](verification.log) | [Edge certificate](circle-5.json)

A vertex of the exchange graph is a Hamiltonian tour, considered as an edge set. Two tours are adjacent when their symmetric difference is one nonempty alternating cycle of any length. In the following simple bipartite cubic hosts, **every exchange changes at most 14 host edges, yet every minimum binary cycle basis needs an exponentially long cycle of exchanges**.

| Host, $m\ge1$ | Rotors $n$ | Host vertices | Tour components | Required length $W$ in each component |
| --- | ---: | ---: | ---: | ---: |
| Free chain $F_m$ | $m$ | $100m+2$ | $1$ | $9\cdot2^m-6$ |
| Facing chains $R_m$ | $2m$ | $200m+2$ | $2^m$ | $15\cdot2^m-12$ |

**Theorem 1.** In each component every minimum basis contains exactly one cycle of length $W$. The others are triangles and squares. They generate all shorter closed walks by symmetric difference but not the omitted cycle. Every tour lies on an isometric $W$-cycle: distances on its shorter arcs are shortest in the whole tour graph. The farthest reachable tour from **every** start is at distance $D=W/2+12n$, including all independent cable choices. In $F_m$ one pair of antipodes at distance $W/2$ differs on two disjoint six-cycles and is exactly two moves apart if two components, or arbitrary spanning degree-two factors, are allowed.

The possible isometric cycle lengths over all components are 3, every even length from 4 to $26n$, and every even length from $W$ to $2D$. For the 502-vertex host $F_5$ the even ranges are **4–130 and 282–402**. The longest isometric cycle and the one required in a minimum basis have different lengths.

## Exact queries without a move budget

**Theorems 4 and 8.** [clocks.py](clocks.py) handles a supplied tree of explicit local phase cycles, with independent four-way cable choices. In a forward turn each ternary port stays or advances by one modulo three at each tick, including the wrap, with positive total winding. Different lengths, several ports changing at once, saturated dials, offsets and all six wirings are allowed. One global move ticks a connected subtree, changing just its internal seams, or changes one cable. This is an algorithm for the supplied periodic table model, not for arbitrary cubic inputs or routes through disconnected factors.

`ClockTree(tables, joins, cables=0)` takes `tables[v][phase][port]` and one `(parent, parent_port, child_port, parent_to_child_permutation)` for each child numbered 1, 2, ... . Parents precede children; ports are single-use. A state lists one phase per vertex followed by `cables` choices in `0..3`. Cable coordinates count explicitly in the input size.

- `locate(x)` returns component digits, lift shifts and residual coordinates. `components` is the number of classes. `elementary_divisors()` returns the orders of the prime-power summands of the defect group; the digits need not themselves be direct-sum coordinates.
- `shortest(x, y)` returns `None` exactly for different components, otherwise a distance and lifted target times. Integer elimination leaves one signed period vector `turns`; a weighted median chooses an optimal shift. `walk(x, y)` streams a shortest route including both ends and rejects disconnected pairs.
- `period` is the length of a shortest nonzero-winding return. `circle(x)` streams an isometric cycle of that length through `x`, including its closing copy. For even period, `circle(x, cables=j)` adds two antipodally spaced changes of each of the first `j` cables.
- `spectrum()` returns the sorted set of isometric lengths over **all** components. For the zero-winding part, a tree recurrence maximizes the number of available phase moves with disjoint supports. `flat_circle(length)` streams one such cycle, choosing signs to prevent shortcuts around the period. It does not prescribe the component.

Numerical queries take polynomial bit time, even when the route is exponentially long. The streaming bounds are per output state, not total polynomial time.

```python
from rotors import Rotors, antipodes, free, realize, reflected

tree = Rotors(free(5))
s, t = antipodes(5)
assert tree.shortest(s, t).distance == tree.period // 2 == 141
assert tree.spectrum() == (3, *range(4, 131, 2), *range(282, 403, 2))
assert Rotors(reflected(5)).components == 32
optimal = Rotors(realize([2, 2, 2, 3]))
assert len(optimal.lengths) == 13 and optimal.elementary_divisors() == (4, 4, 4, 8)
```

## The fewest rotors for a group

**Theorem 2.** The group indexing tour components of a marked tree of this three-port rotor can be any finite abelian 2-group, and no other group. For cyclic summands of orders $2^{h_i}$ with $h_i>0$, the exact minimum number of rotors is

$$
\max_{1\le t\le\max_i h_i}\left(t-1+\sum_i\min(t-1,h_i)+2\#\{i:h_i\ge t\}\right).
$$

The trivial group uses one rotor. For exponents $(2,2,2,3)$ the three bounds are 8, 13 and 12: an intermediate threshold is essential. The lower bound charges vertices at each height to merging components. [rotors.py](rotors.py) implements the matching construction `realize(exponents)` by attaching arms to unused ports in decreasing order of required capacity. Optimality is among nonempty trees of this rotor, not all cubic graphs.

`Rotors(joins)` uses the [physical rotor and cable constructor](../Exponential-Seam-Traces/chain.py), with ports `X, Z, Y` of windings 1, 1, 2. `render()` returns the host edges and ordered seams; `render(state)` returns the selected edges and seams. Deleted ports leave gaps in the vertex numbering. `core=True` omits the independent cables and requires all core wires.

## Verification and reproduction

**Lean 4.19.0, bundled Std.** The two infinite physical families, move bound, exact component counts, isometric $W$-cycles, parity obstruction, minimum-basis profile, exact eccentricities, marked antipodes and shortcut are proved on physical edge masks. The [proof map](lean/) separates these results from the general metric, arithmetic and spectrum lemmas. The full table algorithm and complexity, fundamental group, group decomposition and optimal size, complete isometric spectrum and bandwidth are **paper proofs**. Neither the Python code nor the PDF is extracted from Lean.

**Finite computation.** [audit.py](audit.py) compares 35,028 unordered pairs in 34 mixed systems and 906,846 in seven complete reduced physical censuses, including diagonal and unreachable pairs. The latter use complementary perfect matchings and difference connectivity, not the proposed metric. The audit checks binary ranks before and after adding a primitive cycle per component. Independent path searches check all isometric lengths on 41 small systems, including three cubes where a three-step return shortens the naive route. The expanded examples replay actual exchanges, not exhaustive tour censuses. Group checks use determinantal divisors on 120 signed matrices, 3,003 construction profiles, and 32,489 ordered tree descriptions through seven rotors covering all winding patterns, not distinct isomorphism types.

In [circle-5.json](circle-5.json), the sorted `edges` have dense vertex labels and zero-based edge indices. `cuts` lists ordered seam triples. Starting from `start`, toggle each successive list in `moves` by XOR. The 282 tours before closing are distinct; `goal` is tour 141. Each edge of the four successive cuts toggles 4, 8, 16 and 32 times respectively. The two `shortcut` lists instead reach the goal through cycles of orders 32 and 470. The replay checks these facts directly on edges. Optimality against arbitrary competing walks is not inferred from replay.

Use a checkout of Results (the Python checks reuse already-public code from the adjacent Exponential-Seam-Traces folder). From this directory use Python 3.10+ (recorded on 3.12.3), no packages, assertions enabled, and the official Linux x86-64 Lean release:

```bash
set -eo pipefail
python3 -B audit.py | diff -u verification.log -
python3 -B rotors.py | diff -u circle-5.json -
(cd lean && bash verify.sh | diff -u LeanVerification.txt -)
```

For the PDF (pdfTeX 1.40.26 with LaTeX2e 2024-11-01 patch level 2):

```bash
export SOURCE_DATE_EPOCH=1797638400 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error winding-clock-trees.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error winding-clock-trees.tex
```

Unrefereed preprint prepared with substantial AI assistance. No priority, complexity separation, or peer review is claimed.
