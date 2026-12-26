# Star leaf cores and small-side bounds for chain bags in concept lattices

**Aliaksei Bondarionok · Unrefereed addendum, v1 · December 26, 2026.**

[Paper (PDF)](star-leaf-cores.pdf) · [LaTeX source](star-leaf-cores.tex) · [Lean proof](Lean/DoublyLexicalStars.lean)

This addendum replaces the computer-assisted positive result for contexts with smaller side at most five by a structural proof. It also provides a width-preserving leaf-core reduction on pure stars; the least star size admitting a chordal-bipartite obstruction is six leaves, with an explicit 7×7 example of width two. The unconditional chordal-bipartite bound is max(1, min(m,n) − 4), tight at smaller-side size six. The sharper pure-star bound max(1,d−4) is a direct corollary. The original manuscript is unchanged; its full smaller-side-six classification remains computer-assisted. These are results about concept-lattice cover graphs, not unrestricted complexity classes.

## Reproduce

Use Lean 4.19.0 with Std only and Python 3.12 or later.

~~~sh
set -euo pipefail
bash verify.sh | diff -u LeanVerification.txt -
python3 -I -B check_witness.py | diff -u WitnessVerification.txt -
~~~

The bundled dependency modules are included to make the selected proof independently reproducible; other results in those modules are not claims of this addendum. The main file is a scoped extract of the structural proof (omitting its separate hypercube development). The finite witness checker independently enumerates row intersections and Hasse edges, then searches elimination orders with comparable-pair bag constraints. The kernel-verified general results do not depend on that Python search.

The paper and formal development were prepared with substantial AI assistance, including GitHub Copilot. Classical ordering, totally balanced matrix and hypergraph acyclicity results are acknowledged in the bibliography. No assertion of priority is made, and this is not a resolution of P versus NP.
