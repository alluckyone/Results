# Exact Three-Port Substitution Quotients and Exponential Component Traps in Hamiltonian Exchange Graphs

Aliaksei Bondarionok · Unrefereed preprint v1 · 28 December 2026

[PDF](three-port-exchange-fragmentation.pdf) · [LaTeX](three-port-exchange-fragmentation.tex) · [Lean capped-shore certificate](fragmentation/LeanAuditVerified.lean) · [Lean bad-host certificate](pair/LeanAuditVerified.lean)

On simple cubic graphs, one exchange changes one arbitrary nonempty symmetric-difference cycle of spanning 2-factors, and a ceiling bounds the number of cycles in each state.

- For every even m≥4, a graph on 15m vertices has exactly 2^m−1 Hamiltonian-only exchange components; all Hamiltonian endpoints can be connected at ceiling two.
- For every connected simple cubic base, replacing vertices by the fixed 15-vertex shore gives an exact ceiling-two quotient, with a shared one-unit slack budget for a tour-to-two-cycle transition.
- For odd r≥3, the odd-prism substitution on 30r vertices has at least 2^r+2 actual connected components of its ceiling-two graph containing no Hamiltonian cycle, each with exactly 4^r two-cycle factors. Peak three is necessary and sufficient to reach a tour from each of these factors. The count is exact for the specified vertical-matching fiber, not for every component of the host.
- Two 18-vertex cubic hosts with identical pairwise minimum component peaks have different exact reduced boundary trace languages.

## Verification

Bash, Lean 4.19.0 (Std only), Python 3.12 and Node 24. From this directory:

```bash
bash verify.sh
```

The two optimized finite Lean certificates are checked using `decide +kernel` with warnings as errors. The axiom reports use no axioms or propext only. Their checked literal incidence arrays, degree masks and edge-support bitset reachability enumerate the local capped graph and the 18-vertex bad host, active seam labels, exact tour adjacency, local connectivity, two zero-seam masks and eight minimum slack costs. The universal gluing/substitution, component-count, trace-language and odd-prism proofs are written; graph-to-model correspondence is not end-to-end Lean.

The [fragmentation replay](fragmentation/verify.py) enumerates all 53,792 perfect matchings of the 60-vertex example and checks all 41,328 unordered tour pairs on actual edges. The [quotient replay](ceiling-two/verify.js) checks the exact local states and all accepted quotient edge constructions for three physical prisms. The [ring audit](ceiling-two/verify_ring.js) checks all A/B vectors through odd r=9. These exact finite tests corroborate the infinite-family proofs, not replace them. See [Verification.md](Verification.md).

This work distinguishes the specified arbitrary-cycle exchange-with-ceiling model from unrestricted matching exchanges and bounded k-switching. Exponential tour-component counts also appear in previous work of the author; the new results concern the exact substitution quotient, shared slack, and precise trap/component sizes. No claim of a general complexity-class separation, a minimal graph, bipartite realizability, exponential distance, priority, or peer review.

Substantial AI assistance was used in developing the constructions and proofs, independent checking, kernel certificates and manuscript preparation. The author remains responsible for the claims.
