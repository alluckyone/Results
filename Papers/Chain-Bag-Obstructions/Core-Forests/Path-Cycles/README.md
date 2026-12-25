# Path-Cycle Chain-Bag Obstructions: Exact Enumeration and All-Size Chain Separators

Aliaksei Bondarionok · Unrefereed addendum v1 · 25 December 2026

[PDF](path-cycles.pdf) · [LaTeX](path-cycles.tex)

For every cycle half-length k >= 2 and arbitrary nonnegative run-length vectors, the explicit path-cycle matrix is chordal bipartite and its intent cover graph has no chain-bag decomposition. Every incomparable pair has a chain separator precisely if k >= 3 or k = 2 and both shores contain a positive-length run. Lean 4.19.0 verifies the concrete incidence, exact intents and covers, rooted bag impossibility, and all-size separator equivalence; the included separate split-cycle source verifies the zero/one-length specialization.

A paper proof counts the path-cycle family up to independent row and column permutations: the count at square order n is asymptotic to psi^(2n)/(2n), with psi^3 = psi + 1, and only linearly many of these obstructions fail the separator test. Minimality and completeness within the complete-core class use the previous Core-Forests paper proof, not a new end-to-end Lean proof. The ordinary-to-rooted model bridge, reconstruction, counting, asymptotics, and maximal-chain formula are paper deductions.

## Reproduce

Requires Lean 4.19.0 (Std only) and Python 3.12 or later.

```sh
bash verify.sh
```

The proof files are exact snapshots of the checked original Lean sources. 11 path-cycle and 8 split-cycle axiom reports were reproduced independently with warnings as errors; only the standard Lean axioms occur. The Python audit was rerun on the exact original code and the portable version, with only support-module import paths changed; the original output is reproduced byte-for-byte. Support modules are copied from the published chain-bag and complete-core packages.

The 6–14 finite audit includes 1,002 labeled words, 289 orbits, 7,294 positive single deletions and 39,223 incomparable pairs. Finite tests are supplementary to the uniform proofs. PDF source uses standard LaTeX with inline bibliography. Substantial AI assistance was used. No priority or P versus NP claim is made.
