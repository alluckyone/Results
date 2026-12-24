# Exponentially many minimal chain-bag obstructions that pass a separator test

Aliaksei Bondarionok · Unrefereed addendum, v1 · 24 December 2026

[PDF](split-cycles.pdf) · [LaTeX source](split-cycles.tex)

For each order n >= 11, the split-cycle family contains asymptotically lambda^n/(2n) distinct deletion-minimal chordal-bipartite n-by-n matrices of chain-bag width two, with lambda > 1 satisfying lambda^5 = (lambda+1)^2. Every incomparable pair has a maximal-chain separator in every submatrix. Thus the pairwise separator test is not sufficient even when applied to all submatrices. This counts the constructed family, not every obstruction.

The general proofs are mathematical proofs. Lean 4.19.0 checks the seven-by-seven witness, abstract rooted-subtree obstruction and abstract necessary separator implication, not the uniform width/deletion/counting/separator theorems. The bounded Python audits reproduce all 16,383 proper submatrices of the witness, the one-deletion certificates and the exact small-cycle separator boundary. The two Python helper modules are from the earlier chain-bag work; import paths are local so this package is standalone.

Run from this directory with Lean 4.19.0 and Python 3.12 or later:

    bash verify.sh

For the PDF, compile split-cycles.tex with a standard LaTeX distribution (or Tectonic). No external figures or data are required. The manuscript and verification artifacts were prepared with substantial AI assistance. No priority claim is made.
