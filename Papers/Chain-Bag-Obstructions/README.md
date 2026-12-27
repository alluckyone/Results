# Chain bags in concept lattices

**Aliaksei Bondarionok. Unrefereed preprint, v1 with a v2 addendum.**

The 6×6 incidence matrix in the paper is chordal bipartite but its concept-lattice cover graph admits no chordal completion that adds only comparable pairs. Lean checks the actual matrix, the exact intents, and the forced-square obstruction. The classification when one side has at most six vertices is computer-assisted, not Lean-formalized.

## v2 addendum: complete high-degree cores

[Read the addendum (PDF)](Core-Forests/core-forests.pdf) · [LaTeX](Core-Forests/core-forests.tex) · [Verification](Core-Forests/README.md)

The addendum identifies all deletion-minimal obstructions in a restricted class of incidence matrices with no size bound: every row of degree at least three meets every column of degree at least three. It gives a polynomial recognition test and an 8×8 minimal obstruction. The full classification is a paper proof; Lean checks abstract tree refinement lemmas. The original v1 manuscript and artifacts below are unchanged.

## Star leaf-core addendum (December 26, 2026)

[Read the addendum (PDF)](Star-Leaf-Cores/star-leaf-cores.pdf) · [LaTeX](Star-Leaf-Cores/star-leaf-cores.tex) · [Verification](Star-Leaf-Cores/README.md)

A structural Lean proof replaces the positive small-side calculation for chordal-bipartite contexts with smaller side at most five. The addendum proves a width-preserving star leaf-core reduction, the exact six-leaf obstruction threshold on pure stars, and the general upper bound max(1, min(m,n) − 4). The full smaller-side-six classification in the original manuscript remains computer-assisted.

## Related addenda

- [Split-cycles: exponentially many minimal obstructions passing the separator test](Split-Cycles/).
- [Path-cycles: all-size chain separators and exact enumeration](Core-Forests/Path-Cycles/), extending the split-cycle family to arbitrary nonnegative run lengths.

## Reproduce v1

Use Python 3.12 and the official Lean 4.19.0 release. No external Python packages or Mathlib installation are needed.

    set -eo pipefail
    lean -j1 -DwarningAsError=true Obstruction.lean | diff -u LeanVerification.txt -
    python3 -I -B audit.py | diff -u verification.log -

The Python checks include all 4,095 proper submatrices of the witness and 1,184 positive six-column bag certificates. The only reported axioms are Lean's standard propext, Classical.choice and Quot.sound.

Build the PDF with two passes of pdfLaTeX on chain-bags.tex. The source includes all references and requires no external figures or bibliography files. The manuscript and verification were prepared with substantial AI assistance.
