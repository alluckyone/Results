# NP-Completeness of Chain-Bag Recognition on Totally Balanced Matrices

Aliaksei Bondarionok · Unrefereed preprint v1 · 25 December 2026

[PDF](chain-bag-complexity.pdf) · [LaTeX](chain-bag-complexity.tex) · [Lean](NPCompleteness.lean)

**Main theorem:** Deciding whether the Hasse cover graph of the row-intersection intent lattice has a tree decomposition with inclusion-chain bags is NP-complete, even for square matrices presented in a Gamma-free ordering (chordal bipartite incidence graphs). The reduction from triangulating properly colored graphs is polynomial and gives W[t]-hardness for every t ≥ 1 parameterized by intent-lattice height. The problem is in XP by height or maximum row weight.

The manuscript gives a direct mathematical proof from the established colored-triangulation hardness result. The Lean development verifies the intrinsic matrix predicate and exact lattice lift, including unconditional Gamma-freeness and chordal bipartiteness, and additionally verifies the finite-object SAT-to-matrix reduction chain. Complexity-class membership, output-size/time bounds, parameterized transfer, constant-parameter algorithms and classical graph-theoretic equivalences are mathematical proofs, not machine-formalized complexity-class statements. No P versus NP resolution is claimed.

## Reproduction

Requires Lean 4.19.0 (Std only), Python 3 (standard library) and Node.js.

```sh
bash verify.sh
```

- `NPCompleteness.lean`: exact original proof source (Git blob b08debbd08ebd6b60cfbb8270083cc2a1d1c3362). A fresh Lean 4.19.0 build with warnings as errors succeeded, reproducing all 26 [axiom reports](LeanVerification.txt). Only standard propext, Classical.choice and Quot.sound occur.
- `audit_np_completeness.py`: original deterministic Python verification with only its dependency import path changed to the included `support/` directory. The [five-stage audit log](verification.log) reproduces the original log byte-for-byte. Support files are snapshots of the already-published Chain Bags audit and verification helpers.
- `independent_lift.js`: separately implemented finite graph/poset sandwich check. Enumerates all 7,108 labeled properly colored graphs on four vertices with four available colors, including 36 negative cases; checks 363,768 strict rank comparisons and every Gamma-free ordering. This corroborates, but does not establish, the uniform theorem.
- Build the manuscript with a standard LaTeX distribution (or Tectonic); the bibliography is inline.

The source contains comments describing the broader complexity program; the precise verified scope is the theorem statements, not those comments. Substantial AI assistance was used in research, proof formalization, independent review and manuscript preparation. No claim of literature priority is made.
