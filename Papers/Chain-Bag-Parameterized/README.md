# Parameterized Complexity of Chain-Bag Recognition

**Aliaksei Bondarionok**, 1 January 2027. Unrefereed preprint, v1. Substantial AI assistance disclosed in the manuscript.

- [Paper (PDF)](paper.pdf)
- [LaTeX source](paper.tex)
- [Verification and scope](Verification.md)
- [Portable verification bundle](verification-bundle.zip)
- [SHA-256 checksums](SHA256SUMS)

Two results for the original width-one chain-bag predicate:

1. A single-exponential parameter algorithm by the smaller maximum row or column weight: (2^{O(r)}(m+n+1)^{O(1)}).
2. XALP-completeness parameterized by actual intent-lattice height, on arbitrary explicit binary matrices. Hardness holds even on square matrices in a supplied Gamma-free order.

The paper refines the [earlier NP-completeness preprint](../Chain-Bag-NP-Completeness/). The code, proofs, and exact transcripts accompany it. The asymptotic and complexity-class arguments are written proofs, not an end-to-end Lean formalization. No claim of general variable bag-width tractability, unconditional non-FPT, or a P versus NP resolution.

