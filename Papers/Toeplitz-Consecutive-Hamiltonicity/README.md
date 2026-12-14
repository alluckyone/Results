# Hamiltonicity of Toeplitz Graphs with Consecutive Distances

**Aliaksei Bondarionok** · 14 December 2026 · preprint v1

[Read the paper](toeplitz-manuscript.pdf). This is an unrefereed preprint,
not an arXiv or journal submission.

The paper classifies every order of the simple graph on consecutive
integers with ordinary (not modular) permitted distances a and a+1.
For a=2, a Hamiltonian cycle exists exactly at n=5 or n≥10.
The general classification and least eventual thresholds are checked in Lean.
This is a graph-family result, not a resolution of P versus NP.

- Build the manuscript with two passes of pdflatex on toeplitz-manuscript.tex.
- Reproduce the Lean 4.19.0 proof and model audit with
  `cd verification/lean && bash verify.sh`.
- See [verification notes](verification/README.md) for the Python check and
  exact theorem scope. The manuscript includes its reproducibility and AI disclosure.
