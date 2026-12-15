# Spanning 2-Factors in Two-Distance Toeplitz Graphs

**Aliaksei Bondarionok** · Preprint v1 · December 15, 2026 · Unrefereed

[Read the PDF](toeplitz-factors.pdf) · [LaTeX source](toeplitz-factors.tex) · [Verification](verification/)

For coprime jumps of opposite parity, the paper gives the exact first feasible order in each residue modulo the sum of the jumps. It also proves that the shortest elementary square-switch distance between two spanning 2-factors equals the ℓ₁ distance between their prefix vectors. The common-midpoint rounding argument proves fractional-to-integral feasibility for all two-distance pairs. These are results about spanning cycle covers. Generic 2-factor feasibility is already solvable by standard methods, and a cycle cover need not be Hamiltonian.

## Reproduce

- Run `pdflatex -halt-on-error toeplitz-factors.tex` twice to build the manuscript.
- Run `bash verification/lean/verify.sh` with Lean 4.19.0 and Python 3. It verifies the midpoint, signed-distance, square-support and abstract switch results. The full real-weight graph theorem, graph instantiation and residue algorithm are paper proofs, not end-to-end Lean proofs. See [the axiom report](verification/lean/Verification.txt).
- Run `python3 verification/switch_audit.py` for the standard-library enumeration of 264 small graphs and 136,766 shortest-distance comparisons. [Output](verification/SwitchChecks.txt).
- Install NumPy and SciPy (tested with NumPy 2.3.5, SciPy 1.17.0, Python 3.12), then run `python3 verification/check_thresholds.py` and `python3 verification/check_construction.py`. These compare the threshold formula with signed BFS and original-graph LP/MILP for 1,021 instances, and reconstruct 397 feasible graphs using exact integers. [Threshold output](verification/ThresholdChecks.txt) · [Construction output](verification/ConstructionChecks.txt).

OpenAI ChatGPT assisted in developing mathematical arguments, code, and the manuscript. The preprint is not peer reviewed.
