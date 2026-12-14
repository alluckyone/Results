# Component ceilings in alternating-cycle reconfiguration

**Aliaksei Bondarionok** · Preprint v1 · December 14, 2026 · Unrefereed

[Read the PDF](ceiling-reachability.pdf) · [LaTeX source](ceiling-reachability.tex) · [Verification](verification/)

The paper studies exchanges between spanning 2-factors of simple cubic graphs. The move flips a single alternating cycle of arbitrary length. Deciding whether a route can stay below a cycle-count ceiling is NP-hard even when a Hamiltonian cycle is supplied and the unrestricted endpoint distance is two. The version with at most N moves is NP-complete on the same inputs. Separate planar families, including bipartite ones, attain exactly 2k moves at ceiling k.

## Reproduce

- Build the manuscript with two runs of `pdflatex -halt-on-error ceiling-reachability.tex`.
- From this directory, run `bash verification/verify.sh` with Lean 4.19.0 and Python 3. The script checks three Lean modules, validates all 14 explicit detour paths from the compressed certificate data, and independently enumerates small unpadded rings. [Observed output](verification/Verification.txt).
- Lean verifies local degree and crossing lemmas, abstract bounds and the 68-vertex witness. The graph-to-interface correspondence, the hardness reduction and the infinite-family lower bounds are paper proofs, not end-to-end Lean theorems.

OpenAI ChatGPT assisted with mathematical development, writing and verification code. This is not a peer-reviewed result, a resolution of P vs NP, or a PSPACE-hardness claim.
