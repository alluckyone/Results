# Hamiltonicity and Spanning Cycle Covers for the Two-Jump Toeplitz Family (a, 2a−1)

**Aliaksei Bondarionok** · December 2026 · v1 unrefereed preprint

- [PDF](classification.pdf) and [LaTeX](classification.tex)
- [Verification transcript](verification.log)
- [Lean source](lean/)
- [Reproduction script](verify.sh)

For every integer a ≥ 4 and positive n, the paper classifies the ordinary-difference graph T_n(a, 2a−1) into Hamiltonian, gap (a spanning 2-factor but no tour), and no spanning 2-factor. It also determines the exact minimum number of cycles in every gap order. For example, T_376(54,107) needs 27 cycles and has a cover with precisely 27. These minima grow without bound.

## Verification

The finite-state proof uses equality of entire reachable connectivity/degrees state sets, not merely equal state counts, to reduce arbitrary exponents to 0–7. Two independent implementations (JavaScript and executable Lean 4.19.0) check all 507 representative word verdicts and exact period comparisons. The graph-to-column coordinate translation is proved in Lean in both directions, as are the arithmetic classification from the finite table, positive orders below L, and the generic period reduction. The executable certificate is a computation; the formal proof does not prove its transfer semantics end-to-end. The transfer induction, gluing, and minimum component-count theorem have mathematical paper proofs. The local templates and their bounded graph reconstruction have separately reproducible checks. No claim of an end-to-end Lean proof is made.

Run `bash verify.sh` using Lean 4.19.0 (including `leanc`) and Node.js. The script builds fresh Lean proof files with warnings treated as errors, compiles the independent Lean transfer, checks all finite state sets, and replays the JavaScript audit and minimum-cover construction. No Mathlib or separate repository is needed. `LEAN_BIN` and `LEAN_C_BIN` can point to your toolchain binaries.

## Literature and scope

Eventual parity-eligible Hamiltonicity for coprime two-jump distance graphs is already known (Löwenstein, Rautenbach and Soták, 2014). White, Guy and Scheidler's difference-necklace work provides the gluing lemma and small-pair examples. The contribution claimed is the exact all-orders trichotomy and sharp thresholds and component minima for b = 2a−1, not eventual existence, general Toeplitz Hamiltonicity, or P vs NP. AI-assisted research, implementation, drafting, and verification were used. This is not peer reviewed.
