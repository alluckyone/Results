# Exponential Mobile-Interface Components and Exact Sector Distances in Decorated Cube Trees

**Aliaksei Bondarionok**, version 1, 30 December 2026. Unrefereed preprint.

[Paper PDF](paper.pdf) · [LaTeX source](paper.tex) · [Verification scope](Verification.md)

A decorated cube-tree family on 2400t−190 vertices has exactly 2^t length-capped Hamiltonian exchange components at caps 34–41 under rank wiring, even though each core interface attains all three labels within each component. Its sharp connectivity cap is 42. The paper proves a complete compact reachability signature and an exact sector-changing distance formula for rank-central block trees through cap137, and standard paths through cap209. The metric counts sector-changing exchanges, **not total exchanges between fixed tours**.

The graph proofs are written mathematics with exact finite computation. Central and local finite statements and specific arithmetic lemmas have kernel-only Lean checks. No result for general Hamiltonian reconfiguration complexity or P vs NP is claimed.

Run `bash verify.sh` with Lean 4.19.0, Python 3 and a C++17 compiler. The finite exhaustive replay can take several minutes. `LEAN=/path/to/lean bash verify.sh` selects an existing pinned compiler. No third-party Python libraries are needed. SHA256SUMS records the released artifacts.
