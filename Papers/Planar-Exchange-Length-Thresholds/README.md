# Exact Length Thresholds for Hamiltonian Exchanges in Planar Cubic Bipartite Graphs

**Aliaksei Bondarionok · 29 December 2026 · Unrefereed preprint, v1**

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Verification](Verification.md)

We determine the entire weighted Hamiltonian exchange graph of every even prism and give an exact constructive classification of length-capped reachability on full cube trees. Here an exchange is one alternating cycle in the symmetric difference of two Hamiltonian edge sets, with length counting both removed and inserted edges.

* The planar component parity invariant excludes length-divisible-by-four Hamiltonian-preserving moves. An alternating facial cycle of length 2k splits a Hamiltonian cycle into k components.
* Even prisms of order N have an exact connectivity threshold N−2, even at pathwidth at most five.
* For arbitrary trees of m cube pieces, every pair of Hamiltonian states admits an explicit route of at most m+1 exchanges. For full cube trees of height h, the threshold is 12·2^h−6, and every smaller length cap has an exact depth-prefix description and component count.

The unbounded theorems are **written mathematical proofs**. Finite physical checks and scoped Lean 4.19.0 certificates (not end-to-end formalizations) accompany the paper. The signing method and three-cut decomposition are classical; the focus is the weighted exchange graph and length-capped reachability. No priority, general reachability hardness, or P versus NP claim is made.

With Node.js, Python 3 and Lean 4.19.0 in PATH:

```sh
./verify.sh
```

Substantial AI assistance was used in development, checking and preparation. The preprint has not undergone external peer review.
