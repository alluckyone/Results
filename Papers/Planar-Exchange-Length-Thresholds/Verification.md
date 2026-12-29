# Verification scope and reproducibility

## Executed independent clean replay

Run `./verify.sh` with Bash, Node.js, Python 3, and Lean 4.19.0 (Std plus Lean core, no Mathlib). No Python packages are required. Python assertions are enabled explicitly by clearing PYTHONOPTIMIZE. Each computation is executed from its own directory and its output is compared with the corresponding committed transcription. The driver uses warnings-as-errors for Lean, and checks the recorded axiom reports. To typeset the paper, run standard PDFLaTeX twice in this directory.

The original two JavaScript audits of the prism and planar identities, and the two JavaScript cube-tree audits, replayed byte-for-byte against their original archived outputs. The separately written Python host-edge verifier uses independent physical matching enumeration, nontrivial wirings and varied tree shapes, not merely the compatible-state generator. Its seven seed-fixed cases cover 4,491 perfect matchings and 32,373 Hamiltonian pairs; all local-to-global criteria and exact lengths agreed, and both additional full stars were connected exactly at length 18. See `checks/cube/wiring-audit.json`.

* `checks/planar/verify.js`: 5,413 chord matchings, 136 planar presentations, 5,160 factors, 100,780 factor pairs, 41,796 single exchanges, 10,256 facial exchanges, and 6,917 noncrossing pairings. This uses fixed Hamiltonian presentations and one selected planar embedding per presentation, not a proof about all planar graphs.
* `checks/planar/prism-audit.js`: exhaustive perfect-matching enumeration of even prisms with rim sizes 4–18; 9,361 factors, 104 Hamiltonian cycles, 708 Hamiltonian pairs. The prior script also checks constructive examples through rim size 128.
* `checks/cube/verify.js`: cube local checks, 4,560 pairs of compatible tours of the 32-vertex full star, and physical routes through height six (order 8,744), 1,395 moves, 1,402 states including starts.
* `checks/cube/independent.js`: exact host perfect-matching enumeration on the full star, 729 factors, 96 Hamiltonian cycles, 192 edges of length 6 and 648 edges of length 18, 6 connected components at 17 and one at 18.
* `checks/cube/wiring-audit.py`: independent reconstruction and exhaustive matching census on seven concrete hosts including varied wiring and shapes up to 38 physical vertices.

## Formal scope

The earlier finite certificates used a candidate Lean implementation. We compiled the cube source, expanded it with a complete exhaustive census on all 256 four-label assignments and exact physical checks for the six local Hamiltonian states, as well as arithmetic recurrences and threshold identities. We replaced the original native computation in the planar witness certificate with kernel reduction. The finite witnesses use edge sets encoded as lists of ordered endpoint pairs (smaller endpoint first), require 2-degree and connectivity of both states, require membership in the literal prism edge list, and check connectivity and length of their symmetric difference on its support. In a cubic host the symmetric difference has degree two on its support; the separate written graph argument establishes that general implication. No directed-cycle or wrap-around convention is silently changed.

The exact toolchain was Lean 4.19.0, commit 6caaee842e94, release x86_64 Linux. The 18 printed axiom reports show either no axioms or standard propext/Quot.sound only. No sorry, admit, custom axioms, or native_decide appears in the Lean sources. The checked statements are local facts and arithmetic identities or finite examples, not the planar signing topology, facial path-contraction argument, unbounded prism census, graph gluing, or the routing and connectivity arguments on arbitrary trees. Those are written proofs in paper.tex.

The artifact verifies concrete finite instances and reproducible supporting lemmas. It is not an externally refereed or end-to-end machine-checked theorem. No priority determination or general complexity separation is asserted.
