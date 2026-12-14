# Machine-checked proof of consecutive Toeplitz Hamiltonicity

This is a complete Lean 4.19.0 formalization of the paper's Hamiltonicity classification and conductor. It uses only Lean's bundled standard library. It is a theorem about the consecutive-jump family, not a claim about general Hamiltonicity or P vs NP.

## Reproduce

With Lean 4.19.0 and Python 3 installed, run `bash verify.sh` in this directory. An Elan installation honors the included `lean-toolchain` pin. To use a specific binary instead, run `LEAN=/path/to/lean bash verify.sh`. The script clean-builds every module in a temporary directory, treats warnings as errors, rejects proof placeholders and unchecked native decision, and audits the printed axiom sets. `Verification.txt` records a clean run.

## Final theorem statements

- `Toeplitz.classification` in `ToeplitzTheorem.lean`: for all natural (a\ge2) and (n), write (m=2a+1), (q=\lfloor n/m\rfloor), (r=n\bmod m). The graph is Hamiltonian iff (r=0\land q\ge1), or (r>0\land q\ge a) except for (a\ge3, n=2a(a+1)).
- `Toeplitz.a1_iff`: for jumps 1 and 2, Hamiltonicity is equivalent to (n\ge3). `Toeplitz.consecutive_classification` combines both cases.
- `Toeplitz.conductor_one`, `Toeplitz.conductor_two`, and `Toeplitz.conductor_general`: the least all-Hamiltonian thresholds are 3, 10, and (2a(a+1)+1), respectively.

The graph and cycle predicate are in `ToeplitzCycles.lean`: a cycle is an ordered list containing exactly the labels (0,\ldots,n-1) without repeats, with (n\ge3) and each successive pair, including last-to-first, at difference (a) or (a+1). The final theorem has no conditional graph obligations.

## Proof map

- `ToeplitzCycles.lean` builds the modular seed and proves the full edge splice, including the mandatory short edge. It also verifies the small-size exclusion and the case (a=1).
- `ToeplitzObstruction.lean` counts incidences on a Hamiltonian cycle and proves all three below-threshold partition certificates.
- `ToeplitzDiamond.lean` verifies the checkerboard encoding, seam exclusion, and the exceptional central hole. `ToeplitzPaths.lean` and `ToeplitzLater.lean` verify the recursive larger central seed.
- `ToeplitzGeometry.lean`, `ToeplitzExterior.lean`, and `ToeplitzRouting.lean` verify the strip label bijection, signed exterior directions and complete route to the band. `ToeplitzPortLogic.lean` and `ToeplitzPorts.lean` verify the alternating reflection walk and its end-to-end pairing on the actual boundary stubs.
- `ToeplitzFill.lean` and `ToeplitzCoreBridge.lean` provide a new direct proof of the interior reflection matching. They replace the paper draft's appeal to gyration; no external combinatorial theorem is assumed.
- `ToeplitzAssemble.lean` and `ToeplitzSeed.lean` lift the two pairings, prove the actual graph is connected and degree two, derive a Hamiltonian cycle, and discharge the last seed obligation.
- `ToeplitzAudit.lean` retains the earlier standalone audit and six finite examples. Its abstract reflection lemmas are reused, but the finite examples are not substituted for the uniform proof.

## Direct square filling

In an (s\)-by-(s\) square, put one reflection axis at left boundary slot (c), where (0\le c<s), and the opposite axis at the opposite slot. If the desired axis lies on the next side, rotate the coordinates by a quarter-turn. For zero-based coordinates ((i,j)), set
```text
lo = floor((i + |j-c|) / 2)
hi = floor((i + s - |j-(s-1-c)|) / 2)
rank(i,j) = max(lo, min(i,hi)).
```
Take the unit edges joining equal-rank vertices. For each rank (k), the selected vertices in column (k) form an interval. On either side, the rank condition restricts a vertex to a two-level zigzag that connects to that interval. The proof checks every local degree, counts the outgoing alternating boundary stubs, and proves their ranks agree exactly at paired reflection slots. This closes the signed seeds without Wieland's theorem.
