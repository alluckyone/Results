# Winding Clock Trees: Lean 4.19.0

From this directory, run `bash -o pipefail -c 'bash verify.sh | diff -u LeanVerification.txt -'` with Lean 4.19.0 on PATH (or set `LEAN` to its absolute path). The script builds the local import closure from scratch with warnings as errors. No Mathlib installation is needed.

- [ClockFree.lean](ClockFree.lean), `Exchange.Seam.Clock.exponential_circles`, and [ClockReflect.lean](ClockReflect.lean), `Exchange.Seam.Clock.reflected_circles`, are the two infinite-family theorems. Their index `n` is the manuscript's `m - 1`.
- [SeamRows.lean](SeamRows.lean) defines the physical incidence model: degree-two connected edge masks are tours, and a move is a nonempty connected degree-two symmetric difference. [SeamLengths.lean](SeamLengths.lean) states the bound on the size of **every** such difference between tours. [ClockCover.lean](ClockCover.lean) lifts arbitrary physical walks, not just the displayed witnesses.
- [ClockBasis.lean](ClockBasis.lean) defines generation by parity on undirected exchange edges and relates minimum closed-walk bases to simple cycles. [ClockEssential.lean](ClockEssential.lean) proves the minimum-basis profile and the lower bound for any spanning list of closed walks. [ClockDiameter.lean](ClockDiameter.lean) proves the eccentricity statements.
- [ClockMetric.lean](ClockMetric.lean), [ClockArithmetic.lean](ClockArithmetic.lean) and [ClockSpectrum.lean](ClockSpectrum.lean) check supporting lemmas. The complete isometric spectrum, bandwidth, the group realization and minimum rotor count, and the general table algorithm and its bit complexity are manuscript proofs, not end-to-end Lean results.

[LeanVerification.txt](LeanVerification.txt) records the compilation and kernel axiom reports for this source bundle.
