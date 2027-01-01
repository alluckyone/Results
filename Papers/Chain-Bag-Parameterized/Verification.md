# Verification and scope

All four exact portable verification suites were independently replayed on 1 January 2027 with official Lean 4.19.0 (commit 6caaee842e94), Python 3, Git and Bash; all returned exit zero. Each suite compiles with warnings treated as errors and compares the exact axiom transcript, then checks deterministic Python results. The original `NPCompleteness.lean` has the same Git blob as the previous public paper: b08debbd08ebd6b60cfbb8270083cc2a1d1c3362. Every included source/log was hash-matched to the reviewed version before packaging.

| Suite | New scoped Lean reports | Finite check |
| --- | ---: | --- |
| Row-Weight-FPT | 7 | 1,865 contexts; direct DP, standalone and independent elimination agreement |
| Single-Exponential | 6 | 17,427 contexts, 390,989 chains, 142,777 codes, 4,908 arbitrary-matrix decision comparisons |
| Height-XALP | 6 | 880 colored graphs, 45,031 strict comparisons, 9,809 accepting stack nodes, 761 other ordered inputs |
| Unordered | 4 | all 65,536 labeled 4x4 matrices, 768 rectangular cases |

The three extension replays each include the 26 original reports. Total 101 report lines including repeated original reports. No `sorryAx`, native computation axiom, or custom axioms in the reported theorems. The core predicate is the unchanged actual matrix/intent predicate; proofs are not about a substitute graph.

**Reproduction.** Verify `SHA256SUMS`, extract `verification-bundle.zip`, enter its directory, then run `bash verify.sh`. Set `LEAN` to an absolute executable path if Lean is not on PATH. The bundle-level manifest verifies each exact source/code/log; the four wrappers compare the same original transcripts and deterministic output. No network access or private repository is necessary. The bundle omits internal research notes: the manuscript gives the mathematical arguments.

**Scope.** Lean checks finite-object universal lemmas and the inherited generic colored-graph reduction, not the cost analysis in a machine complexity library. The global chain count, direct DP, parameterized logarithmic-space reduction and auxiliary-stack membership are mathematical proofs; the classical TCG/XALP hardness, Gamma-free ordering, and contranominal-scale minimal generator bound are credited in the manuscript. Bounded computations supplement the proofs and are not evidence of complexity-class separation by themselves.

