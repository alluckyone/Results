# Reproducibility and scope

Use Linux or another compatible environment with Lean 4.19.0 (commit 6caaee842e94), Node.js, Python 3, Bash and Git (the scripts use hash-object for input integrity). Extract verification-bundle.zip, then run:

```sh
cd bundle
bash verify.sh
```

The driver checks the scoped certificates with warnings as errors and compares the actual results of independent and original finite enumerations to committed reference outputs. Python assertions are enabled. The corrected two-list Glue proof is used (the empty-gap base cases were repaired without changing its statement). The unused hypothesis in the branching Lean certificate was renamed to pass warnings-as-errors. No invalid original or native-computation axiom is shipped.

The general graph-to-oracle correspondence is the earlier public mobile-interface paper. The path uncrossing, 3-PARTITION reduction, shifting, compression, ordered-history optimization and asymptotic congestion estimates are **written proofs**. Kernel certificates cover the specific finite tables/identities, arithmetic and local gluing/adjacency statements, not all the theorems in the PDF. Independent direct enumeration and exact arithmetic corroborate local claims and finite oracle cases. Every retained proof-note section is mathematical supplement, not an assertion of a new independently formalized theorem.

For exact proof detail see bundle/written-proofs/. The code and tables have their original neighborhood layout to reproduce the transfer library; root physical.js and joint-tree-audit.js are used as libraries by the invoked checks.
