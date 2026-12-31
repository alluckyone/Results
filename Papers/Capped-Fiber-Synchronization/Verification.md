# Reproducibility and scope

Use Lean 4.19.0 (commit 6caaee842e94), Node.js, Python 3, Bash and Git. Extract verification-bundle.zip and run:

```sh
cd bundle
bash verify.sh
```

The exact quotient core and the three split witness modules are recompiled with warnings as errors in a fresh directory. The three split witness modules reproduce the finite enumeration and minimum/partition statements through kernel proofs without native-computation axioms. The original native_decide file is not shipped. The binary trace certificate uses the independently repaired proof of the same maximum inequality, and the additional trace-bound statements; the leaf-mixing file is unchanged. Reference axiom reports distinguish standard logical axioms from axiom-free statements. No unresolved proof, custom axiom, sorry or native_decide is included.

The graph gluing theorem and high-girth construction, contextual necessity, binary synchronization, contraction, exact ternary leaf reduction, and chain height/distance proofs are written mathematical arguments, not end-to-end Lean formalizations. Finite physical and synthetic tests support the exact local claims. The archive includes the literal cubic witness data, high-girth colored gadget data, independent graph enumerations, and small-state direct-product tests.

For detailed proofs see bundle/written-proofs/. The public verifier includes all three independent review checks.
