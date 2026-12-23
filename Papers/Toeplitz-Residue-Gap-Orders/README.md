# Residue-Class Gap Orders in Two-Jump Toeplitz Graphs

**Aliaksei Bondarionok · 23 December 2026 · Unrefereed preprint v1**

For coprime positive jumps a,b with b > 2a and 2 ≤ r = b mod 2a ≤ 2a−2,
the ordinary-difference graph on 0,…,3b+r−1 with edges of length a or b
has a spanning 2-factor, but no Hamiltonian cycle.

- [Paper (PDF)](residue-gap-orders.pdf)
- [LaTeX source](residue-gap-orders.tex)
- [Final Lean theorem](ClassTwoFactors.lean) `TwoJump.class_gap_order`
- [Independent clean Lean build](clean-build.log) (Lean 4.19.0, warnings as errors, 23 axiom reports; only propext, Classical.choice, Quot.sound)
- [Python cycle/window construction](classes/classes.py) and [reproduced transcript](classes/classes.log)

Both conclusions are kernel-checked for all parameters, using the natural-number
Hamiltonian list predicate with exact vertex coverage, distinctness and closure,
and the bounded Boolean edge-selection predicate with degree two at each vertex.
The other Lean modules are the exact imported dependencies. The Python script
independently checks cycle covers, tight residue windows, and agreement of the
cycle construction with the Boolean indicators in 1,984 finite cases; these
finite checks are not the proof of the uniform claim.

Reproduce in a clean temporary build directory (Lean 4.19.0 and Python 3.12):

```sh
LEAN=/path/to/lean-4.19.0/bin/lean bash verify.sh
```

Build the paper with standard LaTeX packages (two pdfLaTeX passes or Tectonic).

The theorem is one gap order per admissible residue class, not an exhaustive
classification of gap orders. Related families, difference-necklace enumeration,
and leaper projection graphs are cited in the preprint. No priority claim is
made for known special cases or general degree/cut arguments. The work was
prepared with substantial AI assistance (Claude and ChatGPT).
