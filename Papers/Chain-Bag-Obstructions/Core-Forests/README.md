# Chain bags with a complete high-degree core

**Aliaksei Bondarionok. Unrefereed v2 addendum to [Chain Bags in Concept Lattices](../).**

[PDF](core-forests.pdf) · [LaTeX](core-forests.tex) · [Markdown source](core-forests.md)

This is a classification for matrices whose degree-at-least-three rows and columns form a complete bipartite core, not for all chordal bipartite incidence graphs. The addendum proves the classification and recognition criterion on paper. Lean checks abstract event refinement, preservation of ancestry, and parent and link sites, not graph reduction, lattice assembly, minimality, or running time. The 8×8 example and its single deletions are checked computationally.

## Reproduce

From this directory in a checkout of Results, use Lean 4.19.0 (Std only) and Python 3.12:

```bash
set -eo pipefail
lean -j1 -DwarningAsError=true Refinement.lean | diff -u LeanVerification.txt -
python3 -I -B audit_core.py | diff -u verification.log -
```

The Python audit uses the exhaustive elimination solver in the parent folder. Rebuild the manuscript with two pdfLaTeX passes on `core-forests.tex`, or with `tectonic core-forests.tex`. The manuscript and verification were prepared with substantial AI assistance.
