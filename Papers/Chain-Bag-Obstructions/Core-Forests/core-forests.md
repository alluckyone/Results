---
title: "Chain bags with a complete high-degree core"
subtitle: "Addendum to Chain Bags in Concept Lattices (v2)"
author: "Aliaksei Bondarionok"
date: "December 21, 2026"
documentclass: article
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
linkcolor: blue
lang: en-US
abstract: |
  We classify the deletion-minimal obstructions to chain bags for finite
  incidence matrices whose vertices of degree at least three form a complete
  bipartite core. They are the long induced incidence cycles and an infinite
  family of path-cycle matrices. A polynomial recognition test uses two side
  forests and compatibility of the cuts induced by their links. A new
  eight-by-eight example shows why the path-cycle description cannot be
  limited to paths of length at most one. Lean checks the abstract tree
  refinement lemmas; the full classification is proved on paper.
---

**Theorem (paper proof).** Suppose every row of degree at least three
meets every column of degree at least three. There is no size bound on
either shore. The deletion-minimal obstructions to chain bags in this
class are exactly:

1. induced incidence cycles of length at least six;
2. **path cycles**: take a cycle of length $2k$, $k\ge2$, replace each
   vertex independently by a path of any length (including zero), joining the two incident cycle edges to opposite ends of the path (or to
   the same port for a length-zero path), and apply the matrix construction below.

There is a [polynomial recognition algorithm](core.py) that need not
enumerate the obstructions or build the intent lattice. On chordal
bipartite inputs only the second kind matters. Restricting path lengths to zero or one gives the split-cycle subfamily.
Already at order eight, replacing one vertex of a four-cycle by a path
of length two gives a different minimal obstruction:

```text
11111010
11110101
11000000
01100000
10001000
00100100
00010010
00010001
```

The two middle rows join three successive core columns. This cannot
occur in a split cycle, where the two-element rows supported entirely
on core columns form a matching. The first column is the low bit in
the [audit](audit_core.py).

## From a matrix to a graph on ports

An intent is an intersection of rows, with the full column set included.
We ask for a tree decomposition of the undirected inclusion-cover graph
in which every bag is a chain. We use the [v1 preprint's](https://github.com/alluckyone/Results/tree/b4b44fdc0d8c0bcf4be10a277e4b06e3de04561a/Papers/Chain-Bag-Obstructions)
submatrix monotonicity, transpose duality and exclusion of long induced
incidence cycles. The high-degree-core hypothesis itself is hereditary:
deleting entries by removing rows or columns cannot increase degrees.

Isolated or pendant incidence vertices and duplicate rows or columns
can be removed without changing the answer. For a new empty row add
the empty intent everywhere if necessary. A new singleton row $\{x\}$
can add only that intent and the empty one. If the singleton is new,
put it in a leaf with the least old intent containing $x$ (intersect
all such intents), at a bag containing that old intent. Include the
empty intent everywhere. All new covers are witnessed; a retained
cover was already a cover before insertion. Duplicates change no
intersections, and columns follow by duality.

Let $X$ be the high-degree columns and $Y$ the high-degree rows. If
one is empty, take the shore of degree at most two. Its distinct
two-element neighbourhoods form a simple graph on the other shore.
A cycle in it gives a long induced incidence cycle; otherwise after
deduplication and pendant removal nothing remains (a subdivided forest).

Now suppose both are nonempty. Keep the original core fixed while
inspecting components outside it. These are paths, isolated vertices
or cycles of maximum degree two. An isolated cycle of length four
reduces by duplicates, and a longer one is forbidden. A path with at
most one attachment peels away. A path returning to the same core
vertex gives either a four-cycle reducible by twins or a long hole.
For a path joining **distinct** core vertices:

* On the same shore it must have length two, counting the attachment
  edges. A longer path closes to an induced cycle of length at least
  six via any opposite core vertex.
* On opposite shores it must have length three. A longer one closes
  to such a cycle via the core edge.

All internal vertices have exhausted their two incidences, so these
cycles really are induced. Suppress the surviving paths. The first
kind gives **side edges** on $X$ or $Y$, the second **links** between
shores. Forget the direct core edges. Deduplicate side edges; parallel
links may be kept, or ignored for the tests below.

### The inverse construction

For any two simple side graphs $A$ on $X$ and $B$ on $Y$, and list
$L$ of links $e=xy$, make a complete rectangle $Y\times X$. Add:

* for each $xx'$ in $A$, a row $D_{xx'}=\{x,x'\}$;
* for each $yy'$ in $B$, a column $b_{yy'}$ present only at $y,y'$;
* for each link $e=xy$, a column $t_e$ present at $y$ and in a new
  row $S_e=\{x,t_e\}$ only.

Write $H_y$ for the enlarged row at $y$. This recovers exactly the
surviving matrix. We prove the criterion for arbitrary such data, even
if some designated ports now have degree less than three.

## A cycle criterion

**Proposition.** The matrix has chain bags exactly when every simple
cycle in the combined port graph $A\cup B\cup L$ uses **exactly two**
links. A pair of parallel links is harmless.

A cycle with no links is a side cycle, giving an induced incidence
cycle of twice its length. A simple cycle with at least four links
selects a path cycle as a submatrix: keep just its ports, side-edge
rows and columns, and the private row and column of each used link.
The maximal runs on one shore are vertex-disjoint paths, possibly
singletons. There are $k\ge2$ runs per shore. Extra edges contribute
no entries once their private rows or columns have been removed.

**Why a path cycle fails.** For each $X$-run take a block of intents:
its singleton ports, its side rows and the private rows of links at
its ends. For each $Y$-run take its high rows and the sets
$R_{yy'}=X\cup\{b_{yy'}\}$ of its side edges. These really are intents.
High rows in different runs meet in $X$; adjacent ones meet in
$R_{yy'}$. An end singleton comes from $S_e\cap X$, an interior one
from consecutive side rows. The blocks are connected by covers:
singletons to incident two-element rows, and $R_{yy'}$ to both high
endpoints. For the latter, no extra intermediate intersection is
possible since only the two high endpoints contain the bridge.
Similarly $S_e$ is covered by $H_y$ because only they contain $t_e$.
Thus consecutive blocks meet across a cover. Distinct blocks on
the same shore are mutually incomparable: their base supports on
the first shore, or their nonempty extras over $X$ on the second,
are disjoint.

In a chain decomposition the union of the occurrence subtrees in
each connected block is a subtree. Choose one with deepest top in
the rooted bag tree. Its two cycle neighbours must both contain that
top, impossible because they are distinct blocks on the same shore.
Here the top of a subtree is its unique node nearest the root. If two subtrees meet, their tops lie on the same root-to-intersection path, and the deeper top belongs to both.
The incidence graph itself is chordal bipartite: a long induced cycle
cannot use a tag (the private row's other column supplies a chord
to the high row). A cycle using both a base column and a high row
but no tags has all core cross edges available. If it uses a side
row, both its base neighbours are adjacent to every high row, forcing
a four-cycle or a chord; dually for a bridge. A cycle confined to
one side would require a cycle in a union of paths.

## Testing without listing cycles

Reject side cycles first. For each component $a$ of the forest $A$
and $b$ of $B$, the nonempty list of links between them is a **patch**.
Use a simple quotient graph on components, one edge per patch. In
each component the **hull** of a patch is the minimal subtree spanning
its link endpoints, possibly one vertex. Each hull edge partitions
the patch's links into two nonempty sets by their endpoints.

The following tests are necessary if no bad cycle exists:

1. The quotient is a forest. Otherwise select one link per quotient
   cycle edge and join successive ends inside their distinct components.
2. In any one component, different patches' hulls share **no edge**.
   If they share an edge, each patch has an endpoint on each side
   of that cut. Choose one link of each patch on each side. Within
   each side join the two chosen ends; in each of the two opposite
   components join that patch's ends. This gives a simple four-link
   cycle. A shared vertex alone is allowed.
3. Within a patch each cut from one hull is compatible with each
   cut from the other: at least one of the four intersections of
   parts is empty. Otherwise choose one link per intersection. In
   each of the four disjoint half-trees join the two chosen ends,
   again giving a simple four-link cycle.

All joining paths here may have length zero. Their disjoint domains
ensure simplicity. We next prove sufficiency constructively.

### A common tree for one patch

The four-intersection test is the classical Buneman split-compatibility condition. The construction here retains one event per edge, even for identical splits, so both original rooted hulls can be recovered by contraction.

Root both hulls at the ends of the same chosen link. Label every
oriented edge by the nonempty set of links downstream. Within a hull
two labels are nested or disjoint. Across hulls they still are:
the fourth intersection contains the root link, so test 3 excludes
nonempty overlap with both differences nonempty.

Keep **one event per edge**, even for repeated labels. Number events
injectively in any order respecting root-first ancestry within each
hull. Order events by reverse inclusion of labels, breaking equality
by increasing number. This is a partial order; the predecessors of
each event are a chain since they contain its nonempty label. Give
each event its last strict predecessor as parent, or a new common
root if none. This is a tree: parents strictly decrease and every
event reaches the root. Its ancestry is the given order since the
predecessor chain loses just its last member at each step.

The order restricts to the original one on either hull. Indeed
overlapping labels there have comparable edges, and the numbering
preserves the direction even at equality. Contract all events from
the opposite hull (contract each event's incoming edge). What remains
is exactly the original rooted hull, since its edge ancestry and
therefore its parent relation are unchanged. Place each link at the
last event containing it, or the root if none. The events on its
root path are exactly those containing it, so both projections give
the required endpoints.

Thus every patch node carries one $X$-port and one $Y$-port. Each
port's occurrences are connected by contraction, each step changes
only one port along a side edge, and every link has a node carrying
both ends. The construction includes singleton hulls and repeated links.

### Joining patches

Make a separate one-port node for each port. For each hull vertex
join its one-port node by one edge to any node of that patch carrying
it. Join the one-port nodes directly across every side edge in no hull.
The result is a forest. To see this, first contract each patch tree
to a point. Inside one side component this replaces each hull's edges
by a star through its patch point. It preserves connectivity and adds
one vertex and one net edge per hull, because hulls share no edge.
Thus the local result is a tree. Local trees are identified at their
shared patch points according to the quotient forest, so the union
is a forest. Expanding the patch trees preserves this fact. Join
different trees arbitrarily. Every port still occurs on a connected
subtree, including at vertices where several hulls meet.

### Converting port labels to chain bags

For this positive direction we may pad the data. Give each original
port a link to a separate fresh opposite port and add three disjoint
fresh linked pairs, with no new side edges. This only adds leaf patches
and isolated pairs, with singleton hulls, so all tests still pass.
The old matrix is a submatrix. Now both shores have at least three
ports, and every port meets a link.

The padded intents are exactly the extremes $\varnothing,U$, the
base $X$, the singletons $\{x\}$, side rows $D_{xx'}$, private rows
$S_e$, bridge sets $R_{yy'}$ and high rows $H_y$. This follows by
intersection: two high rows share only the base and possibly their
bridge, and intersecting a two-element row gives that row, a singleton
port or the empty set. Distinct dummy pairs ensure the base is an
intersection and every port singleton is $X\cap S_e$ for some link.

Replace port labels by $\{x\}$ and $H_y$. Put $\varnothing,X,U$ in
every skeleton bag. For each step changing $x$ to $x'$ insert two
bags on that edge, containing respectively $\{x\},D_{xx'}$ and
$D_{xx'},\{x'\}$, keeping any common opposite label and the three
universal skeleton entries. Dually for $y,y'$ use $H_y,R_{yy'}$ and
$R_{yy'},H_{y'}$. Each side edge occurs exactly once as a step, either
inside a patch or directly between one-port nodes. Do not modify
arbitrary joins of different trees. Finally attach a leaf
$\{\{x\},S_e,H_y\}$ at the site of each link $e=xy$.

These are chains with connected occurrences. They witness all covers:
on the base side the only possible intermediate level between singletons
and $X$ consists of side rows, dually between $X$ and high rows of
bridge sets. The only private-row covers are to its singleton and high
endpoint. The extremes are covered on the skeleton. This proves
sufficiency by submatrix monotonicity, completing the cycle criterion.

## Minimality and recognition

Every path cycle is minimal. Its combined port graph is one simple
cycle. Deleting a side row or bridge removes that side edge. Deleting
a private row or tag leaves its mate pendant, so removes a link after
peeling. Deleting a base column or high row leaves the paths incident
to that port dangling; peel them from the cut ends. In each case the
remaining port graph is a forest, hence passes the criterion, and
restoring pendant vertices preserves chain bags. Long induced incidence
cycles are also minimal since proper submatrices are forests. Conversely
the reduction and the three failed tests always exhibit a member of
the list inside any negative matrix in the stated class.

`classify(rows, n)` in [core.py](core.py) takes integer row masks on
$n$ columns. It returns `chain bags` or a reason for rejection and
raises `ValueError` outside the high-degree-core domain. For $N$ total
incidence vertices, there are $O(N)$ side edges, links and patches
after removing the core edges. Scanning every side edge by a forest
search for every patch and comparing all cut pairs within patches
takes $O(N^3)$ elementary operations with ordinary constant-time table
access: for patch sizes $s_i$ the comparison bound is
$O(N^2\sum_i s_i)$. This is a simple polynomial bound, not an optimality
claim. The implementation uses Python sets and integer masks.

## Verification boundaries

* **Lean 4.19.0, Std** ([source](Refinement.lean), [axioms](LeanVerification.txt)).
  `refinement` proves the equivalence between absence of crossing
  downstream sets and the event hierarchy, `restriction` proves
  preservation of within-shore ancestry, and `parent` and `linkSite`
  prove existence of exact predecessor and link sites for a finite
  list covering all events. The separation into patches, graph and
  lattice reductions, tree assembly and minimality are paper arguments,
  not an end-to-end Lean proof.
* **Finite computation** ([audit](audit_core.py), [transcript](verification.log)).
  The [exhaustive elimination solver](../verify.py)
  agrees on all 158,104 in-domain 5 by 5 row multisets. All 4,608
  link sets over pairs of three-port forest shapes and 1,400 seeded
  examples also agree with direct simple-cycle enumeration. The 8 by 8
  example is chordal bipartite and negative, with all 16 single deletions
  positive. These experiments are not the proof of completeness.

From this directory, using Python 3.12 or later and Lean 4.19.0:

```bash
set -eo pipefail
python3 -I -B audit_core.py | diff -u verification.log -
lean -j1 -DwarningAsError=true Refinement.lean | diff -u LeanVerification.txt -
```

Unrefereed work prepared with substantial AI assistance. No priority, unrestricted classification, or complexity separation is claimed.

## Relation to prior work

Berry and Sigayret characterize dismantlability of the concept lattice via chordal bipartiteness of the incidence graph. That notion differs from the existence of a chordal completion of the cover graph using only comparable pairs; the v1 witness and the path-cycle witnesses distinguish them. The tree refinement uses the standard compatibility criterion for splits, not a new general compatibility theorem. The contribution here is the restricted incidence-matrix classification, including the reduction to port graphs, the assembly across patches, and the minimal path-cycle obstructions.

- A. Berry and A. Sigayret, [Dismantlable lattices in the mirror](https://sigayret.fr/rch/publis/13icfca.pdf), ICFCA 2013.
- P. Buneman, The recovery of trees from measures of dissimilarity, in *Mathematics in the Archaeological and Historical Sciences*, 1971, pp. 387–395. See also the [modern statement of split equivalence](https://doi.org/10.1007/s11538-021-00911-6).
