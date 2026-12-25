import Std

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

namespace CoreForests.PathCycles

/-!
# Complete-Core Path Cycles: All-Size Lattice, Obstruction, and Chain-Separator Classification

For any cycle half-length `k ≥ 2` and arbitrary side-path length vectors
`lenX lenY : Fin k → Nat`, we construct the complete-core path-cycle incidence matrix
of square order `n = 3k + ∑ lenX + ∑ lenY` and prove in Lean 4.19.0 (zero `sorry`,
standard axioms only):

1. `square_dim`: column count and row count both equal `3k + ∑ lenX + ∑ lenY`.
2. `chordalBipartite`: the bipartite incidence graph has no induced cycle of length `≥ 6`.
3. `isIntent_iff` and `intentCover_eval_iff`: the row-intersection concept lattice and its
   undirected cover graph are isomorphic to the explicit symbolic lattice `Code k lenX lenY`.
4. `noChainBags`: no path cycle admits a rooted chain-bag tree decomposition of its cover graph.
5. `allSize_pathCycle_separator_iff`: every incomparable pair of intents admits a chain
   separator (and in fact a maximal-chain separator) if and only if
   `3 ≤ k ∨ ((∃ i, 0 < lenX i) ∧ (∃ i, 0 < lenY i))`.
-/

/-- Base ports on shore `X`: run `i : Fin k` has `lenX i + 1` vertices `0, ..., lenX i`. -/
structure XPort (k : Nat) (lenX : Fin k → Nat) where
  run : Fin k
  idx : Fin (lenX run + 1)
  deriving DecidableEq

/-- High-row ports on shore `Y`: run `i : Fin k` has `lenY i + 1` vertices `0, ..., lenY i`. -/
structure YPort (k : Nat) (lenY : Fin k → Nat) where
  run : Fin k
  idx : Fin (lenY run + 1)
  deriving DecidableEq

/-- Side edges in `A` on shore `X`: edge `(i, j)` joins `(i, j)` and `(i, j + 1)`. -/
structure XEdge (k : Nat) (lenX : Fin k → Nat) where
  run : Fin k
  idx : Fin (lenX run)
  deriving DecidableEq

/-- Side (bridge) edges in `B` on shore `Y`: edge `(i, j)` joins `(i, j)` and `(i, j + 1)`. -/
structure YEdge (k : Nat) (lenY : Fin k → Nat) where
  run : Fin k
  idx : Fin (lenY run)
  deriving DecidableEq

/-- The `2k` cross-shore links around the cycle:
`(i, false)` joins the right end of `X_i` to the left end of `Y_i`;
`(i, true)` joins the left end of `X_{i+1}` to the right end of `Y_i`. -/
structure Link (k : Nat) where
  run : Fin k
  exitY : Bool
  deriving DecidableEq

def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ ⦃a b : α⦄, f a = f b → a = b

def cycNext {m : Nat} (hm : 2 ≤ m) (u : Fin m) : Fin m :=
  if h : u.1 + 1 < m then ⟨u.1 + 1, h⟩ else ⟨0, by omega⟩

def cycPrev {m : Nat} (hm : 2 ≤ m) (u : Fin m) : Fin m :=
  if h : u.1 = 0 then ⟨m - 1, by omega⟩ else ⟨u.1 - 1, by omega⟩

@[simp] theorem val_cycNext {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    (cycNext hm u).1 = if u.1 + 1 < m then u.1 + 1 else 0 := by
  unfold cycNext; split <;> rfl

@[simp] theorem val_cycPrev {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    (cycPrev hm u).1 = if u.1 = 0 then m - 1 else u.1 - 1 := by
  unfold cycPrev; split <;> rfl

theorem cycNext_cycPrev {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    cycNext hm (cycPrev hm u) = u := by
  rcases u with ⟨v, hv⟩
  apply Fin.ext
  simp only [val_cycNext, val_cycPrev]
  split <;> split <;> omega

theorem cycPrev_cycNext {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    cycPrev hm (cycNext hm u) = u := by
  rcases u with ⟨v, hv⟩
  apply Fin.ext
  simp only [val_cycNext, val_cycPrev]
  split <;> split <;> omega

theorem cycNext_ne_self {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    cycNext hm u ≠ u := by
  rcases u with ⟨v, hv⟩
  intro h
  have hv' := congrArg Fin.val h
  simp only [val_cycNext] at hv'
  split at hv' <;> omega

theorem cycPrev_ne_self {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    cycPrev hm u ≠ u := by
  intro h
  have h' := congrArg (cycNext hm) h
  rw [cycNext_cycPrev hm] at h'
  exact cycNext_ne_self hm u h'.symm

abbrev nextRun {k : Nat} (hk : 2 ≤ k) (i : Fin k) : Fin k := cycNext hk i
abbrev prevRun {k : Nat} (hk : 2 ≤ k) (i : Fin k) : Fin k := cycPrev hk i

theorem nextRun_prevRun {k : Nat} (hk : 2 ≤ k) (i : Fin k) :
    nextRun hk (prevRun hk i) = i := cycNext_cycPrev hk i

theorem prevRun_nextRun {k : Nat} (hk : 2 ≤ k) (i : Fin k) :
    prevRun hk (nextRun hk i) = i := cycPrev_cycNext hk i

theorem nextRun_ne_self {k : Nat} (hk : 2 ≤ k) (i : Fin k) :
    nextRun hk i ≠ i := cycNext_ne_self hk i

/-- `X`-endpoint of a link `e`. -/
def linkX {k : Nat} (hk : 2 ≤ k) (lenX : Fin k → Nat) (e : Link k) : XPort k lenX :=
  match e.exitY with
  | false => ⟨e.run, ⟨lenX e.run, Nat.lt_succ_self _⟩⟩
  | true => ⟨nextRun hk e.run, ⟨0, Nat.zero_lt_succ _⟩⟩

/-- `Y`-endpoint of a link `e`. -/
def linkY {k : Nat} (lenY : Fin k → Nat) (e : Link k) : YPort k lenY :=
  match e.exitY with
  | false => ⟨e.run, ⟨0, Nat.zero_lt_succ _⟩⟩
  | true => ⟨e.run, ⟨lenY e.run, Nat.lt_succ_self _⟩⟩

/-- Columns of the path-cycle matrix: base ports `X`, bridge columns `B`, and link tags `L`. -/
inductive Col (k : Nat) (lenX lenY : Fin k → Nat) where
  | base : XPort k lenX → Col k lenX lenY
  | bridge : YEdge k lenY → Col k lenX lenY
  | tag : Link k → Col k lenX lenY
  deriving DecidableEq

/-- Rows of the path-cycle matrix: high rows `Y`, side rows `A`, and private link rows `L`. -/
inductive Row (k : Nat) (lenX lenY : Fin k → Nat) where
  | high : YPort k lenY → Row k lenX lenY
  | side : XEdge k lenX → Row k lenX lenY
  | priv : Link k → Row k lenX lenY
  deriving DecidableEq

/-- The 0-1 incidence matrix of the complete-core path cycle `(k, lenX, lenY)`. -/
def inc {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (r : Row k lenX lenY) (c : Col k lenX lenY) : Bool :=
  match r, c with
  | .high _, .base _ => true
  | .high y, .bridge b =>
      decide (b.run = y.run ∧ (y.idx.1 = b.idx.1 ∨ y.idx.1 = b.idx.1 + 1))
  | .high y, .tag e => decide (linkY lenY e = y)
  | .side a, .base x =>
      decide (a.run = x.run ∧ (x.idx.1 = a.idx.1 ∨ x.idx.1 = a.idx.1 + 1))
  | .side _, .bridge _ => false
  | .side _, .tag _ => false
  | .priv e, .base x => decide (linkX hk lenX e = x)
  | .priv _, .bridge _ => false
  | .priv e, .tag e' => decide (e = e')

/-! ## Exact Transpose Duality -/

def dualLenY {k : Nat} (hk : 2 ≤ k) (lenX : Fin k → Nat) : Fin k → Nat :=
  fun i => lenX (nextRun hk i)

def dualLink {k : Nat} (hk : 2 ≤ k) (e : Link k) : Link k :=
  match e.exitY with
  | false => ⟨prevRun hk e.run, true⟩
  | true => ⟨e.run, false⟩

def dualRowToCol {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Row k lenX lenY → Col k lenY (dualLenY hk lenX)
  | .high y => .base ⟨y.run, y.idx⟩
  | .side a =>
      .bridge ⟨prevRun hk a.run,
        ⟨a.idx.1, by simp [dualLenY, nextRun_prevRun hk]⟩⟩
  | .priv e => .tag (dualLink hk e)

def dualColToRow {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Col k lenX lenY → Row k lenY (dualLenY hk lenX)
  | .base x =>
      .high ⟨prevRun hk x.run,
        ⟨x.idx.1, by simp [dualLenY, nextRun_prevRun hk]⟩⟩
  | .bridge b => .side ⟨b.run, b.idx⟩
  | .tag e => .priv (dualLink hk e)

theorem dualLink_inj {k : Nat} (hk : 2 ≤ k) :
    Injective (dualLink hk) := by
  intro ⟨r1, b1⟩ ⟨r2, b2⟩ h
  cases b1 <;> cases b2 <;> simp [dualLink] at h
  · have h' := congrArg (nextRun hk) h
    rw [nextRun_prevRun hk, nextRun_prevRun hk] at h'
    subst h'
    rfl
  · subst h
    rfl

theorem dualRowToCol_inj {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Injective (@dualRowToCol k hk lenX lenY) := by
  intro r1 r2 h
  cases r1 <;> cases r2 <;> try contradiction
  · rename_i y1 y2
    dsimp only [dualRowToCol] at h
    injection h with h'
    rcases y1 with ⟨yr1, ⟨yi1, _⟩⟩
    rcases y2 with ⟨yr2, ⟨yi2, _⟩⟩
    have hr : yr1 = yr2 := congrArg XPort.run h'
    have hi : yi1 = yi2 := congrArg (fun p => p.idx.1) h'
    subst hr; subst hi; rfl
  · rename_i a1 a2
    dsimp only [dualRowToCol] at h
    injection h with h'
    rcases a1 with ⟨ar1, ⟨ai1, _⟩⟩
    rcases a2 with ⟨ar2, ⟨ai2, _⟩⟩
    have hr : prevRun hk ar1 = prevRun hk ar2 := congrArg YEdge.run h'
    have hi : ai1 = ai2 := congrArg (fun p => p.idx.1) h'
    have hr' := congrArg (nextRun hk) hr
    rw [nextRun_prevRun hk, nextRun_prevRun hk] at hr'
    subst hr'; subst hi; rfl
  · dsimp only [dualRowToCol] at h
    injection h with h'
    exact congrArg Row.priv (dualLink_inj hk h')

theorem dualColToRow_inj {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Injective (@dualColToRow k hk lenX lenY) := by
  intro c1 c2 h
  cases c1 <;> cases c2 <;> try contradiction
  · rename_i x1 x2
    dsimp only [dualColToRow] at h
    injection h with h'
    rcases x1 with ⟨xr1, ⟨xi1, _⟩⟩
    rcases x2 with ⟨xr2, ⟨xi2, _⟩⟩
    have hr : prevRun hk xr1 = prevRun hk xr2 := congrArg YPort.run h'
    have hi : xi1 = xi2 := congrArg (fun p => p.idx.1) h'
    have hr' := congrArg (nextRun hk) hr
    rw [nextRun_prevRun hk, nextRun_prevRun hk] at hr'
    subst hr'; subst hi; rfl
  · rename_i b1 b2
    dsimp only [dualColToRow] at h
    injection h with h'
    rcases b1 with ⟨br1, ⟨bi1, _⟩⟩
    rcases b2 with ⟨br2, ⟨bi2, _⟩⟩
    have hr : br1 = br2 := congrArg XEdge.run h'
    have hi : bi1 = bi2 := congrArg (fun p => p.idx.1) h'
    subst hr; subst hi; rfl
  · dsimp only [dualColToRow] at h
    injection h with h'
    exact congrArg Col.tag (dualLink_inj hk h')

private theorem xport_eq_iff {k : Nat} {lenX : Fin k → Nat} (p q : XPort k lenX) :
    p = q ↔ p.run = q.run ∧ p.idx.1 = q.idx.1 := by
  rcases p with ⟨pr, ⟨pi, _⟩⟩
  rcases q with ⟨qr, ⟨qi, _⟩⟩
  constructor
  · intro h; exact ⟨congrArg XPort.run h, congrArg (fun s => s.idx.1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem yport_eq_iff {k : Nat} {lenY : Fin k → Nat} (p q : YPort k lenY) :
    p = q ↔ p.run = q.run ∧ p.idx.1 = q.idx.1 := by
  rcases p with ⟨pr, ⟨pi, _⟩⟩
  rcases q with ⟨qr, ⟨qi, _⟩⟩
  constructor
  · intro h; exact ⟨congrArg YPort.run h, congrArg (fun s => s.idx.1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem inc_dual {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (r : Row k lenX lenY) (c : Col k lenX lenY) :
    inc hk (dualColToRow hk c) (dualRowToCol hk r) = inc hk r c := by
  cases r with
  | high y =>
    cases c with
    | base x => rfl
    | bridge b =>
      simp [dualColToRow, dualRowToCol, inc]
    | tag e =>
      rcases e with ⟨er, eb⟩
      rcases y with ⟨yr, ⟨yi, hyi⟩⟩
      cases eb
      · simp only [dualColToRow, dualRowToCol, dualLink, inc, linkX, linkY,
          decide_eq_decide, xport_eq_iff, yport_eq_iff, nextRun_prevRun hk]
      · simp only [dualColToRow, dualRowToCol, dualLink, inc, linkX, linkY,
          decide_eq_decide, xport_eq_iff, yport_eq_iff]
  | side a =>
    cases c with
    | base x =>
      simp only [dualColToRow, dualRowToCol, inc, decide_eq_decide]
      constructor
      · rintro ⟨hr, hi⟩
        have hr' := congrArg (nextRun hk) hr
        rw [nextRun_prevRun hk, nextRun_prevRun hk] at hr'
        exact ⟨hr', hi⟩
      · rintro ⟨hr, hi⟩
        exact ⟨congrArg (prevRun hk) hr, hi⟩
    | bridge _ => rfl
    | tag _ => rfl
  | priv e =>
    cases c with
    | base x =>
      rcases e with ⟨er, eb⟩
      rcases x with ⟨xr, ⟨xi, hxi⟩⟩
      cases eb
      · simp only [dualColToRow, dualRowToCol, dualLink, inc, linkX, linkY, dualLenY,
          decide_eq_decide, xport_eq_iff, yport_eq_iff, nextRun_prevRun hk]
        constructor
        · rintro ⟨hr, hi⟩
          have hr' := congrArg (nextRun hk) hr
          rw [nextRun_prevRun hk, nextRun_prevRun hk] at hr'
          exact ⟨hr', hi⟩
        · rintro ⟨hr, hi⟩
          exact ⟨congrArg (prevRun hk) hr, hi⟩
      · simp only [dualColToRow, dualRowToCol, dualLink, inc, linkX, linkY, dualLenY,
          decide_eq_decide, xport_eq_iff, yport_eq_iff]
        constructor
        · rintro ⟨hr, hi⟩
          have hr' := congrArg (nextRun hk) hr
          rw [nextRun_prevRun hk] at hr'
          exact ⟨hr', hi⟩
        · rintro ⟨hr, hi⟩
          have hr' := congrArg (prevRun hk) hr
          rw [prevRun_nextRun hk] at hr'
          exact ⟨hr', hi⟩
    | bridge _ => rfl
    | tag e' =>
      simp only [dualColToRow, dualRowToCol, inc, decide_eq_decide]
      exact ⟨fun h => (dualLink_inj hk h).symm, fun h => congrArg (dualLink hk) h.symm⟩

/-! ## Finite Enumeration and Square Matrix Dimension `3k + ∑ lenX + ∑ lenY` -/

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => exact List.Mem.head _
    | succ j =>
      exact List.Mem.tail _ (List.mem_map.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ hv⟩, ih _, rfl⟩)

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    refine ⟨?_, List.Pairwise.map Fin.succ (fun a b h heq => h (Fin.succ_inj.mp heq)) ih⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
    exact Fin.succ_ne_zero a ha

def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun i : Fin n => f i.succ)

theorem length_flatMap_finList {n : Nat} {α : Type} (g : Fin n → List α)
    (f : Fin n → Nat) (hlen : ∀ i, (g i).length = f i) :
    ((finList n).flatMap g).length = sumFin f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finList, List.flatMap_cons, List.length_append, hlen ⟨0, Nat.zero_lt_succ n⟩,
      sumFin]
    have hmap : ((finList n).map Fin.succ).flatMap g =
        (finList n).flatMap (fun i => g i.succ) := by
      induction (finList n) with
      | nil => rfl
      | cons x xs ihs => simp [ihs]
    rw [hmap, ih (fun i => g i.succ) (fun i => f i.succ) (fun i => hlen i.succ)]

theorem sumFin_add_one {n : Nat} (f : Fin n → Nat) :
    sumFin (fun i => f i + 1) = sumFin f + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.succ)]
    omega

def allXPorts (k : Nat) (lenX : Fin k → Nat) : List (XPort k lenX) :=
  (finList k).flatMap (fun i => (finList (lenX i + 1)).map (fun j => ⟨i, j⟩))

def allYPorts (k : Nat) (lenY : Fin k → Nat) : List (YPort k lenY) :=
  (finList k).flatMap (fun i => (finList (lenY i + 1)).map (fun j => ⟨i, j⟩))

def allXEdges (k : Nat) (lenX : Fin k → Nat) : List (XEdge k lenX) :=
  (finList k).flatMap (fun i => (finList (lenX i)).map (fun j => ⟨i, j⟩))

def allYEdges (k : Nat) (lenY : Fin k → Nat) : List (YEdge k lenY) :=
  (finList k).flatMap (fun i => (finList (lenY i)).map (fun j => ⟨i, j⟩))

def allLinks (k : Nat) : List (Link k) :=
  (finList k).flatMap (fun i => [⟨i, false⟩, ⟨i, true⟩])

def allCols (k : Nat) (lenX lenY : Fin k → Nat) : List (Col k lenX lenY) :=
  (allXPorts k lenX).map Col.base ++
  (allYEdges k lenY).map Col.bridge ++
  (allLinks k).map Col.tag

def allRows (k : Nat) (lenX lenY : Fin k → Nat) : List (Row k lenX lenY) :=
  (allYPorts k lenY).map Row.high ++
  (allXEdges k lenX).map Row.side ++
  (allLinks k).map Row.priv

theorem mem_allCols {k : Nat} {lenX lenY : Fin k → Nat} (c : Col k lenX lenY) :
    c ∈ allCols k lenX lenY := by
  simp only [allCols, List.mem_append, List.mem_map]
  cases c with
  | base x =>
    left; left
    refine ⟨x, ?_, rfl⟩
    simp only [allXPorts, List.mem_flatMap, List.mem_map]
    exact ⟨x.run, mem_finList x.run, x.idx, mem_finList x.idx, rfl⟩
  | bridge b =>
    left; right
    refine ⟨b, ?_, rfl⟩
    simp only [allYEdges, List.mem_flatMap, List.mem_map]
    exact ⟨b.run, mem_finList b.run, b.idx, mem_finList b.idx, rfl⟩
  | tag e =>
    right
    refine ⟨e, ?_, rfl⟩
    simp only [allLinks, List.mem_flatMap]
    refine ⟨e.run, mem_finList e.run, ?_⟩
    cases h : e.exitY <;> simp [List.mem_cons]
    · exact Or.inl (by cases e; simp_all)
    · exact Or.inr (by cases e; simp_all)

theorem mem_allRows {k : Nat} {lenX lenY : Fin k → Nat} (r : Row k lenX lenY) :
    r ∈ allRows k lenX lenY := by
  simp only [allRows, List.mem_append, List.mem_map]
  cases r with
  | high y =>
    left; left
    refine ⟨y, ?_, rfl⟩
    simp only [allYPorts, List.mem_flatMap, List.mem_map]
    exact ⟨y.run, mem_finList y.run, y.idx, mem_finList y.idx, rfl⟩
  | side a =>
    left; right
    refine ⟨a, ?_, rfl⟩
    simp only [allXEdges, List.mem_flatMap, List.mem_map]
    exact ⟨a.run, mem_finList a.run, a.idx, mem_finList a.idx, rfl⟩
  | priv e =>
    right
    refine ⟨e, ?_, rfl⟩
    simp only [allLinks, List.mem_flatMap]
    refine ⟨e.run, mem_finList e.run, ?_⟩
    cases h : e.exitY <;> simp [List.mem_cons]
    · exact Or.inl (by cases e; simp_all)
    · exact Or.inr (by cases e; simp_all)

theorem sumFin_const (n c : Nat) : sumFin (fun (_ : Fin n) => c) = c * n := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_succ]
    omega

theorem length_allLinks (k : Nat) : (allLinks k).length = 2 * k := by
  have h := length_flatMap_finList (fun i : Fin k => ([⟨i, false⟩, ⟨i, true⟩] : List (Link k)))
    (fun _ => 2) (fun _ => rfl)
  simp only [allLinks]
  rw [h, sumFin_const]

theorem square_dim (k : Nat) (lenX lenY : Fin k → Nat) :
    (allCols k lenX lenY).length = 3 * k + sumFin lenX + sumFin lenY ∧
    (allRows k lenX lenY).length = 3 * k + sumFin lenX + sumFin lenY := by
  have hxP : (allXPorts k lenX).length = sumFin lenX + k := by
    rw [allXPorts, length_flatMap_finList _ (fun i => lenX i + 1)
      (fun i => by simp [length_finList]), sumFin_add_one]
  have hyP : (allYPorts k lenY).length = sumFin lenY + k := by
    rw [allYPorts, length_flatMap_finList _ (fun i => lenY i + 1)
      (fun i => by simp [length_finList]), sumFin_add_one]
  have hxE : (allXEdges k lenX).length = sumFin lenX :=
    length_flatMap_finList _ lenX (fun i => by simp [length_finList])
  have hyE : (allYEdges k lenY).length = sumFin lenY :=
    length_flatMap_finList _ lenY (fun i => by simp [length_finList])
  have hL := length_allLinks k
  simp only [allCols, allRows, List.length_append, List.length_map, hxP, hyP, hxE, hyE, hL]
  constructor <;> omega

/-! ## Chordal Bipartiteness for All Complete-Core Path Cycles -/

abbrev BipVertex (k : Nat) (lenX lenY : Fin k → Nat) :=
  Row k lenX lenY ⊕ Col k lenX lenY

def bipAdj {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : BipVertex k lenX lenY) : Prop :=
  match u, v with
  | .inl r, .inr c => inc hk r c = true
  | .inr c, .inl r => inc hk r c = true
  | _, _ => False

def cycAdj (m : Nat) (u v : Fin m) : Prop :=
  u ≠ v ∧ ((v.1 = (u.1 + 1) % m) ∨ (u.1 = (v.1 + 1) % m))

structure InducedCycle {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (m : Nat) (f : Fin m → BipVertex k lenX lenY) : Prop where
  inj : Injective f
  iff_adj : ∀ u v : Fin m, bipAdj hk (f u) (f v) ↔ cycAdj m u v

private theorem cycAdj_symm {m : Nat} {u v : Fin m} (h : cycAdj m u v) : cycAdj m v u :=
  ⟨h.1.symm, h.2.symm⟩

private theorem mod_succ_eq_cycNext {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    (u.1 + 1) % m = (cycNext hm u).1 := by
  rcases u with ⟨v, hv⟩
  by_cases hlt : v + 1 < m
  · simp [cycNext, hlt, Nat.mod_eq_of_lt hlt]
  · have heq : v + 1 = m := by omega
    simp [cycNext, hlt, heq, Nat.mod_self]

private theorem cycAdj_iff {m : Nat} (hm : 2 ≤ m) (u v : Fin m) :
    cycAdj m u v ↔ v = cycPrev hm u ∨ v = cycNext hm u := by
  constructor
  · rintro ⟨_, h1 | h2⟩
    · right
      rw [mod_succ_eq_cycNext hm u] at h1
      exact Fin.ext h1
    · left
      rw [mod_succ_eq_cycNext hm v] at h2
      have hu : u = cycNext hm v := Fin.ext h2
      rw [hu, cycPrev_cycNext hm]
  · rintro (rfl | rfl)
    · refine ⟨(cycPrev_ne_self hm u).symm, Or.inr ?_⟩
      rw [mod_succ_eq_cycNext hm (cycPrev hm u), cycNext_cycPrev hm]
    · refine ⟨(cycNext_ne_self hm u).symm, Or.inl ?_⟩
      rw [mod_succ_eq_cycNext hm u]

private theorem cycPrev_adj {m : Nat} (hm : 6 ≤ m) (u : Fin m) :
    cycAdj m u (cycPrev (by omega) u) :=
  (cycAdj_iff (by omega) u _).mpr (Or.inl rfl)

private theorem cycNext_adj {m : Nat} (hm : 6 ≤ m) (u : Fin m) :
    cycAdj m u (cycNext (by omega) u) :=
  (cycAdj_iff (by omega) u _).mpr (Or.inr rfl)

private theorem cycPrev_ne_cycNext {m : Nat} (hm : 6 ≤ m) (u : Fin m) :
    cycPrev (by omega) u ≠ cycNext (by omega) u := by
  rcases u with ⟨v, hv⟩
  intro h
  have hv' := congrArg Fin.val h
  simp only [val_cycPrev, val_cycNext] at hv'
  split at hv' <;> split at hv' <;> omega

private theorem cycAdj_UniqueTwo {m : Nat} (hm : 6 ≤ m) (u w : Fin m)
    (hadj : cycAdj m u w) :
    w = cycPrev (by omega) u ∨ w = cycNext (by omega) u :=
  (cycAdj_iff (by omega) u w).mp hadj

private theorem cycPrev2_ne_cycNext2 {m : Nat} (hm : 6 ≤ m) (u : Fin m) :
    cycPrev (by omega) (cycPrev (by omega) u) ≠
    cycNext (by omega) (cycNext (by omega) u) := by
  rcases u with ⟨v, hv⟩
  intro h
  have hv' := congrArg Fin.val h
  simp only [val_cycPrev, val_cycNext] at hv'
  split at hv' <;> split at hv' <;> split at hv' <;> split at hv' <;> omega

private theorem not_cycAdj_prev2_next1 {m : Nat} (hm : 6 ≤ m) (u : Fin m) :
    ¬cycAdj m (cycPrev (by omega) (cycPrev (by omega) u)) (cycNext (by omega) u) := by
  have hm2 : 2 ≤ m := by omega
  rw [cycAdj_iff hm2]
  rintro (h | h)
  · have h' := congrArg (cycNext hm2) h
    rw [cycNext_cycPrev hm2] at h'
    exact cycPrev2_ne_cycNext2 hm u h'.symm
  · rw [cycNext_cycPrev hm2] at h
    exact cycPrev_ne_cycNext hm u h.symm

private theorem no_deg2_chord {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {m : Nat} (hm : 6 ≤ m) {f : Fin m → BipVertex k lenX lenY}
    (hc : InducedCycle hk m f)
    (u : Fin m) (v1 v2 : BipVertex k lenX lenY)
    (honly : ∀ z, bipAdj hk (f u) z → z = v1 ∨ z = v2)
    (w1 : BipVertex k lenX lenY)
    (honly1 : ∀ z, bipAdj hk v1 z → z = f u ∨ z = w1)
    (hchord : bipAdj hk w1 v2) : False := by
  have hm2 : 2 ≤ m := by omega
  let um1 : Fin m := cycPrev hm2 u
  let up1 : Fin m := cycNext hm2 u
  have hadj_m1 : bipAdj hk (f u) (f um1) := (hc.iff_adj u um1).mpr (cycPrev_adj hm u)
  have hadj_p1 : bipAdj hk (f u) (f up1) := (hc.iff_adj u up1).mpr (cycNext_adj hm u)
  have hneq : f um1 ≠ f up1 := fun h => cycPrev_ne_cycNext hm u (hc.inj h)
  have hpair : (f um1 = v1 ∧ f up1 = v2) ∨ (f um1 = v2 ∧ f up1 = v1) := by
    rcases honly (f um1) hadj_m1 with hm1 | hm1 <;>
    rcases honly (f up1) hadj_p1 with hp1 | hp1
    · exfalso; exact hneq (hm1.trans hp1.symm)
    · exact Or.inl ⟨hm1, hp1⟩
    · exact Or.inr ⟨hm1, hp1⟩
    · exfalso; exact hneq (hm1.trans hp1.symm)
  suffices ∀ a b : Fin m, cycAdj m u a → cycAdj m u b → a ≠ b →
      f a = v1 → f b = v2 → False by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact this um1 up1 (cycPrev_adj hm u) (cycNext_adj hm u)
        (cycPrev_ne_cycNext hm u) h1 h2
    · exact this up1 um1 (cycNext_adj hm u) (cycPrev_adj hm u)
        (Ne.symm (cycPrev_ne_cycNext hm u)) h2 h1
  intro a b hua hub hab ha hb
  let am1 : Fin m := cycPrev hm2 a
  let ap1 : Fin m := cycNext hm2 a
  have hne_m1p1 : am1 ≠ ap1 := cycPrev_ne_cycNext hm a
  have hc_ex : ∃ c : Fin m, cycAdj m a c ∧ c ≠ u := by
    by_cases h1 : am1 = u
    · exact ⟨ap1, cycNext_adj hm a, fun h2 => hne_m1p1 (h1.trans h2.symm)⟩
    · exact ⟨am1, cycPrev_adj hm a, h1⟩
  rcases hc_ex with ⟨c, hac, hcu⟩
  have hadj_ac : bipAdj hk v1 (f c) := by
    rw [← ha]; exact (hc.iff_adj a c).mpr hac
  rcases honly1 (f c) hadj_ac with hfc_u | hfc_w1
  · exact hcu (hc.inj hfc_u)
  · have hadj_cb : bipAdj hk (f c) (f b) := by rw [hfc_w1, hb]; exact hchord
    have hcyc_cb : cycAdj m c b := (hc.iff_adj c b).mp hadj_cb
    rcases cycAdj_UniqueTwo hm u a hua with rfl | rfl <;>
    rcases cycAdj_UniqueTwo hm u b hub with rfl | rfl
    · exact hab rfl
    · rcases cycAdj_UniqueTwo hm (cycPrev hm2 u) c hac with rfl | rfl
      · exact not_cycAdj_prev2_next1 hm u hcyc_cb
      · exact hcu (cycNext_cycPrev hm2 u)
    · rcases cycAdj_UniqueTwo hm (cycNext hm2 u) c hac with rfl | rfl
      · exact hcu (cycPrev_cycNext hm2 u)
      · have hsym := cycAdj_symm hcyc_cb
        have hbad := not_cycAdj_prev2_next1 hm (cycNext hm2 u)
        rw [cycPrev_cycNext hm2] at hbad
        exact hbad hsym
    · exact hab rfl

private theorem no_tag_in_long_cycle {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {m : Nat} (hm : 6 ≤ m) {f : Fin m → BipVertex k lenX lenY}
    (hc : InducedCycle hk m f) (u : Fin m) (e : Link k) :
    f u ≠ .inr (.tag e) := by
  intro hfu
  refine no_deg2_chord hm hc u (.inl (.priv e)) (.inl (.high (linkY lenY e))) ?_
    (.inr (.base (linkX hk lenX e))) ?_ rfl
  · intro z hz
    rw [hfu] at hz
    cases z with
    | inl r =>
      cases r with
      | high y =>
        simp only [bipAdj, inc, decide_eq_true_eq] at hz
        exact Or.inr (by rw [hz])
      | side _ => simp [bipAdj, inc] at hz
      | priv e' =>
        simp only [bipAdj, inc, decide_eq_true_eq] at hz
        exact Or.inl (by rw [hz])
    | inr _ => simp [bipAdj] at hz
  · intro z hz
    cases z with
    | inl _ => simp [bipAdj] at hz
    | inr c =>
      cases c with
      | base x =>
        simp only [bipAdj, inc, decide_eq_true_eq] at hz
        exact Or.inr (by rw [hz])
      | bridge _ => simp [bipAdj, inc] at hz
      | tag e' =>
        simp only [bipAdj, inc, decide_eq_true_eq] at hz
        exact Or.inl (by rw [hfu, hz])

private theorem no_priv_in_long_cycle {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {m : Nat} (hm : 6 ≤ m) {f : Fin m → BipVertex k lenX lenY}
    (hc : InducedCycle hk m f) (u : Fin m) (e : Link k) :
    f u ≠ .inl (.priv e) := by
  intro hfu
  have hm2 : 2 ≤ m := by omega
  let up1 : Fin m := cycNext hm2 u
  let um1 : Fin m := cycPrev hm2 u
  have h1 : bipAdj hk (.inl (.priv e)) (f um1) := by
    rw [← hfu]; exact (hc.iff_adj u um1).mpr (cycPrev_adj hm u)
  have h2 : bipAdj hk (.inl (.priv e)) (f up1) := by
    rw [← hfu]; exact (hc.iff_adj u up1).mpr (cycNext_adj hm u)
  have hchar : ∀ z : BipVertex k lenX lenY, bipAdj hk (.inl (.priv e)) z →
      z = .inr (.base (linkX hk lenX e)) ∨ z = .inr (.tag e) := by
    intro z hz
    cases z with
    | inl _ => simp [bipAdj] at hz
    | inr c =>
      cases c with
      | base x =>
        simp only [bipAdj, inc, decide_eq_true_eq] at hz
        exact Or.inl (by rw [hz])
      | bridge _ => simp [bipAdj, inc] at hz
      | tag e' =>
        simp only [bipAdj, inc, decide_eq_true_eq] at hz
        exact Or.inr (by rw [hz])
  rcases hchar (f um1) h1 with hm1 | hm1
  · rcases hchar (f up1) h2 with hp1 | hp1
    · exact cycPrev_ne_cycNext hm u (hc.inj (hm1.trans hp1.symm))
    · exact no_tag_in_long_cycle hm hc up1 e hp1
  · exact no_tag_in_long_cycle hm hc um1 e hm1

private theorem not_two_high_two_base {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {m : Nat} (hm : 6 ≤ m) {f : Fin m → BipVertex k lenX lenY}
    (hc : InducedCycle hk m f)
    (u1 u2 v1 v2 : Fin m) (hu : u1 ≠ u2) (hv : v1 ≠ v2)
    (y1 y2 : YPort k lenY) (x1 x2 : XPort k lenX)
    (hy1 : f u1 = .inl (.high y1)) (hy2 : f u2 = .inl (.high y2))
    (hx1 : f v1 = .inr (.base x1)) (hx2 : f v2 = .inr (.base x2)) : False := by
  have hm2 : 2 ≤ m := by omega
  have hadj11 : cycAdj m u1 v1 := (hc.iff_adj u1 v1).mp (by rw [hy1, hx1]; rfl)
  have hadj12 : cycAdj m u1 v2 := (hc.iff_adj u1 v2).mp (by rw [hy1, hx2]; rfl)
  have hadj21 : cycAdj m u2 v1 := (hc.iff_adj u2 v1).mp (by rw [hy2, hx1]; rfl)
  have hadj22 : cycAdj m u2 v2 := (hc.iff_adj u2 v2).mp (by rw [hy2, hx2]; rfl)
  let p : Fin m := cycPrev hm2 u1
  let q : Fin m := cycNext hm2 u1
  have hpq : (v1 = p ∧ v2 = q) ∨ (v1 = q ∧ v2 = p) := by
    rcases cycAdj_UniqueTwo hm u1 v1 hadj11 with h1 | h1 <;>
    rcases cycAdj_UniqueTwo hm u1 v2 hadj12 with h2 | h2
    · exact absurd (h1.trans h2.symm) hv
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hv
  have hadj_p : cycAdj m p u2 := by
    rcases hpq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact cycAdj_symm hadj21
    · exact cycAdj_symm hadj22
  have hadj_q : cycAdj m q u2 := by
    rcases hpq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact cycAdj_symm hadj22
    · exact cycAdj_symm hadj21
  rcases cycAdj_UniqueTwo hm p u2 hadj_p with hu2p | hu2p
  · rcases cycAdj_UniqueTwo hm q u2 hadj_q with hu2q | hu2q
    · rw [cycPrev_cycNext hm2] at hu2q
      exact hu hu2q.symm
    · exact cycPrev2_ne_cycNext2 hm u1 (hu2p.symm.trans hu2q)
  · rw [cycNext_cycPrev hm2] at hu2p
    exact hu hu2p.symm

private theorem no_long_cycle_le_one_high {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {m : Nat} (hm : 6 ≤ m) {f : Fin m → BipVertex k lenX lenY}
    (hc : InducedCycle hk m f)
    (hle1 : ∀ u1 u2 : Fin m, ∀ y1 y2 : YPort k lenY,
      f u1 = .inl (.high y1) → f u2 = .inl (.high y2) → u1 = u2) : False := by
  have hm2 : 2 ≤ m := by omega
  have hno_bridge : ∀ u : Fin m, ∀ b : YEdge k lenY, f u ≠ .inr (.bridge b) := by
    intro u b hfu
    let um1 : Fin m := cycPrev hm2 u
    let up1 : Fin m := cycNext hm2 u
    have h1 : bipAdj hk (.inr (.bridge b)) (f um1) := by
      rw [← hfu]; exact (hc.iff_adj u um1).mpr (cycPrev_adj hm u)
    have h2 : bipAdj hk (.inr (.bridge b)) (f up1) := by
      rw [← hfu]; exact (hc.iff_adj u up1).mpr (cycNext_adj hm u)
    have hhigh : ∀ z : BipVertex k lenX lenY,
        bipAdj hk (.inr (.bridge b)) z → ∃ y, z = .inl (.high y) := by
      intro z hz
      cases z with
      | inl r =>
        cases r with
        | high y => exact ⟨y, rfl⟩
        | side _ => simp [bipAdj, inc] at hz
        | priv _ => simp [bipAdj, inc] at hz
      | inr _ => simp [bipAdj] at hz
    rcases hhigh (f um1) h1 with ⟨y1, hy1⟩
    rcases hhigh (f up1) h2 with ⟨y2, hy2⟩
    exact cycPrev_ne_cycNext hm u (hle1 um1 up1 y1 y2 hy1 hy2)
  have hcol_base : ∀ u : Fin m, ∀ c : Col k lenX lenY,
      f u = .inr c → ∃ x : XPort k lenX, c = .base x := by
    intro u c hfu
    cases c with
    | base x => exact ⟨x, rfl⟩
    | bridge b => exact absurd hfu (hno_bridge u b)
    | tag e => exact absurd hfu (no_tag_in_long_cycle hm hc u e)
  by_cases hhas_high : ∃ u0 : Fin m, ∃ y0 : YPort k lenY, f u0 = .inl (.high y0)
  · rcases hhas_high with ⟨u0, y0, hy0⟩
    let u1 : Fin m := cycNext hm2 u0
    let u2 : Fin m := cycNext hm2 u1
    let u3 : Fin m := cycNext hm2 u2
    have hadj01 : bipAdj hk (f u0) (f u1) := (hc.iff_adj u0 u1).mpr (cycNext_adj hm u0)
    have hadj12 : bipAdj hk (f u1) (f u2) := (hc.iff_adj u1 u2).mpr (cycNext_adj hm u1)
    have hadj23 : bipAdj hk (f u2) (f u3) := (hc.iff_adj u2 u3).mpr (cycNext_adj hm u2)
    have hu1_col : ∃ c, f u1 = .inr c := by
      rw [hy0] at hadj01
      cases h : f u1 with
      | inl _ => rw [h] at hadj01; simp [bipAdj] at hadj01
      | inr c => exact ⟨c, rfl⟩
    rcases hu1_col with ⟨c1, hc1⟩
    have hu2_row : ∃ r, f u2 = .inl r := by
      rw [hc1] at hadj12
      cases h : f u2 with
      | inl r => exact ⟨r, rfl⟩
      | inr _ => rw [h] at hadj12; simp [bipAdj] at hadj12
    rcases hu2_row with ⟨r2, hr2⟩
    have hu3_col : ∃ c, f u3 = .inr c := by
      rw [hr2] at hadj23
      cases h : f u3 with
      | inl _ => rw [h] at hadj23; simp [bipAdj] at hadj23
      | inr c => exact ⟨c, rfl⟩
    rcases hu3_col with ⟨c3, hc3⟩
    rcases hcol_base u3 c3 hc3 with ⟨x3, rfl⟩
    have hadj03 : cycAdj m u0 u3 :=
      (hc.iff_adj u0 u3).mp (by rw [hy0, hc3]; rfl)
    have hbad := not_cycAdj_prev2_next1 hm u2
    have hprev2 : cycPrev hm2 (cycPrev hm2 u2) = u0 := by
      simp [u2, u1, cycPrev_cycNext hm2]
    rw [hprev2] at hbad
    exact hbad hadj03
  · have hrow_side : ∀ u : Fin m, ∀ r : Row k lenX lenY,
        f u = .inl r → ∃ a : XEdge k lenX, r = .side a := by
      intro u r hfu
      cases r with
      | high y => exact absurd ⟨u, y, hfu⟩ hhas_high
      | side a => exact ⟨a, rfl⟩
      | priv e => exact absurd hfu (no_priv_in_long_cycle hm hc u e)
    have hex_base : ∃ u : Fin m, ∃ x : XPort k lenX, f u = .inr (.base x) := by
      let z0 : Fin m := ⟨0, by omega⟩
      let z1 : Fin m := cycNext hm2 z0
      cases h0 : f z0 with
      | inr c =>
        rcases hcol_base z0 c h0 with ⟨x, rfl⟩
        exact ⟨z0, x, h0⟩
      | inl _ =>
        have hadj : bipAdj hk (f z0) (f z1) := (hc.iff_adj z0 z1).mpr (cycNext_adj hm z0)
        rw [h0] at hadj
        cases h1 : f z1 with
        | inl _ => rw [h1] at hadj; simp [bipAdj] at hadj
        | inr c =>
          rcases hcol_base z1 c h1 with ⟨x, rfl⟩
          exact ⟨z1, x, h1⟩
    let baseScore (u : Fin m) : Nat :=
      match f u with
      | .inr (.base x) => x.idx.1 + 1
      | _ => 0
    have hmax : ∀ l : List (Fin m), l ≠ [] →
        ∃ u ∈ l, ∀ v ∈ l, baseScore v ≤ baseScore u := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons hd tl ih =>
        intro _
        cases tl with
        | nil =>
          refine ⟨hd, List.Mem.head _, ?_⟩
          intro v hv
          rcases List.mem_singleton.mp hv with rfl
          exact Nat.le_refl _
        | cons hd2 tl2 =>
          rcases ih (List.cons_ne_nil _ _) with ⟨um, hum, hle⟩
          by_cases hcmp : baseScore um ≤ baseScore hd
          · refine ⟨hd, List.Mem.head _, ?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hle v hv') hcmp
          · refine ⟨um, List.Mem.tail _ hum, ?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · exact hle v hv'
    have hne : finList m ≠ [] := by
      intro h; have hl := length_finList m; rw [h] at hl; simp at hl; omega
    rcases hmax (finList m) hne with ⟨u, _, htop⟩
    rcases hex_base with ⟨ub, xb, hxb⟩
    have hpos : 0 < baseScore u := by
      have h1 := htop ub (mem_finList ub)
      dsimp only [baseScore] at h1 ⊢
      rw [hxb] at h1
      dsimp only at h1
      omega
    have hu_base : ∃ x : XPort k lenX, f u = .inr (.base x) := by
      cases hfu : f u with
      | inl _ => simp [baseScore, hfu] at hpos
      | inr c =>
        rcases hcol_base u c hfu with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
    rcases hu_base with ⟨x, hx⟩
    let um1 : Fin m := cycPrev hm2 u
    let up1 : Fin m := cycNext hm2 u
    have hadj_m1 : bipAdj hk (f um1) (f u) := (hc.iff_adj um1 u).mpr (cycAdj_symm (cycPrev_adj hm u))
    have hadj_p1 : bipAdj hk (f up1) (f u) := (hc.iff_adj up1 u).mpr (cycAdj_symm (cycNext_adj hm u))
    have hside_of : ∀ v : Fin m, bipAdj hk (f v) (f u) → ∃ a : XEdge k lenX, f v = .inl (.side a) := by
      intro v hv
      cases hfv : f v with
      | inl r =>
        rcases hrow_side v r hfv with ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      | inr _ => rw [hfv, hx] at hv; simp [bipAdj] at hv
    rcases hside_of um1 hadj_m1 with ⟨a1, ha1⟩
    rcases hside_of up1 hadj_p1 with ⟨a2, ha2⟩
    have ha12 : a1 ≠ a2 := by
      intro h; subst h
      exact cycPrev_ne_cycNext hm u (hc.inj (ha1.trans ha2.symm))
    rw [ha1, hx] at hadj_m1
    rw [ha2, hx] at hadj_p1
    simp only [bipAdj, inc, decide_eq_true_eq] at hadj_m1 hadj_p1
    have hex_fwd : ∃ (v : Fin m) (a : XEdge k lenX),
        cycAdj m u v ∧ f v = .inl (.side a) ∧ a.run = x.run ∧ a.idx.1 = x.idx.1 := by
      rcases hadj_m1 with ⟨hr1, hi1 | hi1⟩
      · exact ⟨um1, a1, cycPrev_adj hm u, ha1, hr1, hi1.symm⟩
      · rcases hadj_p1 with ⟨hr2, hi2 | hi2⟩
        · exact ⟨up1, a2, cycNext_adj hm u, ha2, hr2, hi2.symm⟩
        · exfalso; apply ha12
          cases a1; cases a2; simp only at hr1 hr2 hi1 hi2
          have hrun : _ = _ := hr1.trans hr2.symm
          subst hrun
          congr
          exact Fin.ext (by omega)
    rcases hex_fwd with ⟨v, a, _huv, hfv, harun, haidx⟩
    let vm1 : Fin m := cycPrev hm2 v
    let vp1 : Fin m := cycNext hm2 v
    have hw_ex : ∃ w : Fin m, cycAdj m v w ∧ w ≠ u := by
      by_cases h1 : vm1 = u
      · exact ⟨vp1, cycNext_adj hm v, fun h2 => cycPrev_ne_cycNext hm v (h1.trans h2.symm)⟩
      · exact ⟨vm1, cycPrev_adj hm v, h1⟩
    rcases hw_ex with ⟨w, hvw, hwu⟩
    have hadj_vw : bipAdj hk (f v) (f w) := (hc.iff_adj v w).mpr hvw
    have hw_base : ∃ x' : XPort k lenX, f w = .inr (.base x') := by
      rw [hfv] at hadj_vw
      cases hfw : f w with
      | inl _ => rw [hfw] at hadj_vw; simp [bipAdj] at hadj_vw
      | inr c =>
        rcases hcol_base w c hfw with ⟨x', rfl⟩
        exact ⟨x', rfl⟩
    rcases hw_base with ⟨x', hfw⟩
    have hxx' : x' ≠ x := fun h => hwu (hc.inj (by rw [hfw, hx, h]))
    rw [hfv, hfw] at hadj_vw
    simp only [bipAdj, inc, decide_eq_true_eq] at hadj_vw
    rcases hadj_vw with ⟨hrw, hiw | hiw⟩
    · apply hxx'
      cases x; cases x'; simp only at harun haidx hrw hiw
      have hrun : _ = _ := hrw.symm.trans harun
      subst hrun
      congr
      exact Fin.ext (hiw.trans haidx)
    · have hle := htop w (mem_finList w)
      simp only [baseScore, hfw, hx] at hle
      omega

/-- Every complete-core path cycle `(k ≥ 2, lenX, lenY)` is chordal bipartite:
its bipartite incidence graph contains no induced cycle of length `m ≥ 6`. -/
theorem chordalBipartite {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (m : Nat) (hm : 6 ≤ m) (f : Fin m → BipVertex k lenX lenY) :
    ¬InducedCycle hk m f := by
  intro hc
  by_cases htwoH : ∃ u1 u2 : Fin m, ∃ y1 y2 : YPort k lenY,
      u1 ≠ u2 ∧ f u1 = .inl (.high y1) ∧ f u2 = .inl (.high y2)
  · by_cases htwoB : ∃ v1 v2 : Fin m, ∃ x1 x2 : XPort k lenX,
        v1 ≠ v2 ∧ f v1 = .inr (.base x1) ∧ f v2 = .inr (.base x2)
    · rcases htwoH with ⟨u1, u2, y1, y2, hu, hy1, hy2⟩
      rcases htwoB with ⟨v1, v2, x1, x2, hv, hx1, hx2⟩
      exact not_two_high_two_base hm hc u1 u2 v1 v2 hu hv y1 y2 x1 x2 hy1 hy2 hx1 hx2
    · let dualV : BipVertex k lenX lenY → BipVertex k lenY (dualLenY hk lenX)
        | .inl r => .inr (dualRowToCol hk r)
        | .inr c => .inl (dualColToRow hk c)
      have hdual_inj : Injective dualV := by
        intro a b h
        cases a <;> cases b <;> simp [dualV] at h
        · exact congrArg Sum.inl (dualRowToCol_inj hk h)
        · exact congrArg Sum.inr (dualColToRow_inj hk h)
      have hdual_adj : ∀ a b, bipAdj hk (dualV a) (dualV b) ↔ bipAdj hk a b := by
        intro a b
        cases a <;> cases b <;> simp [dualV, bipAdj, inc_dual hk]
      have hc' : InducedCycle hk m (fun u => dualV (f u)) :=
        ⟨fun _ _ h => hc.inj (hdual_inj h),
         fun u v => (hdual_adj (f u) (f v)).trans (hc.iff_adj u v)⟩
      apply no_long_cycle_le_one_high hm hc'
      intro v1 v2 y1 y2 hv1 hv2
      have h1 : ∃ x1, f v1 = .inr (.base x1) := by
        cases hfv1 : f v1 with
        | inl r => rw [hfv1] at hv1; simp [dualV] at hv1
        | inr c =>
          rw [hfv1] at hv1; simp only [dualV, Sum.inl.injEq] at hv1
          cases c with
          | base x1 => exact ⟨x1, rfl⟩
          | bridge _ => simp [dualColToRow] at hv1
          | tag _ => simp [dualColToRow] at hv1
      have h2 : ∃ x2, f v2 = .inr (.base x2) := by
        cases hfv2 : f v2 with
        | inl r => rw [hfv2] at hv2; simp [dualV] at hv2
        | inr c =>
          rw [hfv2] at hv2; simp only [dualV, Sum.inl.injEq] at hv2
          cases c with
          | base x2 => exact ⟨x2, rfl⟩
          | bridge _ => simp [dualColToRow] at hv2
          | tag _ => simp [dualColToRow] at hv2
      rcases h1 with ⟨x1, hx1⟩
      rcases h2 with ⟨x2, hx2⟩
      exact Classical.byContradiction (fun hne => htwoB ⟨v1, v2, x1, x2, hne, hx1, hx2⟩)
  · apply no_long_cycle_le_one_high hm hc
    intro u1 u2 y1 y2 hy1 hy2
    exact Classical.byContradiction (fun hne => htwoH ⟨u1, u2, y1, y2, hne, hy1, hy2⟩)

/-! ## Abstract Cover Cuts, Chain Separators, and Rooted Chain-Bag Obstruction -/

section Abstract

structure Cut {V : Type} (edge comp : V → V → Prop) (s t : V) where
  left : V → Prop
  right : V → Prop
  start : left s ∧ ¬right s
  finish : right t ∧ ¬left t
  cover : ∀ a b, edge a b → (left a ∧ left b) ∨ (right a ∧ right b)
  chain : ∀ a b, left a → right a → left b → right b → comp a b

def Cut.symm {V : Type} {edge comp : V → V → Prop} {s t : V}
    (esym : ∀ {a b}, edge a b → edge b a)
    (c : Cut edge comp s t) : Cut edge comp t s where
  left := c.right
  right := c.left
  start := c.finish
  finish := c.start
  cover a b h := (c.cover b a (esym h)).elim
    (fun ⟨lb, la⟩ => .inr ⟨la, lb⟩) (fun ⟨rb, ra⟩ => .inl ⟨ra, rb⟩)
  chain a b ar al br bl := c.chain a b al ar bl br

def Path {V : Type} (edge : V → V → Prop) (t : V) : V → List V → Prop
  | s, [] => edge s t
  | s, v :: vs => edge s v ∧ Path edge t v vs

theorem crosses {V : Type} {edge comp : V → V → Prop} {s t : V} (c : Cut edge comp s t)
    {vs : List V} (path : Path edge t s vs) : ∃ v ∈ vs, c.left v ∧ c.right v := by
  have step (us : List V) (x : V) (hx : c.left x ∧ ¬c.right x)
      (p : Path edge t x us) : ∃ v ∈ us, c.left v ∧ c.right v := by
    induction us generalizing x with
    | nil =>
      rcases c.cover x t p with h | h
      · exact (c.finish.2 h.2).elim
      · exact (hx.2 h.1).elim
    | cons u us ih =>
      obtain ⟨xu, tail⟩ := p
      have lu := ((c.cover x u xu).resolve_right fun h => hx.2 h.1).2
      by_cases ru : c.right u
      · exact ⟨u, .head _, lu, ru⟩
      · obtain ⟨v, hv, h⟩ := ih u ⟨lu, ru⟩ tail
        exact ⟨v, .tail _ hv, h⟩
  exact step vs s c.start path

def ChainSeparates {V : Type} (edge comp : V → V → Prop) (C : V → Prop) (s t : V) : Prop :=
  s ≠ t ∧ ¬C s ∧ ¬C t ∧ (∀ a b, C a → C b → comp a b) ∧
    ∀ vs, Path edge t s vs → ∃ v ∈ vs, C v

private theorem pathSnoc {V : Type} {edge : V → V → Prop} {a b c : V} {vs : List V} :
    Path edge b a vs → edge b c → Path edge c a (vs ++ [b]) := by
  induction vs generalizing a with
  | nil => intro p e; exact ⟨p, e⟩
  | cons u us ih => intro ⟨au, tail⟩ e; exact ⟨au, ih tail e⟩

theorem cut_iff_chainSeparates {V : Type} {edge comp : V → V → Prop}
    (esym : ∀ {a b}, edge a b → edge b a) {s t : V} :
    Nonempty (Cut edge comp s t) ↔ ∃ C, ChainSeparates edge comp C s t := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => c.left v ∧ c.right v, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact c.finish.2 c.start.1
    · exact fun ⟨_, rs⟩ => c.start.2 rs
    · exact fun ⟨lt, _⟩ => c.finish.2 lt
    · exact fun a b ⟨la, ra⟩ ⟨lb, rb⟩ => c.chain a b la ra lb rb
    · exact fun vs p => crosses c p
  · rintro ⟨C, hne, hns, hnt, hch, hsep⟩
    let reach (v : V) : Prop := ¬C v ∧ (v = s ∨ ∃ vs, Path edge v s vs ∧ ∀ u ∈ vs, ¬C u)
    have step {a b : V} (ha : reach a) (hnb : ¬C b) (hab : edge a b) : reach b := by
      rcases ha with ⟨hna, rfl | ⟨vs, p, hav⟩⟩
      · exact ⟨hnb, .inr ⟨[], hab, by simp⟩⟩
      · refine ⟨hnb, .inr ⟨vs ++ [a], pathSnoc p hab, ?_⟩⟩
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · exact hav u h
        · have : u = a := by simpa using h
          exact this ▸ hna
    have rs : reach s := ⟨hns, .inl rfl⟩
    have nrt : ¬reach t := by
      rintro ⟨_, h | ⟨vs, p, hav⟩⟩
      · exact hne h.symm
      · obtain ⟨v, hv, cv⟩ := hsep vs p
        exact hav v hv cv
    refine ⟨{
      left := fun v => C v ∨ reach v
      right := fun v => ¬reach v
      start := ⟨.inr rs, fun h => h rs⟩
      finish := ⟨nrt, fun h => h.elim hnt nrt⟩
      cover := fun a b hab => by
        by_cases ca : C a
        · by_cases rb : reach b
          · exact .inl ⟨.inl ca, .inr rb⟩
          · exact .inr ⟨fun ⟨hna, _⟩ => hna ca, rb⟩
        · by_cases cb : C b
          · by_cases ra : reach a
            · exact .inl ⟨.inr ra, .inl cb⟩
            · exact .inr ⟨ra, fun ⟨hnb, _⟩ => hnb cb⟩
          · by_cases ra : reach a
            · exact .inl ⟨.inr ra, .inr (step ra cb hab)⟩
            · refine .inr ⟨ra, fun rb => ra (step rb ca (esym hab))⟩
      chain := fun a b la ra lb rb =>
        hch a b (la.resolve_right ra) (lb.resolve_right rb)
    }⟩

/-- Rooted occurrence model of a chain-bag tree decomposition (matching `SplitSeparator.Model`). -/
structure Model (V T : Type) (valid : V → Prop) (edge comp : V → V → Prop) where
  depth : T → Nat
  anc : T → T → Prop
  trans : ∀ {x y z}, anc x y → anc y z → anc x z
  along : ∀ {x y z}, anc x z → anc y z → depth x ≤ depth y → anc x y
  root : V → T
  occ : V → T → Prop
  mem : ∀ v, valid v → occ v (root v)
  above : ∀ {v z}, occ v z → anc (root v) z
  path : ∀ {v y z}, occ v z → anc (root v) y → anc y z → occ v y
  covers : ∀ a b, edge a b → ∃ z, occ a z ∧ occ b z
  chains : ∀ a b z, occ a z → occ b z → comp a b

structure RootSubtree {T : Type} (depth : T → Nat) (anc : T → T → Prop)
    (P : T → Prop) (a : T) : Prop where
  mem : P a
  above : ∀ {x}, P x → anc a x
  path : ∀ {x y}, P x → anc a y → anc y x → P y

theorem Model.subtree {V T : Type} {valid : V → Prop} {edge comp : V → V → Prop}
    (M : Model V T valid edge comp) {v : V} (hv : valid v) :
    ∃ a, RootSubtree M.depth M.anc (M.occ v) a :=
  ⟨M.root v, ⟨M.mem v hv, fun h => M.above h, fun h ay yx => M.path h ay yx⟩⟩

private theorem enterSubtree {T : Type} {d : T → Nat} {anc : T → T → Prop}
    (along : ∀ {x y z}, anc x z → anc y z → d x ≤ d y → anc x y)
    {P Q : T → Prop} {a b : T}
    (p : RootSubtree d anc P a) (q : RootSubtree d anc Q b)
    (h : ∃ x, P x ∧ Q x) (hle : d a ≤ d b) : anc a b ∧ P b := by
  obtain ⟨x, px, qx⟩ := h
  have ab := along (p.above px) (q.above qx) hle
  exact ⟨ab, p.path px ab (q.above qx)⟩

theorem unionSubtree {T : Type} {d : T → Nat} {anc : T → T → Prop}
    (trans : ∀ {x y z}, anc x y → anc y z → anc x z)
    (along : ∀ {x y z}, anc x z → anc y z → d x ≤ d y → anc x y)
    {P Q : T → Prop}
    (p : ∃ a, RootSubtree d anc P a) (q : ∃ b, RootSubtree d anc Q b)
    (h : ∃ x, P x ∧ Q x) : ∃ c, RootSubtree d anc (fun x => P x ∨ Q x) c := by
  have half {P Q : T → Prop} {a b : T}
      (pa : RootSubtree d anc P a) (qb : RootSubtree d anc Q b)
      (m : ∃ x, P x ∧ Q x) (hle : d a ≤ d b) :
      RootSubtree d anc (fun x => P x ∨ Q x) a := by
    obtain ⟨ab, pb⟩ := enterSubtree @along pa qb m hle
    refine ⟨.inl pa.mem, ?_, ?_⟩
    · rintro x (px | qx)
      · exact pa.above px
      · exact trans ab (qb.above qx)
    · rintro x y (px | qx) ay yx
      · exact .inl (pa.path px ay yx)
      · rcases Nat.le_total (d y) (d b) with yb | by'
        · exact .inl (pa.path pb ay (along yx (qb.above qx) yb))
        · exact .inr (qb.path qx (along (qb.above qx) yx by') yx)
  obtain ⟨a, pa⟩ := p
  obtain ⟨b, qb⟩ := q
  rcases Nat.le_total (d a) (d b) with ab | ba
  · exact ⟨a, half pa qb h ab⟩
  · obtain ⟨x, px, qx⟩ := h
    exact ⟨b, by simpa only [or_comm] using half qb pa ⟨x, qx, px⟩ ba⟩

private theorem deepestFin : ∀ {m : Nat}, 0 < m → ∀ f : Fin m → Nat,
    ∃ i : Fin m, ∀ j : Fin m, f j ≤ f i
  | 0, hm, _ => by omega
  | n + 1, _, f => by
    by_cases hn : n = 0
    · subst hn
      exact ⟨⟨0, by omega⟩, fun j => by
        have : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst this; exact Nat.le_refl _⟩
    · obtain ⟨i, hi⟩ := deepestFin (by omega) (fun j : Fin n => f ⟨j.val, by omega⟩)
      let i' : Fin (n + 1) := ⟨i.val, by omega⟩
      let last : Fin (n + 1) := ⟨n, by omega⟩
      rcases Nat.le_total (f i') (f last) with h | h
      · refine ⟨last, fun j => ?_⟩
        by_cases hj : j.val = n
        · have : j = last := Fin.ext hj; subst this; exact Nat.le_refl _
        · exact Nat.le_trans (hi ⟨j.val, by omega⟩) h
      · refine ⟨i', fun j => ?_⟩
        by_cases hj : j.val = n
        · have : j = last := Fin.ext hj; subst this; exact h
        · exact hi ⟨j.val, by omega⟩

theorem blockObstruction {T : Type} {d : T → Nat} {anc : T → T → Prop}
    (along : ∀ {x y z}, anc x z → anc y z → d x ≤ d y → anc x y)
    {m : Nat} (hm : 0 < m) (S : Fin m → T → Prop)
    (roots : ∀ i, ∃ a, RootSubtree d anc (S i) a)
    (forks : ∀ i, ∃ j₁ j₂, (∃ x, S j₁ x ∧ S i x) ∧ (∃ x, S j₂ x ∧ S i x) ∧
      ¬∃ x, S j₁ x ∧ S j₂ x) : False := by
  classical
  let r (i : Fin m) := Classical.choose (roots i)
  obtain ⟨i, hi⟩ := deepestFin hm (fun j => d (r j))
  obtain ⟨j₁, j₂, m₁, m₂, hdisj⟩ := forks i
  have h₁ := (enterSubtree @along (Classical.choose_spec (roots j₁))
    (Classical.choose_spec (roots i)) m₁ (hi j₁)).2
  have h₂ := (enterSubtree @along (Classical.choose_spec (roots j₂))
    (Classical.choose_spec (roots i)) m₂ (hi j₂)).2
  exact hdisj ⟨r i, h₁, h₂⟩

end Abstract

/-! ## Concept Lattice Characterization, Cover Graph, and Lattice Duality -/

section Lattice

theorem le_sumFin : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ sumFin f
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => Nat.le_add_right _ _
  | n + 1, f, ⟨j + 1, hj⟩ => by
      have ih := le_sumFin (fun t : Fin n => f t.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hsucc : (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin n).succ = ⟨j + 1, hj⟩ := rfl
      rw [hsucc] at ih
      exact Nat.le_trans ih (Nat.le_add_left _ _)

private theorem xedge_eq_iff {k : Nat} {lenX : Fin k → Nat} (a b : XEdge k lenX) :
    a = b ↔ a.run = b.run ∧ a.idx.1 = b.idx.1 := by
  rcases a with ⟨ar, ⟨ai, _⟩⟩
  rcases b with ⟨br, ⟨bi, _⟩⟩
  constructor
  · intro h; exact ⟨congrArg XEdge.run h, congrArg (fun s => s.idx.1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem yedge_eq_iff {k : Nat} {lenY : Fin k → Nat} (a b : YEdge k lenY) :
    a = b ↔ a.run = b.run ∧ a.idx.1 = b.idx.1 := by
  rcases a with ⟨ar, ⟨ai, _⟩⟩
  rcases b with ⟨br, ⟨bi, _⟩⟩
  constructor
  · intro h; exact ⟨congrArg YEdge.run h, congrArg (fun s => s.idx.1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem set_ext {α : Type} {A B : α → Prop} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

def rowSet {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (r : Row k lenX lenY) (c : Col k lenX lenY) : Prop :=
  inc hk r c = true

def SubsetCol {k : Nat} {lenX lenY : Fin k → Nat}
    (A B : Col k lenX lenY → Prop) : Prop :=
  ∀ c, A c → B c

def StrictSubsetCol {k : Nat} {lenX lenY : Fin k → Nat}
    (A B : Col k lenX lenY → Prop) : Prop :=
  SubsetCol A B ∧ ¬SubsetCol B A

def interRows {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (R : Row k lenX lenY → Prop) : Col k lenX lenY → Prop :=
  fun c => ∀ r, R r → rowSet hk r c

def IsIntent {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (A : Col k lenX lenY → Prop) : Prop :=
  ∃ R, A = interRows hk R

def IntentCover {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (A B : Col k lenX lenY → Prop) : Prop :=
  IsIntent hk A ∧ IsIntent hk B ∧ StrictSubsetCol A B ∧
    ¬∃ C, IsIntent hk C ∧ StrictSubsetCol A C ∧ StrictSubsetCol C B

/-- Symbolic representation of every row-intersection intent in `PathCycle(k, lenX, lenY)`. -/
inductive Code (k : Nat) (lenX lenY : Fin k → Nat) where
  | bot
  | xPort (x : XPort k lenX)
  | xEdge (a : XEdge k lenX)
  | base
  | yEdge (b : YEdge k lenY)
  | yPort (y : YPort k lenY)
  | link (e : Link k)
  | top
  deriving DecidableEq

def eval {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Code k lenX lenY → Col k lenX lenY → Prop
  | .bot, _ => False
  | .xPort x, c => c = .base x
  | .xEdge a, c => rowSet hk (.side a) c
  | .base, .base _ => True
  | .base, _ => False
  | .yEdge _, .base _ => True
  | .yEdge b, .bridge b' => b' = b
  | .yEdge _, .tag _ => False
  | .yPort y, c => rowSet hk (.high y) c
  | .link e, c => rowSet hk (.priv e) c
  | .top, _ => True

private theorem rowSet_side_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (a : XEdge k lenX) (c : Col k lenX lenY) :
    rowSet hk (.side a) c ↔
      c = .base ⟨a.run, ⟨a.idx.1, by have := a.idx.isLt; omega⟩⟩ ∨
      c = .base ⟨a.run, ⟨a.idx.1 + 1, by have := a.idx.isLt; omega⟩⟩ := by
  cases c with
  | bridge _ => simp [rowSet, inc]
  | tag _ => simp [rowSet, inc]
  | base x =>
    simp only [rowSet, inc, decide_eq_true_eq, Col.base.injEq, xport_eq_iff]
    constructor
    · rintro ⟨hr, h0 | h1⟩
      · exact .inl ⟨hr.symm, h0⟩
      · exact .inr ⟨hr.symm, h1⟩
    · rintro (⟨hr, h0⟩ | ⟨hr, h1⟩)
      · exact ⟨hr.symm, .inl h0⟩
      · exact ⟨hr.symm, .inr h1⟩

theorem isIntent_eval {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u : Code k lenX lenY) : IsIntent hk (eval hk u) := by
  let z0 : Fin k := ⟨0, by omega⟩
  let z1 : Fin k := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
  cases u with
  | top =>
    exact ⟨fun _ => False, set_ext fun _ => ⟨fun _ _ hr => False.elim hr, fun _ => trivial⟩⟩
  | yPort y =>
    exact ⟨fun r => r = .high y, set_ext fun _ =>
      ⟨fun hc _ hr => hr ▸ hc, fun h => h _ rfl⟩⟩
  | xEdge a =>
    exact ⟨fun r => r = .side a, set_ext fun _ =>
      ⟨fun hc _ hr => hr ▸ hc, fun h => h _ rfl⟩⟩
  | link e =>
    exact ⟨fun r => r = .priv e, set_ext fun _ =>
      ⟨fun hc _ hr => hr ▸ hc, fun h => h _ rfl⟩⟩
  | bot =>
    let e0 : Link k := ⟨z0, false⟩
    let e1 : Link k := ⟨z1, false⟩
    refine ⟨fun r => r = .priv e0 ∨ r = .priv e1, set_ext fun c => ⟨fun h => False.elim h, fun h => ?_⟩⟩
    have h0 := h _ (.inl rfl)
    have h1 := h _ (.inr rfl)
    cases c with
    | base x =>
      simp only [rowSet, inc, decide_eq_true_eq, linkX, xport_eq_iff, e0, e1] at h0 h1
      exact hz01 (h0.1.trans h1.1.symm)
    | bridge _ => simp [rowSet, inc] at h0
    | tag e =>
      simp only [rowSet, inc, decide_eq_true_eq] at h0 h1
      have he01 : e0 = e1 := h0.trans h1.symm
      exact hz01 (congrArg Link.run he01)
  | base =>
    let y0 : YPort k lenY := ⟨z0, ⟨0, Nat.zero_lt_succ _⟩⟩
    let y1 : YPort k lenY := ⟨z1, ⟨0, Nat.zero_lt_succ _⟩⟩
    refine ⟨fun r => r = .high y0 ∨ r = .high y1, set_ext fun c => ?_⟩
    constructor
    · intro hc r hr
      cases c with
      | base _ => rcases hr with rfl | rfl <;> rfl
      | bridge _ => exact False.elim hc
      | tag _ => exact False.elim hc
    · intro h
      have h0 := h _ (.inl rfl)
      have h1 := h _ (.inr rfl)
      cases c with
      | base _ => trivial
      | bridge b =>
        simp only [rowSet, inc, decide_eq_true_eq, y0, y1] at h0 h1
        exact hz01 (h0.1.symm.trans h1.1)
      | tag e =>
        simp only [rowSet, inc, decide_eq_true_eq, yport_eq_iff, y0, y1] at h0 h1
        exact hz01 (h0.1.symm.trans h1.1)
  | yEdge b =>
    let y0 : YPort k lenY := ⟨b.run, ⟨b.idx.1, by have := b.idx.isLt; omega⟩⟩
    let y1 : YPort k lenY := ⟨b.run, ⟨b.idx.1 + 1, by have := b.idx.isLt; omega⟩⟩
    refine ⟨fun r => r = .high y0 ∨ r = .high y1, set_ext fun c => ?_⟩
    constructor
    · intro hc r hr
      cases c with
      | base _ => rcases hr with rfl | rfl <;> rfl
      | tag _ => exact False.elim hc
      | bridge b' =>
        dsimp [eval] at hc; subst hc
        rcases hr with rfl | rfl <;> simp [rowSet, inc, y0, y1]
    · intro h
      have h0 := h _ (.inl rfl)
      have h1 := h _ (.inr rfl)
      cases c with
      | base _ => trivial
      | tag e =>
        simp only [rowSet, inc, decide_eq_true_eq, yport_eq_iff, y0, y1] at h0 h1
        omega
      | bridge b' =>
        simp only [rowSet, inc, decide_eq_true_eq, y0, y1] at h0 h1
        exact (yedge_eq_iff b' b).mpr ⟨h0.1, by omega⟩
  | xPort x =>
    by_cases hx0 : x.idx.1 = 0
    · let e : Link k := ⟨prevRun hk x.run, true⟩
      let y : YPort k lenY := ⟨x.run, ⟨0, Nat.zero_lt_succ _⟩⟩
      have hlinkX : linkX hk lenX e = x :=
        (xport_eq_iff _ _).mpr ⟨nextRun_prevRun hk x.run, hx0.symm⟩
      refine ⟨fun r => r = .priv e ∨ r = .high y, set_ext fun c => ?_⟩
      constructor
      · intro hc; subst hc
        rintro r (rfl | rfl)
        · simp [rowSet, inc, hlinkX]
        · rfl
      · intro h
        have h1 := h _ (.inl rfl)
        have h2 := h _ (.inr rfl)
        cases c with
        | base x' =>
          simp only [rowSet, inc, decide_eq_true_eq] at h1
          exact congrArg Col.base (h1.symm.trans hlinkX)
        | bridge _ => simp [rowSet, inc] at h1
        | tag e' =>
          simp only [rowSet, inc, decide_eq_true_eq] at h1 h2
          subst h1
          have hyrun : (linkY lenY e).run = y.run := congrArg YPort.run h2
          dsimp [e, y, linkY] at hyrun
          exact False.elim (cycPrev_ne_self hk x.run hyrun)
    · by_cases hxtop : x.idx.1 = lenX x.run
      · let e : Link k := ⟨x.run, false⟩
        let y : YPort k lenY := ⟨nextRun hk x.run, ⟨0, Nat.zero_lt_succ _⟩⟩
        have hlinkX : linkX hk lenX e = x :=
          (xport_eq_iff _ _).mpr ⟨rfl, hxtop.symm⟩
        refine ⟨fun r => r = .priv e ∨ r = .high y, set_ext fun c => ?_⟩
        constructor
        · intro hc; subst hc
          rintro r (rfl | rfl)
          · simp [rowSet, inc, hlinkX]
          · rfl
        · intro h
          have h1 := h _ (.inl rfl)
          have h2 := h _ (.inr rfl)
          cases c with
          | base x' =>
            simp only [rowSet, inc, decide_eq_true_eq] at h1
            exact congrArg Col.base (h1.symm.trans hlinkX)
          | bridge _ => simp [rowSet, inc] at h1
          | tag e' =>
            simp only [rowSet, inc, decide_eq_true_eq] at h1 h2
            subst h1
            have hyrun : (linkY lenY e).run = y.run := congrArg YPort.run h2
            dsimp [e, y, linkY] at hyrun
            exact False.elim (nextRun_ne_self hk x.run hyrun.symm)
      · have hxlt : x.idx.1 < lenX x.run := by have := x.idx.isLt; omega
        let a0 : XEdge k lenX := ⟨x.run, ⟨x.idx.1 - 1, by omega⟩⟩
        let a1 : XEdge k lenX := ⟨x.run, ⟨x.idx.1, hxlt⟩⟩
        refine ⟨fun r => r = .side a0 ∨ r = .side a1, set_ext fun c => ?_⟩
        constructor
        · intro hc; subst hc
          rintro r (rfl | rfl)
          · simp [rowSet, inc, a0]; omega
          · simp [rowSet, inc, a1]
        · intro h
          have h0 := h _ (.inl rfl)
          have h1 := h _ (.inr rfl)
          cases c with
          | bridge _ => simp [rowSet, inc] at h0
          | tag _ => simp [rowSet, inc] at h0
          | base x' =>
            simp only [rowSet, inc, decide_eq_true_eq, a0, a1] at h0 h1
            exact congrArg Col.base ((xport_eq_iff x' x).mpr ⟨h0.1.symm, by omega⟩)

theorem exists_code_of_interRows {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (R : Row k lenX lenY → Prop) :
    ∃ u : Code k lenX lenY, interRows hk R = eval hk u := by
  classical
  let A := interRows hk R
  by_cases hpriv : ∃ e, R (.priv e)
  · obtain ⟨e, he⟩ := hpriv
    by_cases htag : A (.tag e)
    · refine ⟨.link e, set_ext fun c => ⟨fun hc => hc _ he, fun hc r hr => ?_⟩⟩
      cases c with
      | bridge _ => simp [eval, rowSet, inc] at hc
      | tag e' =>
        simp only [eval, rowSet, inc, decide_eq_true_eq] at hc
        subst hc
        exact htag r hr
      | base x =>
        simp only [eval, rowSet, inc, decide_eq_true_eq] at hc
        subst hc
        have rte : rowSet hk r (.tag e) := htag r hr
        cases r with
        | high _ => rfl
        | side _ => simp [rowSet, inc] at rte
        | priv e' =>
          simp only [rowSet, inc, decide_eq_true_eq] at rte
          subst rte
          simp [rowSet, inc]
    · by_cases hbase : A (.base (linkX hk lenX e))
      · refine ⟨.xPort (linkX hk lenX e), set_ext fun c => ⟨fun hc => ?_, fun hc => hc ▸ hbase⟩⟩
        have hpe := hc _ he
        cases c with
        | base x =>
          simp only [rowSet, inc, decide_eq_true_eq] at hpe
          exact congrArg Col.base hpe.symm
        | bridge _ => simp [rowSet, inc] at hpe
        | tag e' =>
          simp only [rowSet, inc, decide_eq_true_eq] at hpe
          subst hpe
          exact False.elim (htag hc)
      · refine ⟨.bot, set_ext fun c => ⟨fun hc => ?_, fun h => False.elim h⟩⟩
        have hpe := hc _ he
        cases c with
        | base x =>
          simp only [rowSet, inc, decide_eq_true_eq] at hpe
          subst hpe
          exact hbase hc
        | bridge _ => simp [rowSet, inc] at hpe
        | tag e' =>
          simp only [rowSet, inc, decide_eq_true_eq] at hpe
          subst hpe
          exact htag hc
  · by_cases hside : ∃ a, R (.side a)
    · obtain ⟨a, ha⟩ := hside
      let x0 : XPort k lenX := ⟨a.run, ⟨a.idx.1, by have := a.idx.isLt; omega⟩⟩
      let x1 : XPort k lenX := ⟨a.run, ⟨a.idx.1 + 1, by have := a.idx.isLt; omega⟩⟩
      by_cases hx0 : A (.base x0)
      · by_cases hx1 : A (.base x1)
        · refine ⟨.xEdge a, set_ext fun c => ⟨fun hc => hc _ ha, fun hc => ?_⟩⟩
          rcases (rowSet_side_iff hk a c).mp hc with rfl | rfl
          · exact hx0
          · exact hx1
        · refine ⟨.xPort x0, set_ext fun c => ⟨fun hc => ?_, fun hc => hc ▸ hx0⟩⟩
          rcases (rowSet_side_iff hk a c).mp (hc _ ha) with h0 | h1
          · exact h0
          · exact False.elim (hx1 (h1 ▸ hc))
      · by_cases hx1 : A (.base x1)
        · refine ⟨.xPort x1, set_ext fun c => ⟨fun hc => ?_, fun hc => hc ▸ hx1⟩⟩
          rcases (rowSet_side_iff hk a c).mp (hc _ ha) with h0 | h1
          · exact False.elim (hx0 (h0 ▸ hc))
          · exact h1
        · refine ⟨.bot, set_ext fun c => ⟨fun hc => ?_, fun h => False.elim h⟩⟩
          rcases (rowSet_side_iff hk a c).mp (hc _ ha) with h0 | h1
          · exact hx0 (h0 ▸ hc)
          · exact hx1 (h1 ▸ hc)
    · have allBase : ∀ x, A (.base x) := by
        intro x r hr
        cases r with
        | high _ => rfl
        | side a => exact False.elim (hside ⟨a, hr⟩)
        | priv e => exact False.elim (hpriv ⟨e, hr⟩)
      by_cases hhigh : ∃ y, R (.high y)
      · obtain ⟨y, hy⟩ := hhigh
        by_cases huniq : ∀ y', R (.high y') → y' = y
        · refine ⟨.yPort y, set_ext fun c => ⟨fun hc => hc _ hy, fun hc r hr => ?_⟩⟩
          cases r with
          | high y' => rw [huniq y' hr]; exact hc
          | side a => exact False.elim (hside ⟨a, hr⟩)
          | priv e => exact False.elim (hpriv ⟨e, hr⟩)
        · have hdiff : ∃ y', R (.high y') ∧ y' ≠ y :=
            Classical.byContradiction fun hall =>
              huniq fun y' hy' => Classical.byContradiction fun hne => hall ⟨y', hy', hne⟩
          obtain ⟨y', hy', hney⟩ := hdiff
          have noTag : ∀ e, ¬A (.tag e) := by
            intro e hte
            have h1 := hte _ hy
            have h2 := hte _ hy'
            simp only [rowSet, inc, decide_eq_true_eq] at h1 h2
            exact hney (h2.symm.trans h1)
          have uniqBridge : ∀ {b1 b2}, A (.bridge b1) → A (.bridge b2) → b1 = b2 := by
            intro b1 b2 hb1 hb2
            have h1y := hb1 _ hy
            have h1y' := hb1 _ hy'
            have h2y := hb2 _ hy
            have h2y' := hb2 _ hy'
            simp only [rowSet, inc, decide_eq_true_eq] at h1y h1y' h2y h2y'
            have hy_run : y'.run = y.run := h1y'.1.symm.trans h1y.1
            have hy_idx : y'.idx.1 ≠ y.idx.1 := fun hi =>
              hney ((yport_eq_iff y' y).mpr ⟨hy_run, hi⟩)
            exact (yedge_eq_iff b1 b2).mpr ⟨h1y.1.trans h2y.1.symm, by omega⟩
          by_cases hbr : ∃ b, A (.bridge b)
          · obtain ⟨b, hb⟩ := hbr
            refine ⟨.yEdge b, set_ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
            · cases c with
              | base _ => trivial
              | bridge b' => exact uniqBridge hc hb
              | tag e => exact False.elim (noTag e hc)
            · cases c with
              | base x => exact allBase x
              | bridge b' => dsimp [eval] at hc; subst hc; exact hb
              | tag _ => exact False.elim hc
          · refine ⟨.base, set_ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
            · cases c with
              | base _ => trivial
              | bridge b => exact False.elim (hbr ⟨b, hc⟩)
              | tag e => exact False.elim (noTag e hc)
            · cases c with
              | base x => exact allBase x
              | bridge _ => exact False.elim hc
              | tag _ => exact False.elim hc
      · refine ⟨.top, set_ext fun c => ⟨fun _ => trivial, fun _ r hr => ?_⟩⟩
        cases r with
        | high y => exact False.elim (hhigh ⟨y, hr⟩)
        | side a => exact False.elim (hside ⟨a, hr⟩)
        | priv e => exact False.elim (hpriv ⟨e, hr⟩)

theorem isIntent_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (A : Col k lenX lenY → Prop) :
    IsIntent hk A ↔ ∃ u : Code k lenX lenY, A = eval hk u := by
  constructor
  · rintro ⟨R, rfl⟩; exact exists_code_of_interRows hk R
  · rintro ⟨u, rfl⟩; exact isIntent_eval hk u

def codeLe {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Code k lenX lenY → Code k lenX lenY → Prop
  | .bot, _ => True
  | .xPort _, .bot => False
  | .xPort x, .xPort x' => x = x'
  | .xPort x, .xEdge a => a.run = x.run ∧ (x.idx.1 = a.idx.1 ∨ x.idx.1 = a.idx.1 + 1)
  | .xPort _, .base => True
  | .xPort _, .yEdge _ => True
  | .xPort _, .yPort _ => True
  | .xPort x, .link e => linkX hk lenX e = x
  | .xPort _, .top => True
  | .xEdge a, .xEdge a' => a = a'
  | .xEdge _, .base => True
  | .xEdge _, .yEdge _ => True
  | .xEdge _, .yPort _ => True
  | .xEdge _, .top => True
  | .xEdge _, _ => False
  | .base, .base => True
  | .base, .yEdge _ => True
  | .base, .yPort _ => True
  | .base, .top => True
  | .base, _ => False
  | .yEdge b, .yEdge b' => b = b'
  | .yEdge b, .yPort y => b.run = y.run ∧ (y.idx.1 = b.idx.1 ∨ y.idx.1 = b.idx.1 + 1)
  | .yEdge _, .top => True
  | .yEdge _, _ => False
  | .yPort y, .yPort y' => y = y'
  | .yPort _, .top => True
  | .yPort _, _ => False
  | .link e, .link e' => e = e'
  | .link e, .yPort y => linkY lenY e = y
  | .link _, .top => True
  | .link _, _ => False
  | .top, .top => True
  | .top, _ => False

theorem subset_eval_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    SubsetCol (eval hk u) (eval hk v) ↔ codeLe hk u v := by
  let z0 : Fin k := ⟨0, by omega⟩
  let z1 : Fin k := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
  constructor
  · intro h
    cases u with
    | bot => trivial
    | xPort x =>
      have hx := h (.base x) rfl
      cases v with
      | bot => exact hx
      | xPort x' => injection hx
      | xEdge a => simp only [eval, rowSet, inc, decide_eq_true_eq] at hx; exact hx
      | base | yEdge _ | yPort _ | top => trivial
      | link e => simp only [eval, rowSet, inc, decide_eq_true_eq] at hx; exact hx
    | xEdge a =>
      let x0 : XPort k lenX := ⟨a.run, ⟨a.idx.1, by have := a.idx.isLt; omega⟩⟩
      let x1 : XPort k lenX := ⟨a.run, ⟨a.idx.1 + 1, by have := a.idx.isLt; omega⟩⟩
      have h0 := h (.base x0) (by simp [eval, rowSet, inc, x0])
      have h1 := h (.base x1) (by simp [eval, rowSet, inc, x1])
      have hne01 : x0 ≠ x1 := fun heq => by have := congrArg (fun p => p.idx.1) heq; dsimp [x0, x1] at this; omega
      cases v with
      | bot => exact h0
      | xPort x' =>
        injection h0 with h0'
        injection h1 with h1'
        exact False.elim (hne01 (h0'.trans h1'.symm))
      | xEdge a' =>
        simp only [eval, rowSet, inc, decide_eq_true_eq, x0, x1] at h0 h1
        exact (xedge_eq_iff a a').mpr ⟨h0.1.symm, by omega⟩
      | base | yEdge _ | yPort _ | top => trivial
      | link e =>
        simp only [eval, rowSet, inc, decide_eq_true_eq] at h0 h1
        exact False.elim (hne01 (h0.symm.trans h1))
    | base =>
      let x0 : XPort k lenX := ⟨z0, ⟨0, Nat.zero_lt_succ _⟩⟩
      let x1 : XPort k lenX := ⟨z1, ⟨0, Nat.zero_lt_succ _⟩⟩
      have hne01 : x0 ≠ x1 := fun heq => hz01 (congrArg XPort.run heq)
      have h0 := h (.base x0) trivial
      have h1 := h (.base x1) trivial
      cases v with
      | bot => exact h0
      | xPort x' =>
        injection h0 with h0'
        injection h1 with h1'
        exact False.elim (hne01 (h0'.trans h1'.symm))
      | xEdge a =>
        let xn : XPort k lenX := ⟨nextRun hk a.run, ⟨0, Nat.zero_lt_succ _⟩⟩
        have hn := h (.base xn) trivial
        simp only [eval, rowSet, inc, decide_eq_true_eq, xn] at hn
        exact False.elim (nextRun_ne_self hk a.run hn.1.symm)
      | base | yEdge _ | yPort _ | top => trivial
      | link e =>
        simp only [eval, rowSet, inc, decide_eq_true_eq] at h0 h1
        exact False.elim (hne01 (h0.symm.trans h1))
    | yEdge b =>
      have hb := h (.bridge b) rfl
      cases v with
      | bot | base => exact hb
      | xPort _ => nomatch hb
      | xEdge _ | link _ => simp [eval, rowSet, inc] at hb
      | yEdge b' => exact hb
      | yPort y => simp only [eval, rowSet, inc, decide_eq_true_eq] at hb; exact hb
      | top => trivial
    | yPort y =>
      have tagHelper : ∀ e : Link k, linkY lenY e = y → codeLe hk (.yPort y) v := by
        intro e he
        have htv := h (.tag e) (by simp [eval, rowSet, inc, he])
        let xn : XPort k lenX := ⟨nextRun hk (linkX hk lenX e).run, ⟨0, Nat.zero_lt_succ _⟩⟩
        have hbn := h (.base xn) rfl
        cases v with
        | bot | base | yEdge _ => exact htv
        | xPort _ => nomatch htv
        | xEdge _ => simp [eval, rowSet, inc] at htv
        | yPort y' =>
          simp only [eval, rowSet, inc, decide_eq_true_eq] at htv
          exact he.symm.trans htv
        | link e' =>
          simp only [eval, rowSet, inc, decide_eq_true_eq] at htv hbn
          subst htv
          have hrun := congrArg XPort.run hbn
          exact False.elim (nextRun_ne_self hk _ hrun.symm)
        | top => trivial
      by_cases hy0 : y.idx.1 = 0
      · exact tagHelper ⟨y.run, false⟩ ((yport_eq_iff _ _).mpr ⟨rfl, hy0.symm⟩)
      · by_cases hytop : y.idx.1 = lenY y.run
        · exact tagHelper ⟨y.run, true⟩ ((yport_eq_iff _ _).mpr ⟨rfl, hytop.symm⟩)
        · have hylt : y.idx.1 < lenY y.run := by have := y.idx.isLt; omega
          let b0 : YEdge k lenY := ⟨y.run, ⟨y.idx.1 - 1, by omega⟩⟩
          let b1 : YEdge k lenY := ⟨y.run, ⟨y.idx.1, hylt⟩⟩
          have hb0 := h (.bridge b0) (by simp [eval, rowSet, inc, b0]; omega)
          have hb1 := h (.bridge b1) (by simp [eval, rowSet, inc, b1])
          have hneb : b0 ≠ b1 := fun heq => by have := congrArg (fun s => s.idx.1) heq; dsimp [b0, b1] at this; omega
          cases v with
          | bot | base => exact hb0
          | xPort _ => nomatch hb0
          | xEdge _ | link _ => simp [eval, rowSet, inc] at hb0
          | yEdge b' =>
            dsimp [eval] at hb0 hb1
            exact False.elim (hneb (hb0.trans hb1.symm))
          | yPort y' =>
            simp only [eval, rowSet, inc, decide_eq_true_eq, b0, b1] at hb0 hb1
            exact (yport_eq_iff y y').mpr ⟨hb0.1, by omega⟩
          | top => trivial
    | link e =>
      have ht := h (.tag e) (by simp [eval, rowSet, inc])
      cases v with
      | bot | base | yEdge _ => exact ht
      | xPort _ => nomatch ht
      | xEdge _ => simp [eval, rowSet, inc] at ht
      | link e' => simp only [eval, rowSet, inc, decide_eq_true_eq] at ht; exact ht.symm
      | yPort y => simp only [eval, rowSet, inc, decide_eq_true_eq] at ht; exact ht
      | top => trivial
    | top =>
      let e0 : Link k := ⟨z0, false⟩
      let e1 : Link k := ⟨z1, false⟩
      have ht0 := h (.tag e0) trivial
      have ht1 := h (.tag e1) trivial
      cases v with
      | bot | base | yEdge _ => exact ht0
      | xPort _ => nomatch ht0
      | xEdge _ => simp [eval, rowSet, inc] at ht0
      | yPort y =>
        simp only [eval, rowSet, inc, decide_eq_true_eq, yport_eq_iff, linkY, e0, e1] at ht0 ht1
        exact False.elim (hz01 (ht0.1.trans ht1.1.symm))
      | link e' =>
        simp only [eval, rowSet, inc, decide_eq_true_eq] at ht0 ht1
        exact False.elim (hz01 (congrArg Link.run (ht0.symm.trans ht1)))
      | top => trivial
  · intro h c hc
    cases u with
    | bot => exact False.elim hc
    | xPort x =>
      dsimp [eval] at hc; subst hc
      cases v with
      | bot => exact False.elim h
      | xPort x' => dsimp [codeLe] at h; subst h; rfl
      | xEdge a => simp only [eval, rowSet, inc, decide_eq_true_eq]; exact h
      | base | yEdge _ | top => trivial
      | yPort _ => rfl
      | link e => simp only [eval, rowSet, inc, decide_eq_true_eq]; exact h
    | xEdge a =>
      cases v with
      | xEdge a' => dsimp [codeLe] at h; subst h; exact hc
      | base | yEdge _ =>
        cases c with
        | base _ => trivial
        | bridge _ | tag _ => simp [eval, rowSet, inc] at hc
      | yPort _ =>
        cases c with
        | base _ => rfl
        | bridge _ | tag _ => simp [eval, rowSet, inc] at hc
      | top => trivial
      | bot | xPort _ | link _ => exact False.elim h
    | base =>
      cases c with
      | bridge _ | tag _ => exact False.elim hc
      | base _ =>
        cases v with
        | base | yEdge _ | top => trivial
        | yPort _ => rfl
        | bot | xPort _ | xEdge _ | link _ => exact False.elim h
    | yEdge b =>
      cases v with
      | yEdge b' => dsimp [codeLe] at h; subst h; exact hc
      | yPort y =>
        dsimp [codeLe] at h
        cases c with
        | base _ => rfl
        | bridge b' =>
          dsimp [eval] at hc; subst hc
          simp only [eval, rowSet, inc, decide_eq_true_eq]
          exact h
        | tag _ => exact False.elim hc
      | top => trivial
      | bot | xPort _ | xEdge _ | base | link _ => exact False.elim h
    | yPort y =>
      cases v with
      | yPort y' => dsimp [codeLe] at h; subst h; exact hc
      | top => trivial
      | bot | xPort _ | xEdge _ | base | yEdge _ | link _ => exact False.elim h
    | link e =>
      cases v with
      | link e' => dsimp [codeLe] at h; subst h; exact hc
      | yPort y =>
        dsimp [codeLe] at h
        cases c with
        | base _ => rfl
        | bridge _ => simp [eval, rowSet, inc] at hc
        | tag e' =>
          simp only [eval, rowSet, inc, decide_eq_true_eq] at hc ⊢
          subst hc
          exact h
      | top => trivial
      | bot | xPort _ | xEdge _ | base | yEdge _ => exact False.elim h
    | top =>
      cases v with
      | top => trivial
      | bot | xPort _ | xEdge _ | base | yEdge _ | yPort _ | link _ => exact False.elim h

theorem codeLe_refl {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u : Code k lenX lenY) : codeLe hk u u :=
  (subset_eval_iff hk u u).mp (fun _ hc => hc)

theorem codeLe_trans {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {u v w : Code k lenX lenY} (h1 : codeLe hk u v) (h2 : codeLe hk v w) :
    codeLe hk u w :=
  (subset_eval_iff hk u w).mp fun c hc =>
    (subset_eval_iff hk v w).mpr h2 c ((subset_eval_iff hk u v).mpr h1 c hc)

theorem codeLe_antisymm {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (h1 : codeLe hk u v) (h2 : codeLe hk v u) : u = v := by
  cases u <;> cases v <;> try exact False.elim h1
  all_goals try exact False.elim h2
  all_goals try rfl
  · exact congrArg Code.xPort h1
  · exact congrArg Code.xEdge h1
  · exact congrArg Code.yEdge h1
  · exact congrArg Code.yPort h1
  · exact congrArg Code.link h1

theorem eval_injective {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (h : eval hk u = eval hk v) : u = v := by
  have h1 : codeLe hk u v := (subset_eval_iff hk u v).mp (fun _ hc => h ▸ hc)
  have h2 : codeLe hk v u := (subset_eval_iff hk v u).mp (fun _ hc => h.symm ▸ hc)
  exact codeLe_antisymm h1 h2

def codeLt {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) : Prop :=
  codeLe hk u v ∧ ¬codeLe hk v u

theorem codeLt_iff_le_and_ne {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    codeLt hk u v ↔ codeLe hk u v ∧ u ≠ v := by
  constructor
  · rintro ⟨hle, hnle⟩
    exact ⟨hle, fun h => hnle (h ▸ codeLe_refl hk u)⟩
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hge => hne (codeLe_antisymm hle hge)⟩

def codeCover {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Code k lenX lenY → Code k lenX lenY → Prop
  | .bot, .xPort _ => True
  | .xPort x, .xEdge a => a.run = x.run ∧ (x.idx.1 = a.idx.1 ∨ x.idx.1 = a.idx.1 + 1)
  | .xPort x, .base => lenX x.run = 0
  | .xPort x, .link e => linkX hk lenX e = x
  | .xEdge _, .base => True
  | .base, .yEdge _ => True
  | .base, .yPort y => lenY y.run = 0
  | .yEdge b, .yPort y => b.run = y.run ∧ (y.idx.1 = b.idx.1 ∨ y.idx.1 = b.idx.1 + 1)
  | .link e, .yPort y => linkY lenY e = y
  | .yPort _, .top => True
  | _, _ => False

theorem codeCover_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    codeCover hk u v ↔
      codeLt hk u v ∧ ¬∃ w, codeLt hk u w ∧ codeLt hk w v := by
  let z0 : Fin k := ⟨0, by omega⟩
  have mkLt : ∀ {a b : Code k lenX lenY}, codeLe hk a b → a ≠ b → codeLt hk a b :=
    fun hle hne => (codeLt_iff_le_and_ne hk _ _).mpr ⟨hle, hne⟩
  have unLt : ∀ {a b : Code k lenX lenY}, codeLt hk a b → codeLe hk a b ∧ a ≠ b :=
    fun h => (codeLt_iff_le_and_ne hk _ _).mp h
  constructor
  · intro hc
    cases u with
    | bot =>
      cases v with
      | xPort x =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨_, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hne1 rfl
        | xPort x' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | xEdge _ | base | yEdge _ | yPort _ | link _ | top => exact hle2
      | bot | xEdge _ | base | yEdge _ | yPort _ | link _ | top => exact False.elim hc
    | xPort x =>
      cases v with
      | xEdge a =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hle1
        | xPort x' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | xEdge a' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | base | yEdge _ | yPort _ | link _ | top => exact hle2
      | base =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hle1
        | xPort x' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | xEdge a =>
          dsimp [codeLe] at hle1
          dsimp [codeCover] at hc
          have hlen : lenX a.run = 0 := (congrArg lenX hle1.1).trans hc
          have hailt := a.idx.isLt
          omega
        | base => exact hne2 rfl
        | yEdge _ | yPort _ | link _ | top => exact hle2
      | link e =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | bot => exact hle1
        | xPort x' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | link e' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | xEdge _ | base | yEdge _ | yPort _ | top => exact hle2
      | bot | xPort _ | yEdge _ | yPort _ | top => exact False.elim hc
    | xEdge a =>
      cases v with
      | base =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | xEdge a' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | base => exact hne2 rfl
        | bot | xPort _ | link _ => exact hle1
        | yEdge _ | yPort _ | top => exact hle2
      | bot | xPort _ | xEdge _ | yEdge _ | yPort _ | link _ | top => exact False.elim hc
    | base =>
      cases v with
      | yEdge b =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | base => exact hne1 rfl
        | yEdge b' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | xPort _ | xEdge _ | link _ => exact hle1
        | yPort _ | top => exact hle2
      | yPort y =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | base => exact hne1 rfl
        | yEdge b =>
          dsimp [codeLe] at hle2
          dsimp [codeCover] at hc
          have hlen : lenY b.run = 0 := (congrArg lenY hle2.1).trans hc
          have hbilt := b.idx.isLt
          omega
        | yPort y' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | xPort _ | xEdge _ | link _ => exact hle1
        | top => exact hle2
      | bot | xPort _ | xEdge _ | base | link _ | top => exact False.elim hc
    | yEdge b =>
      cases v with
      | yPort y =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | yEdge b' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | yPort y' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | xPort _ | xEdge _ | base | link _ => exact hle1
        | top => exact hle2
      | bot | xPort _ | xEdge _ | base | yEdge _ | link _ | top => exact False.elim hc
    | yPort y =>
      cases v with
      | top =>
        refine ⟨mkLt trivial (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨_, hne2⟩ := unLt hw2
        cases w with
        | yPort y' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | top => exact hne2 rfl
        | bot | xPort _ | xEdge _ | base | yEdge _ | link _ => exact hle1
      | bot | xPort _ | xEdge _ | base | yEdge _ | yPort _ | link _ => exact False.elim hc
    | link e =>
      cases v with
      | yPort y =>
        refine ⟨mkLt hc (by nofun), fun ⟨w, hw1, hw2⟩ => ?_⟩
        obtain ⟨hle1, hne1⟩ := unLt hw1
        obtain ⟨hle2, hne2⟩ := unLt hw2
        cases w with
        | link e' => dsimp [codeLe] at hle1; subst hle1; exact hne1 rfl
        | yPort y' => dsimp [codeLe] at hle2; subst hle2; exact hne2 rfl
        | bot | xPort _ | xEdge _ | base | yEdge _ => exact hle1
        | top => exact hle2
      | bot | xPort _ | xEdge _ | base | yEdge _ | link _ | top => exact False.elim hc
    | top => exact False.elim hc
  · rintro ⟨hlt, hmid⟩
    obtain ⟨hle, hne⟩ := unLt hlt
    cases u with
    | bot =>
      cases v with
      | bot => exact False.elim (hne rfl)
      | xPort _ => trivial
      | xEdge a =>
        let x0 : XPort k lenX := ⟨a.run, ⟨a.idx.1, by have := a.idx.isLt; omega⟩⟩
        exact False.elim (hmid ⟨.xPort x0, mkLt trivial (by nofun),
          mkLt ⟨rfl, .inl rfl⟩ (by nofun)⟩)
      | base =>
        exact False.elim (hmid ⟨.xPort ⟨z0, ⟨0, Nat.zero_lt_succ _⟩⟩,
          mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | yEdge _ | yPort _ | top =>
        exact False.elim (hmid ⟨.base, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | link e =>
        exact False.elim (hmid ⟨.xPort (linkX hk lenX e),
          mkLt trivial (by nofun), mkLt rfl (by nofun)⟩)
    | xPort x =>
      cases v with
      | bot => exact hle
      | xPort x' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | xEdge _ => exact hle
      | base =>
        dsimp [codeCover]
        by_cases h0 : lenX x.run = 0
        · exact h0
        · by_cases hlt_idx : x.idx.1 < lenX x.run
          · let a : XEdge k lenX := ⟨x.run, ⟨x.idx.1, hlt_idx⟩⟩
            exact False.elim (hmid ⟨.xEdge a, mkLt ⟨rfl, .inl rfl⟩ (by nofun), mkLt trivial (by nofun)⟩)
          · have hxtop : x.idx.1 = lenX x.run := by have := x.idx.isLt; omega
            let a : XEdge k lenX := ⟨x.run, ⟨lenX x.run - 1, by omega⟩⟩
            exact False.elim (hmid ⟨.xEdge a, mkLt ⟨rfl, .inr (by dsimp [a]; omega)⟩ (by nofun),
              mkLt trivial (by nofun)⟩)
      | yEdge _ | yPort _ | top =>
        exact False.elim (hmid ⟨.base, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | link _ => exact hle
    | xEdge a =>
      cases v with
      | xEdge a' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | base => trivial
      | yEdge _ | yPort _ | top =>
        exact False.elim (hmid ⟨.base, mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | bot | xPort _ | link _ => exact hle
    | base =>
      cases v with
      | base => exact False.elim (hne rfl)
      | yEdge _ => trivial
      | yPort y =>
        dsimp [codeCover]
        by_cases h0 : lenY y.run = 0
        · exact h0
        · by_cases hlt_idx : y.idx.1 < lenY y.run
          · let b : YEdge k lenY := ⟨y.run, ⟨y.idx.1, hlt_idx⟩⟩
            exact False.elim (hmid ⟨.yEdge b, mkLt trivial (by nofun), mkLt ⟨rfl, .inl rfl⟩ (by nofun)⟩)
          · have hytop : y.idx.1 = lenY y.run := by have := y.idx.isLt; omega
            let b : YEdge k lenY := ⟨y.run, ⟨lenY y.run - 1, by omega⟩⟩
            exact False.elim (hmid ⟨.yEdge b, mkLt trivial (by nofun),
              mkLt ⟨rfl, .inr (by dsimp [b]; omega)⟩ (by nofun)⟩)
      | top =>
        exact False.elim (hmid ⟨.yPort ⟨z0, ⟨0, Nat.zero_lt_succ _⟩⟩,
          mkLt trivial (by nofun), mkLt trivial (by nofun)⟩)
      | bot | xPort _ | xEdge _ | link _ => exact hle
    | yEdge b =>
      cases v with
      | yEdge b' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | yPort _ => exact hle
      | top =>
        let y0 : YPort k lenY := ⟨b.run, ⟨b.idx.1, by have := b.idx.isLt; omega⟩⟩
        exact False.elim (hmid ⟨.yPort y0, mkLt ⟨rfl, .inl rfl⟩ (by nofun), mkLt trivial (by nofun)⟩)
      | bot | xPort _ | xEdge _ | base | link _ => exact hle
    | yPort y =>
      cases v with
      | yPort y' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | top => trivial
      | bot | xPort _ | xEdge _ | base | yEdge _ | link _ => exact hle
    | link e =>
      cases v with
      | link e' => dsimp [codeLe] at hle; subst hle; exact False.elim (hne rfl)
      | yPort _ => exact hle
      | top =>
        exact False.elim (hmid ⟨.yPort (linkY lenY e), mkLt rfl (by nofun), mkLt trivial (by nofun)⟩)
      | bot | xPort _ | xEdge _ | base | yEdge _ => exact hle
    | top =>
      cases v with
      | top => exact False.elim (hne rfl)
      | bot | xPort _ | xEdge _ | base | yEdge _ | yPort _ | link _ => exact hle

theorem strictSubset_eval_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    StrictSubsetCol (eval hk u) (eval hk v) ↔ codeLt hk u v := by
  dsimp [StrictSubsetCol, codeLt]
  rw [subset_eval_iff hk u v, subset_eval_iff hk v u]

theorem intentCover_eval_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    IntentCover hk (eval hk u) (eval hk v) ↔ codeCover hk u v := by
  rw [codeCover_iff hk u v]
  dsimp [IntentCover]
  rw [strictSubset_eval_iff hk u v]
  constructor
  · rintro ⟨_, _, hlt, hmid⟩
    refine ⟨hlt, fun ⟨w, hw1, hw2⟩ => hmid ⟨eval hk w, isIntent_eval hk w, ?_, ?_⟩⟩
    · exact (strictSubset_eval_iff hk u w).mpr hw1
    · exact (strictSubset_eval_iff hk w v).mpr hw2
  · rintro ⟨hlt, hmid⟩
    refine ⟨isIntent_eval hk u, isIntent_eval hk v, hlt, ?_⟩
    rintro ⟨C, hC, h1, h2⟩
    obtain ⟨w, rfl⟩ := (isIntent_iff hk C).mp hC
    exact hmid ⟨w, (strictSubset_eval_iff hk u w).mp h1,
      (strictSubset_eval_iff hk w v).mp h2⟩

def codeEdge {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) : Prop :=
  codeCover hk u v ∨ codeCover hk v u

def codeComp {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) : Prop :=
  codeLe hk u v ∨ codeLe hk v u

theorem codeEdge_symm {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (h : codeEdge hk u v) : codeEdge hk v u :=
  h.elim .inr .inl

theorem codeComp_symm {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (h : codeComp hk u v) : codeComp hk v u :=
  h.elim .inr .inl

/-- Order-reversing lattice anti-isomorphism induced by matrix transpose duality. -/
def dualCode {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} :
    Code k lenX lenY → Code k lenY (dualLenY hk lenX)
  | .bot => .top
  | .xPort x =>
      .yPort ⟨prevRun hk x.run, ⟨x.idx.1, by simp [dualLenY, nextRun_prevRun hk]⟩⟩
  | .xEdge a =>
      .yEdge ⟨prevRun hk a.run, ⟨a.idx.1, by simp [dualLenY, nextRun_prevRun hk]⟩⟩
  | .base => .base
  | .yEdge b => .xEdge ⟨b.run, b.idx⟩
  | .yPort y => .xPort ⟨y.run, y.idx⟩
  | .link e => .link (dualLink hk e)
  | .top => .bot

private theorem dualLink_surj {k : Nat} (hk : 2 ≤ k) (e' : Link k) :
    ∃ e : Link k, dualLink hk e = e' := by
  rcases e' with ⟨r', b'⟩
  cases b'
  · exact ⟨⟨r', true⟩, rfl⟩
  · exact ⟨⟨nextRun hk r', false⟩, by simp [dualLink, prevRun_nextRun hk]⟩

theorem dualCode_surj {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (w' : Code k lenY (dualLenY hk lenX)) :
    ∃ w : Code k lenX lenY, dualCode hk w = w' := by
  cases w' with
  | top => exact ⟨.bot, rfl⟩
  | bot => exact ⟨.top, rfl⟩
  | base => exact ⟨.base, rfl⟩
  | xPort y => exact ⟨.yPort ⟨y.run, y.idx⟩, rfl⟩
  | xEdge b => exact ⟨.yEdge ⟨b.run, b.idx⟩, rfl⟩
  | yPort y' =>
    refine ⟨.xPort ⟨nextRun hk y'.run, ⟨y'.idx.1, y'.idx.isLt⟩⟩, ?_⟩
    dsimp [dualCode]
    exact congrArg Code.yPort ((yport_eq_iff _ _).mpr ⟨prevRun_nextRun hk y'.run, rfl⟩)
  | yEdge b' =>
    refine ⟨.xEdge ⟨nextRun hk b'.run, ⟨b'.idx.1, b'.idx.isLt⟩⟩, ?_⟩
    dsimp [dualCode]
    exact congrArg Code.yEdge ((yedge_eq_iff _ _).mpr ⟨prevRun_nextRun hk b'.run, rfl⟩)
  | link e' =>
    obtain ⟨e, he⟩ := dualLink_surj hk e'
    exact ⟨.link e, congrArg Code.link he⟩

theorem dualCode_le_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    codeLe hk (dualCode hk u) (dualCode hk v) ↔ codeLe hk v u := by
  have prevRun_inj : ∀ {r1 r2 : Fin k}, prevRun hk r1 = prevRun hk r2 → r1 = r2 := by
    intro r1 r2 h
    have h' := congrArg (nextRun hk) h
    rw [nextRun_prevRun hk, nextRun_prevRun hk] at h'
    exact h'
  cases u <;> cases v <;> try (dsimp [dualCode, codeLe]; exact Iff.rfl)
  · -- xPort, xPort
    rename_i x1 x2
    simp only [dualCode, codeLe, xport_eq_iff, yport_eq_iff]
    exact ⟨fun ⟨hr, hi⟩ => ⟨(prevRun_inj hr).symm, hi.symm⟩,
           fun ⟨hr, hi⟩ => ⟨congrArg (prevRun hk) hr.symm, hi.symm⟩⟩
  · -- xEdge, xPort
    rename_i a x
    simp only [dualCode, codeLe]
    exact ⟨fun ⟨hr, hi⟩ => ⟨prevRun_inj hr, hi⟩,
           fun ⟨hr, hi⟩ => ⟨congrArg (prevRun hk) hr, hi⟩⟩
  · -- xEdge, xEdge
    rename_i a1 a2
    simp only [dualCode, codeLe, xedge_eq_iff, yedge_eq_iff]
    exact ⟨fun ⟨hr, hi⟩ => ⟨(prevRun_inj hr).symm, hi.symm⟩,
           fun ⟨hr, hi⟩ => ⟨congrArg (prevRun hk) hr.symm, hi.symm⟩⟩
  · -- yEdge, yEdge
    rename_i b1 b2
    simp only [dualCode, codeLe, xedge_eq_iff, yedge_eq_iff]
    exact ⟨fun ⟨hr, hi⟩ => ⟨hr.symm, hi.symm⟩, fun ⟨hr, hi⟩ => ⟨hr.symm, hi.symm⟩⟩
  · -- yPort, yPort
    rename_i y1 y2
    simp only [dualCode, codeLe, xport_eq_iff, yport_eq_iff]
    exact ⟨fun ⟨hr, hi⟩ => ⟨hr.symm, hi.symm⟩, fun ⟨hr, hi⟩ => ⟨hr.symm, hi.symm⟩⟩
  · -- yPort, link
    rename_i y e
    rcases e with ⟨er, eb⟩
    cases eb
    · simp only [dualCode, dualLink, codeLe, linkX, linkY, xport_eq_iff, yport_eq_iff,
        nextRun_prevRun hk]
    · simp only [dualCode, dualLink, codeLe, linkX, linkY, xport_eq_iff, yport_eq_iff]
  · -- link, xPort
    rename_i e x
    rcases e with ⟨er, eb⟩
    cases eb
    · simp only [dualCode, dualLink, codeLe, linkX, linkY, dualLenY,
        xport_eq_iff, yport_eq_iff, nextRun_prevRun hk]
      exact ⟨fun ⟨hr, hi⟩ => ⟨prevRun_inj hr, hi⟩,
             fun ⟨hr, hi⟩ => ⟨congrArg (prevRun hk) hr, hi⟩⟩
    · simp only [dualCode, dualLink, codeLe, linkX, linkY,
        xport_eq_iff, yport_eq_iff]
      constructor
      · rintro ⟨rfl, hi⟩
        exact ⟨nextRun_prevRun hk x.run, hi⟩
      · rintro ⟨hr, hi⟩
        have hr' := congrArg (prevRun hk) hr
        rw [prevRun_nextRun hk] at hr'
        exact ⟨hr', hi⟩
  · -- link, link
    rename_i e1 e2
    simp only [dualCode, codeLe]
    exact ⟨fun h => (dualLink_inj hk h).symm, fun h => congrArg (dualLink hk) h.symm⟩

theorem dualCode_lt_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    codeLt hk (dualCode hk u) (dualCode hk v) ↔ codeLt hk v u := by
  dsimp [codeLt]
  rw [dualCode_le_iff hk u v, dualCode_le_iff hk v u]

theorem dualCode_cover_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    codeCover hk (dualCode hk u) (dualCode hk v) ↔ codeCover hk v u := by
  rw [codeCover_iff hk, codeCover_iff hk, dualCode_lt_iff hk u v]
  constructor
  · rintro ⟨hlt, hmid⟩
    refine ⟨hlt, fun ⟨w, hw1, hw2⟩ => hmid ⟨dualCode hk w, ?_, ?_⟩⟩
    · exact (dualCode_lt_iff hk u w).mpr hw2
    · exact (dualCode_lt_iff hk w v).mpr hw1
  · rintro ⟨hlt, hmid⟩
    refine ⟨hlt, fun ⟨w', hw1, hw2⟩ => ?_⟩
    obtain ⟨w, rfl⟩ := dualCode_surj hk w'
    exact hmid ⟨w, (dualCode_lt_iff hk w v).mp hw2, (dualCode_lt_iff hk u w).mp hw1⟩

theorem dualCode_edge_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    codeEdge hk (dualCode hk u) (dualCode hk v) ↔ codeEdge hk u v := by
  dsimp [codeEdge]
  rw [dualCode_cover_iff hk u v, dualCode_cover_iff hk v u, or_comm]

theorem dualCode_comp_iff {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (u v : Code k lenX lenY) :
    codeComp hk (dualCode hk u) (dualCode hk v) ↔ codeComp hk u v := by
  dsimp [codeComp]
  rw [dualCode_le_iff hk u v, dualCode_le_iff hk v u, or_comm]

/-! ## Universal Rooted Chain-Bag Obstruction (`noChainBags`) -/

private def inBlockX {k : Nat} {lenX lenY : Fin k → Nat} (i : Fin k) :
    Code k lenX lenY → Prop
  | .xPort x => x.run = i
  | .xEdge a => a.run = i
  | .link ⟨r, false⟩ => r = i
  | _ => False

private def inBlockY {k : Nat} {lenX lenY : Fin k → Nat} (i : Fin k) :
    Code k lenX lenY → Prop
  | .yPort y => y.run = i
  | .yEdge b => b.run = i
  | .link ⟨r, true⟩ => r = i
  | _ => False

private def prefixX {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : (m : Nat) → m ≤ lenX i → T → Prop
  | 0, _, t => M.occ (.xPort ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩) t
  | m + 1, hm, t =>
      (prefixX M i m (Nat.le_of_succ_le hm) t ∨
        M.occ (.xEdge ⟨i, ⟨m, hm⟩⟩) t) ∨
      M.occ (.xPort ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩) t

private theorem prefixX_port {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : ∀ (m : Nat) (hm : m ≤ lenX i) (j : Nat) (hj : j ≤ m) (t : T),
    M.occ (.xPort ⟨i, ⟨j, Nat.lt_succ_of_le (Nat.le_trans hj hm)⟩⟩) t →
      prefixX M i m hm t
  | 0, _, j, hj, _, ht => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact ht
  | m + 1, hm, j, hj, t, ht => by
      by_cases hjm : j = m + 1
      · subst hjm
        exact .inr ht
      · exact .inl (.inl (prefixX_port M i m (Nat.le_of_succ_le hm) j (by omega) t ht))

private theorem prefixX_root {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : ∀ (m : Nat) (hm : m ≤ lenX i),
    ∃ a, RootSubtree M.depth M.anc (prefixX M i m hm) a
  | 0, _ => M.subtree (v := .xPort ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩) trivial
  | m + 1, hm => by
      have ih := prefixX_root hk M i m (Nat.le_of_succ_le hm)
      let xm : XPort k lenX := ⟨i, ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩⟩
      let am : XEdge k lenX := ⟨i, ⟨m, hm⟩⟩
      let xm1 : XPort k lenX := ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩
      obtain ⟨t1, ht1x, ht1a⟩ := M.covers (.xPort xm) (.xEdge am) (.inl ⟨rfl, .inl rfl⟩)
      have hsub1 := unionSubtree @M.trans @M.along ih (M.subtree (v := .xEdge am) trivial)
        ⟨t1, prefixX_port M i m (Nat.le_of_succ_le hm) m (Nat.le_refl m) t1 ht1x, ht1a⟩
      obtain ⟨t2, ht2x, ht2a⟩ := M.covers (.xPort xm1) (.xEdge am) (.inl ⟨rfl, .inr rfl⟩)
      exact unionSubtree @M.trans @M.along hsub1 (M.subtree (v := .xPort xm1) trivial)
        ⟨t2, .inr ht2a, ht2x⟩

private theorem prefixX_mem {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : ∀ (m : Nat) (hm : m ≤ lenX i) (t : T),
    prefixX M i m hm t → ∃ u, inBlockX i u ∧ M.occ u t
  | 0, _, _, ht => ⟨.xPort ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩, rfl, ht⟩
  | m + 1, hm, t, ht => by
      rcases ht with (hp | ha) | hx1
      · exact prefixX_mem M i m (Nat.le_of_succ_le hm) t hp
      · exact ⟨.xEdge ⟨i, ⟨m, hm⟩⟩, rfl, ha⟩
      · exact ⟨.xPort ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩, rfl, hx1⟩

private def prefixY {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : (m : Nat) → m ≤ lenY i → T → Prop
  | 0, _, t => M.occ (.yPort ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩) t
  | m + 1, hm, t =>
      (prefixY M i m (Nat.le_of_succ_le hm) t ∨
        M.occ (.yEdge ⟨i, ⟨m, hm⟩⟩) t) ∨
      M.occ (.yPort ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩) t

private theorem prefixY_port {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : ∀ (m : Nat) (hm : m ≤ lenY i) (j : Nat) (hj : j ≤ m) (t : T),
    M.occ (.yPort ⟨i, ⟨j, Nat.lt_succ_of_le (Nat.le_trans hj hm)⟩⟩) t →
      prefixY M i m hm t
  | 0, _, j, hj, _, ht => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact ht
  | m + 1, hm, j, hj, t, ht => by
      by_cases hjm : j = m + 1
      · subst hjm
        exact .inr ht
      · exact .inl (.inl (prefixY_port M i m (Nat.le_of_succ_le hm) j (by omega) t ht))

private theorem prefixY_root {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : ∀ (m : Nat) (hm : m ≤ lenY i),
    ∃ a, RootSubtree M.depth M.anc (prefixY M i m hm) a
  | 0, _ => M.subtree (v := .yPort ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩) trivial
  | m + 1, hm => by
      have ih := prefixY_root hk M i m (Nat.le_of_succ_le hm)
      let ym : YPort k lenY := ⟨i, ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩⟩
      let bm : YEdge k lenY := ⟨i, ⟨m, hm⟩⟩
      let ym1 : YPort k lenY := ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩
      obtain ⟨t1, ht1b, ht1y⟩ := M.covers (.yEdge bm) (.yPort ym) (.inl ⟨rfl, .inl rfl⟩)
      have hsub1 := unionSubtree @M.trans @M.along ih (M.subtree (v := .yEdge bm) trivial)
        ⟨t1, prefixY_port M i m (Nat.le_of_succ_le hm) m (Nat.le_refl m) t1 ht1y, ht1b⟩
      obtain ⟨t2, ht2b, ht2y⟩ := M.covers (.yEdge bm) (.yPort ym1) (.inl ⟨rfl, .inr rfl⟩)
      exact unionSubtree @M.trans @M.along hsub1 (M.subtree (v := .yPort ym1) trivial)
        ⟨t2, .inr ht2b, ht2y⟩

private theorem prefixY_mem {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk))
    (i : Fin k) : ∀ (m : Nat) (hm : m ≤ lenY i) (t : T),
    prefixY M i m hm t → ∃ u, inBlockY i u ∧ M.occ u t
  | 0, _, _, ht => ⟨.yPort ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩, rfl, ht⟩
  | m + 1, hm, t, ht => by
      rcases ht with (hp | hb) | hy1
      · exact prefixY_mem M i m (Nat.le_of_succ_le hm) t hp
      · exact ⟨.yEdge ⟨i, ⟨m, hm⟩⟩, rfl, hb⟩
      · exact ⟨.yPort ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩, rfl, hy1⟩

theorem noCodeChainBags {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Code k lenX lenY) T (fun _ => True) (codeEdge hk) (codeComp hk)) :
    False := by
  let blockX (i : Fin k) (t : T) : Prop :=
    prefixX M i (lenX i) (Nat.le_refl _) t ∨ M.occ (.link ⟨i, false⟩) t
  let blockY (i : Fin k) (t : T) : Prop :=
    prefixY M i (lenY i) (Nat.le_refl _) t ∨ M.occ (.link ⟨i, true⟩) t
  have rootX : ∀ i, ∃ a, RootSubtree M.depth M.anc (blockX i) a := by
    intro i
    obtain ⟨t, htx, htl⟩ := M.covers (.xPort ⟨i, ⟨lenX i, Nat.lt_succ_self _⟩⟩)
      (.link ⟨i, false⟩) (.inl rfl)
    exact unionSubtree @M.trans @M.along (prefixX_root hk M i (lenX i) (Nat.le_refl _))
      (M.subtree (v := .link ⟨i, false⟩) trivial)
      ⟨t, prefixX_port M i (lenX i) (Nat.le_refl _) (lenX i) (Nat.le_refl _) t htx, htl⟩
  have rootY : ∀ i, ∃ a, RootSubtree M.depth M.anc (blockY i) a := by
    intro i
    obtain ⟨t, htl, hty⟩ := M.covers (.link ⟨i, true⟩)
      (.yPort ⟨i, ⟨lenY i, Nat.lt_succ_self _⟩⟩) (.inl rfl)
    exact unionSubtree @M.trans @M.along (prefixY_root hk M i (lenY i) (Nat.le_refl _))
      (M.subtree (v := .link ⟨i, true⟩) trivial)
      ⟨t, prefixY_port M i (lenY i) (Nat.le_refl _) (lenY i) (Nat.le_refl _) t hty, htl⟩
  have memX : ∀ i t, blockX i t → ∃ u, inBlockX i u ∧ M.occ u t := by
    intro i t ht
    rcases ht with hp | hl
    · exact prefixX_mem M i (lenX i) (Nat.le_refl _) t hp
    · exact ⟨.link ⟨i, false⟩, rfl, hl⟩
  have memY : ∀ i t, blockY i t → ∃ u, inBlockY i u ∧ M.occ u t := by
    intro i t ht
    rcases ht with hp | hl
    · exact prefixY_mem M i (lenY i) (Nat.le_refl _) t hp
    · exact ⟨.link ⟨i, true⟩, rfl, hl⟩
  have disjX : ∀ {i1 i2 : Fin k}, i1 ≠ i2 → ¬∃ t, blockX i1 t ∧ blockX i2 t := by
    intro i1 i2 hne ⟨t, h1, h2⟩
    obtain ⟨u, hu, hbu⟩ := memX i1 t h1
    obtain ⟨v, hv, hbv⟩ := memX i2 t h2
    have half : ∀ {a b : Code k lenX lenY} {ia ib : Fin k},
        inBlockX ia a → inBlockX ib b → codeLe hk a b → ia = ib := by
      intro a b ia ib ha hb hle
      cases a with
      | xPort xa =>
        dsimp [inBlockX] at ha
        cases b with
        | xPort xb => dsimp [codeLe] at hle; subst hle; exact ha.symm.trans hb
        | xEdge ab => dsimp [codeLe, inBlockX] at hb hle; exact ha.symm.trans (hle.1.symm.trans hb)
        | link eb =>
          rcases eb with ⟨rb, bb⟩
          cases bb
          · dsimp [codeLe, linkX, inBlockX] at hb hle
            have hr : rb = xa.run := congrArg XPort.run hle
            exact ha.symm.trans (hr.symm.trans hb)
          · exact False.elim hb
        | bot | base | yEdge _ | yPort _ | top =>
          first | exact False.elim hle | exact False.elim hb
      | xEdge aa =>
        dsimp [inBlockX] at ha
        cases b with
        | xEdge ab => dsimp [codeLe] at hle; subst hle; exact ha.symm.trans hb
        | bot | xPort _ | base | yEdge _ | yPort _ | link _ | top =>
          first | exact False.elim hle | exact False.elim hb
      | link ea =>
        rcases ea with ⟨ra, ba⟩
        cases ba
        · dsimp [inBlockX] at ha
          cases b with
          | link eb =>
            rcases eb with ⟨rb, bb⟩
            cases bb
            · dsimp [codeLe] at hle
              injection hle with hrr _
              exact ha.symm.trans (hrr.trans hb)
            · exact False.elim hb
          | bot | xPort _ | xEdge _ | base | yEdge _ | yPort _ | top =>
            first | exact False.elim hle | exact False.elim hb
        · exact False.elim ha
      | bot | base | yEdge _ | yPort _ | top => exact False.elim ha
    rcases M.chains u v t hbu hbv with hle | hge
    · exact hne (half hu hv hle)
    · exact hne (half hv hu hge).symm
  have disjY : ∀ {i1 i2 : Fin k}, i1 ≠ i2 → ¬∃ t, blockY i1 t ∧ blockY i2 t := by
    intro i1 i2 hne ⟨t, h1, h2⟩
    obtain ⟨u, hu, hbu⟩ := memY i1 t h1
    obtain ⟨v, hv, hbv⟩ := memY i2 t h2
    have half : ∀ {a b : Code k lenX lenY} {ia ib : Fin k},
        inBlockY ia a → inBlockY ib b → codeLe hk a b → ia = ib := by
      intro a b ia ib ha hb hle
      cases a with
      | yPort ya =>
        dsimp [inBlockY] at ha
        cases b with
        | yPort yb => dsimp [codeLe] at hle; subst hle; exact ha.symm.trans hb
        | bot | xPort _ | xEdge _ | base | yEdge _ | link _ | top =>
          first | exact False.elim hle | exact False.elim hb
      | yEdge ba =>
        dsimp [inBlockY] at ha
        cases b with
        | yEdge bb => dsimp [codeLe] at hle; subst hle; exact ha.symm.trans hb
        | yPort yb => dsimp [codeLe, inBlockY] at hb hle; exact ha.symm.trans (hle.1.trans hb)
        | bot | xPort _ | xEdge _ | base | link _ | top =>
          first | exact False.elim hle | exact False.elim hb
      | link ea =>
        rcases ea with ⟨ra, ba⟩
        cases ba
        · exact False.elim ha
        · dsimp [inBlockY] at ha
          cases b with
          | yPort yb =>
            dsimp [codeLe, linkY, inBlockY] at hb hle
            have hr : ra = yb.run := congrArg YPort.run hle
            exact ha.symm.trans (hr.trans hb)
          | link eb =>
            rcases eb with ⟨rb, bb⟩
            cases bb
            · exact False.elim hb
            · dsimp [codeLe] at hle
              injection hle with hrr _
              exact ha.symm.trans (hrr.trans hb)
          | bot | xPort _ | xEdge _ | base | yEdge _ | top =>
            first | exact False.elim hle | exact False.elim hb
      | bot | xPort _ | xEdge _ | base | top => exact False.elim ha
    rcases M.chains u v t hbu hbv with hle | hge
    · exact hne (half hu hv hle)
    · exact hne (half hv hu hge).symm
  have meetXY : ∀ i : Fin k, ∃ t, blockX i t ∧ blockY i t := by
    intro i
    obtain ⟨t, h1, h2⟩ := M.covers (.link ⟨i, false⟩)
      (.yPort ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩) (.inl rfl)
    exact ⟨t, .inr h1, .inl (prefixY_port M i (lenY i) (Nat.le_refl _) 0 (Nat.zero_le _) t h2)⟩
  have meetYX : ∀ i : Fin k, ∃ t, blockY i t ∧ blockX (nextRun hk i) t := by
    intro i
    obtain ⟨t, h1, h2⟩ := M.covers (.xPort ⟨nextRun hk i, ⟨0, Nat.zero_lt_succ _⟩⟩)
      (.link ⟨i, true⟩) (.inl rfl)
    exact ⟨t, .inr h2, .inl (prefixX_port M (nextRun hk i) (lenX (nextRun hk i))
      (Nat.le_refl _) 0 (Nat.zero_le _) t h1)⟩
  let S (r : Fin (2 * k)) : T → Prop :=
    if r.val % 2 = 0 then blockX ⟨r.val / 2, by omega⟩ else blockY ⟨r.val / 2, by omega⟩
  have hroots : ∀ r, ∃ a, RootSubtree M.depth M.anc (S r) a := by
    intro r; dsimp [S]; split
    · exact rootX _
    · exact rootY _
  have hforks : ∀ r, ∃ j1 j2, (∃ t, S j1 t ∧ S r t) ∧ (∃ t, S j2 t ∧ S r t) ∧
      ¬∃ t, S j1 t ∧ S j2 t := by
    intro r
    have hr := r.isLt
    let i : Fin k := ⟨r.val / 2, by omega⟩
    by_cases heven : r.val % 2 = 0
    · let y1 := prevRun hk i
      let j1 : Fin (2 * k) := ⟨2 * y1.val + 1, by have := y1.isLt; omega⟩
      let j2 : Fin (2 * k) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      have hSr : S r = blockX i := by dsimp [S]; rw [if_pos heven]
      have hSj1 : S j1 = blockY y1 := by
        dsimp [S, j1]
        rw [if_neg (by omega)]
        exact congrArg blockY (Fin.ext (by dsimp; omega))
      have hSj2 : S j2 = blockY i := by
        dsimp [S, j2]
        rw [if_neg (by omega)]
        exact congrArg blockY (Fin.ext (by dsimp; omega))
      refine ⟨j1, j2, ?_, ?_, ?_⟩
      · rw [hSj1, hSr]
        obtain ⟨t, ht1, ht2⟩ := meetYX y1
        rw [nextRun_prevRun hk i] at ht2
        exact ⟨t, ht1, ht2⟩
      · rw [hSj2, hSr]
        obtain ⟨t, ht1, ht2⟩ := meetXY i
        exact ⟨t, ht2, ht1⟩
      · rw [hSj1, hSj2]
        apply disjY
        intro heq
        exact cycPrev_ne_self hk i heq
    · let x2 := nextRun hk i
      let j1 : Fin (2 * k) := ⟨2 * i.val, by have := i.isLt; omega⟩
      let j2 : Fin (2 * k) := ⟨2 * x2.val, by have := x2.isLt; omega⟩
      have hSr : S r = blockY i := by dsimp [S]; rw [if_neg heven]
      have hSj1 : S j1 = blockX i := by
        dsimp [S, j1]
        rw [if_pos (by omega)]
        exact congrArg blockX (Fin.ext (by dsimp; omega))
      have hSj2 : S j2 = blockX x2 := by
        dsimp [S, j2]
        rw [if_pos (by omega)]
        exact congrArg blockX (Fin.ext (by dsimp; omega))
      refine ⟨j1, j2, ?_, ?_, ?_⟩
      · rw [hSj1, hSr]
        exact meetXY i
      · rw [hSj2, hSr]
        obtain ⟨t, ht1, ht2⟩ := meetYX i
        exact ⟨t, ht2, ht1⟩
      · rw [hSj1, hSj2]
        exact disjX (nextRun_ne_self hk i).symm
  exact blockObstruction @M.along (by omega) S hroots hforks

def intentEdge {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (A B : Col k lenX lenY → Prop) : Prop :=
  IntentCover hk A B ∨ IntentCover hk B A

def intentComp {k : Nat} {lenX lenY : Fin k → Nat}
    (A B : Col k lenX lenY → Prop) : Prop :=
  SubsetCol A B ∨ SubsetCol B A

/-- Every complete-core path cycle (`k ≥ 2`, arbitrary `lenX, lenY`) admits NO rooted
chain-bag tree decomposition of its row-intersection concept cover graph. -/
theorem noChainBags {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat} {T : Type}
    (M : Model (Col k lenX lenY → Prop) T (IsIntent hk) (intentEdge hk) intentComp) :
    False := by
  let ev : Code k lenX lenY → Col k lenX lenY → Prop := eval hk
  refine noCodeChainBags hk (lenX := lenX) (lenY := lenY) (T := T)
    { depth := M.depth
      anc := M.anc
      trans := M.trans
      along := M.along
      root := fun u => M.root (ev u)
      occ := fun u t => M.occ (ev u) t
      mem := fun u _ => M.mem (ev u) (isIntent_eval hk u)
      above := fun h => M.above h
      path := fun h ay yx => M.path h ay yx
      covers := fun u v he => by
        apply M.covers (ev u) (ev v)
        rcases he with hc | hc
        · exact .inl ((intentCover_eval_iff hk u v).mpr hc)
        · exact .inr ((intentCover_eval_iff hk v u).mpr hc)
      chains := fun u v t hu hv => by
        rcases M.chains (ev u) (ev v) t hu hv with h | h
        · exact .inl ((subset_eval_iff hk u v).mp h)
        · exact .inr ((subset_eval_iff hk v u).mp h) }

end Lattice

/-! ## Maximal `P`-Chains, Cyclic Stride Coordinates, and Exact Separator Classification -/

section Separators

def isHub {k : Nat} {lenX lenY : Fin k → Nat} : Code k lenX lenY → Prop
  | .bot | .base | .top => True
  | _ => False

def inGamma {k : Nat} {lenX lenY : Fin k → Nat} (u : Code k lenX lenY) : Prop :=
  ¬isHub u

def isXSide {k : Nat} {lenX lenY : Fin k → Nat} : Code k lenX lenY → Prop
  | .xPort _ | .xEdge _ => True
  | _ => False

def isYSide {k : Nat} {lenX lenY : Fin k → Nat} : Code k lenX lenY → Prop
  | .yEdge _ | .yPort _ => True
  | _ => False

private theorem codeLe_top {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (v : Code k lenX lenY) : codeLe hk v .top := by
  cases v <;> trivial

/-- Choice of X-shore branch for a maximal chain through `.base`. -/
inductive XChoice (k : Nat) (lenX : Fin k → Nat) where
  | noEdge (x : XPort k lenX) (h0 : lenX x.run = 0)
  | withEdge (a : XEdge k lenX) (hi : Bool)

def XChoice.port {k : Nat} {lenX : Fin k → Nat} : XChoice k lenX → XPort k lenX
  | .noEdge x _ => x
  | .withEdge a false => ⟨a.run, ⟨a.idx.1, by have := a.idx.isLt; omega⟩⟩
  | .withEdge a true => ⟨a.run, ⟨a.idx.1 + 1, by have := a.idx.isLt; omega⟩⟩

/-- Choice of Y-shore branch for a maximal chain through `.base`. -/
inductive YChoice (k : Nat) (lenY : Fin k → Nat) where
  | noEdge (y : YPort k lenY) (h0 : lenY y.run = 0)
  | withEdge (b : YEdge k lenY) (hi : Bool)

def YChoice.port {k : Nat} {lenY : Fin k → Nat} : YChoice k lenY → YPort k lenY
  | .noEdge y _ => y
  | .withEdge b false => ⟨b.run, ⟨b.idx.1, by have := b.idx.isLt; omega⟩⟩
  | .withEdge b true => ⟨b.run, ⟨b.idx.1 + 1, by have := b.idx.isLt; omega⟩⟩

def PChain {k : Nat} {lenX lenY : Fin k → Nat}
    (xc : XChoice k lenX) (yc : YChoice k lenY) : Code k lenX lenY → Prop
  | .bot => True
  | .xPort x => x = xc.port
  | .xEdge a => match xc with | .noEdge _ _ => False | .withEdge a' _ => a = a'
  | .base => True
  | .yEdge b => match yc with | .noEdge _ _ => False | .withEdge b' _ => b = b'
  | .yPort y => y = yc.port
  | .link _ => False
  | .top => True

private theorem xChoice_port_le_edge {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (a : XEdge k lenX) (hi : Bool) :
    codeLe hk (lenY := lenY) (.xPort (XChoice.withEdge a hi).port) (.xEdge a) := by
  cases hi
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inr rfl⟩

private theorem yChoice_edge_le_port {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (b : YEdge k lenY) (hi : Bool) :
    codeLe hk (lenX := lenX) (.yEdge b) (.yPort (YChoice.withEdge b hi).port) := by
  cases hi
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inr rfl⟩

theorem pChain_comp {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (xc : XChoice k lenX) (yc : YChoice k lenY) {u v : Code k lenX lenY}
    (hu : PChain xc yc u) (hv : PChain xc yc v) : codeComp hk u v := by
  cases u with
  | bot => exact .inl trivial
  | top => exact .inr (codeLe_top hk v)
  | link _ => exact False.elim hu
  | xPort x =>
    dsimp [PChain] at hu; subst hu
    cases v with
    | bot => exact .inr trivial
    | xPort x' => dsimp [PChain] at hv; subst hv; exact .inl rfl
    | xEdge a =>
      cases xc with
      | noEdge _ _ => exact False.elim hv
      | withEdge a' hi =>
        dsimp [PChain] at hv; subst hv
        exact .inl (xChoice_port_le_edge hk a hi)
    | base | yEdge _ | yPort _ | top => exact .inl trivial
    | link _ => exact False.elim hv
  | xEdge a =>
    cases xc with
    | noEdge _ _ => exact False.elim hu
    | withEdge a' hi =>
      dsimp [PChain] at hu; subst hu
      cases v with
      | bot => exact .inr trivial
      | xPort x' =>
        dsimp [PChain] at hv; subst hv
        exact .inr (xChoice_port_le_edge hk a hi)
      | xEdge a'' => dsimp [PChain] at hv; subst hv; exact .inl rfl
      | base | yEdge _ | yPort _ | top => exact .inl trivial
      | link _ => exact False.elim hv
  | base =>
    cases v with
    | bot | xPort _ | xEdge _ => exact .inr trivial
    | base | yEdge _ | yPort _ | top => exact .inl trivial
    | link _ => exact False.elim hv
  | yEdge b =>
    cases yc with
    | noEdge _ _ => exact False.elim hu
    | withEdge b' hi =>
      dsimp [PChain] at hu; subst hu
      cases v with
      | bot | xPort _ | xEdge _ | base => exact .inr trivial
      | yEdge b'' => dsimp [PChain] at hv; subst hv; exact .inl rfl
      | yPort y' =>
        dsimp [PChain] at hv; subst hv
        exact .inl (yChoice_edge_le_port hk b hi)
      | top => exact .inl trivial
      | link _ => exact False.elim hv
  | yPort y =>
    dsimp [PChain] at hu; subst hu
    cases v with
    | bot | xPort _ | xEdge _ | base => exact .inr trivial
    | yEdge b' =>
      cases yc with
      | noEdge _ _ => exact False.elim hv
      | withEdge b'' hi =>
        dsimp [PChain] at hv; subst hv
        exact .inr (yChoice_edge_le_port hk b' hi)
    | yPort y' => dsimp [PChain] at hv; subst hv; exact .inl rfl
    | top => exact .inl trivial
    | link _ => exact False.elim hv

theorem pChain_maximal {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (xc : XChoice k lenX) (yc : YChoice k lenY) {w : Code k lenX lenY}
    (h : ∀ u, PChain xc yc u → codeComp hk w u) : PChain xc yc w := by
  cases w with
  | bot | base | top => trivial
  | link e =>
    rcases h .base trivial with h1 | h2 <;> exact False.elim (by assumption)
  | xPort x =>
    rcases h (.xPort xc.port) rfl with h1 | h2
    · exact h1
    · exact h2.symm
  | xEdge a =>
    cases xc with
    | noEdge x h0 =>
      rcases h (.xPort x) rfl with h1 | h2
      · exact False.elim h1
      · dsimp [codeLe, XChoice.port] at h2
        have hlen : lenX a.run = 0 := (congrArg lenX h2.1).trans h0
        have hailt := a.idx.isLt
        omega
    | withEdge a' hi =>
      rcases h (.xEdge a') rfl with h1 | h2
      · exact h1
      · exact h2.symm
  | yEdge b =>
    cases yc with
    | noEdge y h0 =>
      rcases h (.yPort y) rfl with h1 | h2
      · dsimp [codeLe, YChoice.port] at h1
        have hlen : lenY b.run = 0 := (congrArg lenY h1.1).trans h0
        have hbilt := b.idx.isLt
        omega
      · exact False.elim h2
    | withEdge b' hi =>
      rcases h (.yEdge b') rfl with h1 | h2
      · exact h1
      · exact h2.symm
  | yPort y =>
    rcases h (.yPort yc.port) rfl with h1 | h2
    · exact h1
    · exact h2.symm

def choiceOfXPort {k : Nat} {lenX : Fin k → Nat} (x : XPort k lenX) : XChoice k lenX :=
  if h0 : lenX x.run = 0 then
    .noEdge x h0
  else if hlt : x.idx.1 < lenX x.run then
    .withEdge ⟨x.run, ⟨x.idx.1, hlt⟩⟩ false
  else
    .withEdge ⟨x.run, ⟨lenX x.run - 1, by omega⟩⟩ true

private theorem choiceOfXPort_port {k : Nat} {lenX : Fin k → Nat} (x : XPort k lenX) :
    (choiceOfXPort x).port = x := by
  dsimp [choiceOfXPort]
  split
  · rfl
  · split
    · exact (xport_eq_iff _ _).mpr ⟨rfl, rfl⟩
    · next h0 hlt =>
      have hxtop : x.idx.1 = lenX x.run := by have := x.idx.isLt; omega
      exact (xport_eq_iff _ _).mpr ⟨rfl, by dsimp [XChoice.port]; omega⟩

def choiceOfYPort {k : Nat} {lenY : Fin k → Nat} (y : YPort k lenY) : YChoice k lenY :=
  if h0 : lenY y.run = 0 then
    .noEdge y h0
  else if hlt : y.idx.1 < lenY y.run then
    .withEdge ⟨y.run, ⟨y.idx.1, hlt⟩⟩ false
  else
    .withEdge ⟨y.run, ⟨lenY y.run - 1, by omega⟩⟩ true

private theorem choiceOfYPort_port {k : Nat} {lenY : Fin k → Nat} (y : YPort k lenY) :
    (choiceOfYPort y).port = y := by
  dsimp [choiceOfYPort]
  split
  · rfl
  · split
    · exact (yport_eq_iff _ _).mpr ⟨rfl, rfl⟩
    · next h0 hlt =>
      have hytop : y.idx.1 = lenY y.run := by have := y.idx.isLt; omega
      exact (yport_eq_iff _ _).mpr ⟨rfl, by dsimp [YChoice.port]; omega⟩

def pickXChoice {k : Nat} {lenX lenY : Fin k → Nat} :
    Code k lenX lenY → Fin k → XChoice k lenX
  | .xPort x, _ => choiceOfXPort x
  | .xEdge a, _ => .withEdge a false
  | _, d => choiceOfXPort ⟨d, ⟨0, Nat.zero_lt_succ _⟩⟩

def pickYChoice {k : Nat} {lenX lenY : Fin k → Nat} :
    Code k lenX lenY → Fin k → YChoice k lenY
  | .yPort y, _ => choiceOfYPort y
  | .yEdge b, _ => .withEdge b false
  | _, d => choiceOfYPort ⟨d, ⟨0, Nat.zero_lt_succ _⟩⟩

private theorem mem_pChain_pickX {k : Nat} {lenX lenY : Fin k → Nat}
    {wX : Code k lenX lenY} (hX : isXSide wX) (d : Fin k) (yc : YChoice k lenY) :
    PChain (pickXChoice wX d) yc wX := by
  cases wX with
  | xPort x => exact (choiceOfXPort_port x).symm
  | xEdge _ => rfl
  | _ => exact False.elim hX

private theorem mem_pChain_pickY {k : Nat} {lenX lenY : Fin k → Nat}
    {wY : Code k lenX lenY} (hY : isYSide wY) (xc : XChoice k lenX) (d : Fin k) :
    PChain xc (pickYChoice wY d) wY := by
  cases wY with
  | yPort y => exact (choiceOfYPort_port y).symm
  | yEdge _ => rfl
  | _ => exact False.elim hY

/-- Strong `P`-chain cut certificate on `Code`: a `Cut` separating `s` and `t` whose
separator `left ∩ right` lies inside a maximal chain `PChain xc yc \ {s, t}`. -/
def HasPChainCut {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (s t : Code k lenX lenY) : Prop :=
  ∃ (xc : XChoice k lenX) (yc : YChoice k lenY)
    (c : Cut (codeEdge hk) (codeComp hk) s t),
    ∀ u, c.left u → c.right u → PChain xc yc u ∧ u ≠ s ∧ u ≠ t

theorem hasPChainCut_symm {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {s t : Code k lenX lenY} (h : HasPChainCut hk s t) :
    HasPChainCut hk t s := by
  obtain ⟨xc, yc, c, hc⟩ := h
  exact ⟨xc, yc, c.symm (@codeEdge_symm k hk lenX lenY), fun u rt lt =>
    let ⟨hpq, hns, hnt⟩ := hc u lt rt
    ⟨hpq, hnt, hns⟩⟩

private theorem link_hasPChainCut {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (s : Code k lenX lenY) (e : Link k) (hinc : ¬codeComp hk s (.link e)) :
    HasPChainCut hk s (.link e) := by
  let x := linkX hk lenX e
  let y := linkY lenY e
  let xc := choiceOfXPort x
  let yc := choiceOfYPort y
  have hns_link : s ≠ .link e := fun h => hinc (.inl (by subst h; rfl))
  have hns_x : s ≠ .xPort x := fun h => hinc (.inl (by subst h; rfl))
  have hns_y : s ≠ .yPort y := fun h => hinc (.inr (by subst h; rfl))
  let R (u : Code k lenX lenY) : Prop := u = .link e ∨ u = .xPort x ∨ u = .yPort y
  have memChain : ∀ u, u ≠ .link e → R u → PChain xc yc u ∧ u ≠ s ∧ u ≠ .link e := by
    intro u lu ru
    rcases ru with rfl | rfl | rfl
    · exact False.elim (lu rfl)
    · exact ⟨(choiceOfXPort_port x).symm, hns_x.symm, by nofun⟩
    · exact ⟨(choiceOfYPort_port y).symm, hns_y.symm, by nofun⟩
  refine ⟨xc, yc,
    { left := fun u => u ≠ .link e
      right := R
      start := ⟨hns_link, by rintro (h | h | h) <;> contradiction⟩
      finish := ⟨.inl rfl, fun h => h rfl⟩
      cover := fun a b hab => by
        by_cases ha : a = .link e
        · subst ha
          refine .inr ⟨.inl rfl, ?_⟩
          rcases hab with hc | hc
          · cases b <;> try exact False.elim hc
            dsimp [codeCover] at hc; subst hc; exact .inr (.inr rfl)
          · cases b <;> try exact False.elim hc
            dsimp [codeCover] at hc; subst hc; exact .inr (.inl rfl)
        · by_cases hb : b = .link e
          · subst hb
            refine .inr ⟨?_, .inl rfl⟩
            rcases hab with hc | hc
            · cases a <;> try exact False.elim hc
              dsimp [codeCover] at hc; subst hc; exact .inr (.inl rfl)
            · cases a <;> try exact False.elim hc
              dsimp [codeCover] at hc; subst hc; exact .inr (.inr rfl)
          · exact .inl ⟨ha, hb⟩
      chain := fun a b la ra lb rb =>
        pChain_comp hk xc yc (memChain a la ra).1 (memChain b lb rb).1
    }, memChain⟩

private theorem div_mod_unique {M a1 a2 r1 r2 : Nat}
    (hr1 : r1 < M) (hr2 : r2 < M) (heq : M * a1 + r1 = M * a2 + r2) :
    a1 = a2 ∧ r1 = r2 := by
  rcases Nat.lt_trichotomy a1 a2 with hlt | rfl | hgt
  · have hle : M * (a1 + 1) ≤ M * a2 := Nat.mul_le_mul_left M hlt
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  · exact ⟨rfl, by omega⟩
  · have hle : M * (a2 + 1) ≤ M * a1 := Nat.mul_le_mul_left M hgt
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega

private theorem band_lt_band {M a1 a2 r1 : Nat} (r2 : Nat)
    (hr1 : r1 < M) (hlt : a1 < a2) :
    M * a1 + r1 < M * a2 + r2 := by
  have hle : M * (a1 + 1) ≤ M * a2 := Nat.mul_le_mul_left M hlt
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

private theorem le_of_band_lt {M a1 a2 r1 r2 : Nat}
    (hr2 : r2 < M) (hlt : M * a1 + r1 < M * a2 + r2) :
    a1 ≤ a2 := by
  by_cases hle : a1 ≤ a2
  · exact hle
  · have hgt : a2 < a1 := by omega
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (band_lt_band r1 hr2 hgt)) hlt)

def stride {k : Nat} (lenX lenY : Fin k → Nat) : Nat :=
  sumFin lenX + sumFin lenY + 2

private theorem lenX_lt_stride {k : Nat} (lenX lenY : Fin k → Nat) (i : Fin k) :
    lenX i + 2 ≤ stride lenX lenY := by
  have h := le_sumFin lenX i
  dsimp [stride]; omega

private theorem lenY_lt_stride {k : Nat} (lenX lenY : Fin k → Nat) (i : Fin k) :
    lenY i + 2 ≤ stride lenX lenY := by
  have h := le_sumFin lenY i
  dsimp [stride]; omega

def gammaRun {k : Nat} {lenX lenY : Fin k → Nat} : Code k lenX lenY → Fin k → Fin k
  | .xPort x, _ => x.run
  | .xEdge a, _ => a.run
  | .yPort y, _ => y.run
  | .yEdge b, _ => b.run
  | .link e, _ => e.run
  | _, d => d

def localOffset {k : Nat} {lenX lenY : Fin k → Nat} (u : Code k lenX lenY) : Nat :=
  let H := stride lenX lenY
  match u with
  | .xPort x => 2 * x.idx.1
  | .xEdge a => 2 * a.idx.1 + 1
  | .link ⟨i, false⟩ => 2 * lenX i + 1
  | .yPort y => 2 * H + 2 * y.idx.1
  | .yEdge b => 2 * H + 2 * b.idx.1 + 1
  | .link ⟨i, true⟩ => 2 * H + 2 * lenY i + 1
  | .bot | .base | .top => 0

def theta {k : Nat} {lenX lenY : Fin k → Nat} (u : Code k lenX lenY) : Nat :=
  let H := stride lenX lenY
  match u with
  | .bot | .base | .top => 4 * H * k
  | .xPort x => 4 * H * x.run.val + localOffset u
  | .xEdge a => 4 * H * a.run.val + localOffset u
  | .yPort y => 4 * H * y.run.val + localOffset u
  | .yEdge b => 4 * H * b.run.val + localOffset u
  | .link e => 4 * H * e.run.val + localOffset u

private theorem theta_eq_band {k : Nat} {lenX lenY : Fin k → Nat}
    {w : Code k lenX lenY} (hw : inGamma w) (d : Fin k) :
    theta w = (4 * stride lenX lenY) * (gammaRun w d).val + localOffset w := by
  cases w <;> first | exact False.elim (hw trivial) | rfl

private theorem localOffset_bounds {k : Nat} {lenX lenY : Fin k → Nat}
    {w : Code k lenX lenY} (hw : inGamma w) (d : Fin k) :
    let H := stride lenX lenY
    let r := gammaRun w d
    localOffset w ≤ 2 * lenX r + 1 ∨
      (2 * H ≤ localOffset w ∧ localOffset w ≤ 2 * H + 2 * lenY r + 1) := by
  cases w with
  | bot | base | top => exact False.elim (hw trivial)
  | xPort x => have := x.idx.isLt; dsimp [gammaRun, localOffset]; left; omega
  | xEdge a => have := a.idx.isLt; dsimp [gammaRun, localOffset]; left; omega
  | yPort y => have := y.idx.isLt; dsimp [gammaRun, localOffset]; right; omega
  | yEdge b => have := b.idx.isLt; dsimp [gammaRun, localOffset]; right; omega
  | link e =>
    rcases e with ⟨er, eb⟩
    cases eb
    · dsimp [gammaRun, localOffset]; left; omega
    · dsimp [gammaRun, localOffset]; right; omega

private theorem localOffset_lt {k : Nat} {lenX lenY : Fin k → Nat}
    {w : Code k lenX lenY} (hw : inGamma w) (d : Fin k) :
    localOffset w < 4 * stride lenX lenY := by
  have hb := localOffset_bounds hw d
  have hx := lenX_lt_stride lenX lenY (gammaRun w d)
  have hy := lenY_lt_stride lenX lenY (gammaRun w d)
  dsimp only at hb
  omega

private theorem theta_inj_gamma {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (hu : inGamma u) (hv : inGamma v) (h : theta u = theta v) :
    u = v := by
  let d : Fin k := ⟨0, by omega⟩
  rw [theta_eq_band hu d, theta_eq_band hv d] at h
  obtain ⟨hrun_val, hoff⟩ := div_mod_unique (localOffset_lt hu d) (localOffset_lt hv d) h
  have hrun : gammaRun u d = gammaRun v d := Fin.ext hrun_val
  have hx := lenX_lt_stride lenX lenY (gammaRun u d)
  have hy := lenY_lt_stride lenX lenY (gammaRun u d)
  cases u with
  | bot | base | top => exact False.elim (hu trivial)
  | xPort xu =>
    cases v with
    | bot | base | top => exact False.elim (hv trivial)
    | xPort xv =>
      dsimp [gammaRun, localOffset] at hrun hoff
      exact congrArg Code.xPort ((xport_eq_iff xu xv).mpr ⟨hrun, by omega⟩)
    | xEdge av => dsimp [localOffset] at hoff; omega
    | yPort yv => have := xu.idx.isLt; dsimp [gammaRun, localOffset] at hx hoff; omega
    | yEdge bv => have := xu.idx.isLt; dsimp [gammaRun, localOffset] at hx hoff; omega
    | link ev =>
      rcases ev with ⟨rv, bv⟩
      cases bv <;> (have := xu.idx.isLt; dsimp [gammaRun, localOffset] at hx hoff; omega)
  | xEdge au =>
    cases v with
    | bot | base | top => exact False.elim (hv trivial)
    | xPort xv => dsimp [localOffset] at hoff; omega
    | xEdge av =>
      dsimp [gammaRun, localOffset] at hrun hoff
      exact congrArg Code.xEdge ((xedge_eq_iff au av).mpr ⟨hrun, by omega⟩)
    | yPort yv => have := au.idx.isLt; dsimp [gammaRun, localOffset] at hx hoff; omega
    | yEdge bv => have := au.idx.isLt; dsimp [gammaRun, localOffset] at hx hoff; omega
    | link ev =>
      rcases ev with ⟨rv, bv⟩
      cases bv
      · have := au.idx.isLt; dsimp [gammaRun, localOffset] at hrun hoff; subst hrun; omega
      · have := au.idx.isLt; dsimp [gammaRun, localOffset] at hx hoff; omega
  | yPort yu =>
    cases v with
    | bot | base | top => exact False.elim (hv trivial)
    | xPort xv =>
      have := xv.idx.isLt
      have hxv := lenX_lt_stride lenX lenY xv.run
      dsimp [localOffset] at hoff; omega
    | xEdge av =>
      have := av.idx.isLt
      have hav := lenX_lt_stride lenX lenY av.run
      dsimp [localOffset] at hoff; omega
    | yPort yv =>
      dsimp [gammaRun, localOffset] at hrun hoff
      exact congrArg Code.yPort ((yport_eq_iff yu yv).mpr ⟨hrun, by omega⟩)
    | yEdge bv => dsimp [localOffset] at hoff; omega
    | link ev =>
      rcases ev with ⟨rv, bv⟩
      cases bv
      · have hrv := lenX_lt_stride lenX lenY rv
        dsimp [localOffset] at hoff; omega
      · dsimp [localOffset] at hoff; omega
  | yEdge bu =>
    cases v with
    | bot | base | top => exact False.elim (hv trivial)
    | xPort xv =>
      have := xv.idx.isLt
      have hxv := lenX_lt_stride lenX lenY xv.run
      dsimp [localOffset] at hoff; omega
    | xEdge av =>
      have := av.idx.isLt
      have hav := lenX_lt_stride lenX lenY av.run
      dsimp [localOffset] at hoff; omega
    | yPort yv => dsimp [localOffset] at hoff; omega
    | yEdge bv =>
      dsimp [gammaRun, localOffset] at hrun hoff
      exact congrArg Code.yEdge ((yedge_eq_iff bu bv).mpr ⟨hrun, by omega⟩)
    | link ev =>
      rcases ev with ⟨rv, bv⟩
      cases bv
      · have hrv := lenX_lt_stride lenX lenY rv
        dsimp [localOffset] at hoff; omega
      · have := bu.idx.isLt; dsimp [gammaRun, localOffset] at hrun hoff; subst hrun; omega
  | link eu =>
    rcases eu with ⟨ru, bu⟩
    cases bu
    · cases v with
      | bot | base | top => exact False.elim (hv trivial)
      | xPort xv => dsimp [localOffset] at hoff; omega
      | xEdge av => have := av.idx.isLt; dsimp [gammaRun, localOffset] at hrun hoff; subst hrun; omega
      | yPort yv => dsimp [gammaRun, localOffset] at hx hoff; omega
      | yEdge bv => dsimp [gammaRun, localOffset] at hx hoff; omega
      | link ev =>
        rcases ev with ⟨rv, bv⟩
        cases bv
        · dsimp [gammaRun] at hrun; subst hrun; rfl
        · dsimp [gammaRun, localOffset] at hx hoff; omega
    · cases v with
      | bot | base | top => exact False.elim (hv trivial)
      | xPort xv =>
        have := xv.idx.isLt
        have hxv := lenX_lt_stride lenX lenY xv.run
        dsimp [localOffset] at hoff; omega
      | xEdge av =>
        have := av.idx.isLt
        have hav := lenX_lt_stride lenX lenY av.run
        dsimp [localOffset] at hoff; omega
      | yPort yv => dsimp [localOffset] at hoff; omega
      | yEdge bv => have := bv.idx.isLt; dsimp [gammaRun, localOffset] at hrun hoff; subst hrun; omega
      | link ev =>
        rcases ev with ⟨rv, bv⟩
        cases bv
        · have hrv := lenX_lt_stride lenX lenY rv
          dsimp [localOffset] at hoff; omega
        · dsimp [gammaRun] at hrun; subst hrun; rfl

private theorem gamma_cover_step {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (hu : inGamma u) (hv : inGamma v)
    (hc : codeCover hk u v) :
    (∀ w : Code k lenX lenY, inGamma w →
      ¬(min (theta u) (theta v) < theta w ∧ theta w < max (theta u) (theta v))) ∨
    (∀ w : Code k lenX lenY, inGamma w →
      min (theta u) (theta v) ≤ theta w ∧ theta w ≤ max (theta u) (theta v)) := by
  let d : Fin k := ⟨0, by omega⟩
  let H := stride lenX lenY
  cases u with
  | bot | base | top => exact False.elim (hu trivial)
  | xEdge _ | yPort _ =>
    cases v <;> first | exact False.elim (hv trivial) | exact False.elim hc
  | xPort x =>
    cases v with
    | bot | base | top => exact False.elim (hv trivial)
    | xPort _ | yEdge _ | yPort _ => exact False.elim hc
    | xEdge a =>
      dsimp [codeCover] at hc
      rcases hc with ⟨hrun, hi0 | hi1⟩
      · refine .inl fun w _ => ?_
        generalize theta w = tw
        dsimp [theta, localOffset]
        rw [congrArg Fin.val hrun]
        generalize 4 * stride lenX lenY * x.run.val = Bx
        generalize 4 * stride lenX lenY * a.run.val = Ba
        omega
      · refine .inl fun w _ => ?_
        generalize theta w = tw
        dsimp [theta, localOffset]
        rw [congrArg Fin.val hrun]
        generalize 4 * stride lenX lenY * x.run.val = Bx
        generalize 4 * stride lenX lenY * a.run.val = Ba
        omega
    | link e =>
      dsimp [codeCover] at hc; subst hc
      rcases e with ⟨i, eb⟩
      cases eb
      · refine .inl fun w _ => ?_
        dsimp [linkX, theta, localOffset]
        generalize 4 * stride lenX lenY * i.val = B
        generalize theta w = tw
        omega
      · have hilt := i.isLt
        by_cases hwrap : i.val + 1 = k
        · right
          intro w hw
          have hnext : (nextRun hk i).val = 0 := by
            simp only [nextRun, val_cycNext]
            rw [if_neg (by omega)]
          have htu : theta (.xPort (lenY := lenY) (linkX hk lenX ⟨i, true⟩)) = 0 := by
            dsimp [linkX, theta, localOffset]
            rw [hnext]; omega
          have htv : theta (.link (lenX := lenX) (lenY := lenY) ⟨i, true⟩) =
              (4 * stride lenX lenY) * i.val + (2 * stride lenX lenY + 2 * lenY i + 1) := rfl
          rw [htu, htv]
          refine ⟨by omega, ?_⟩
          rw [theta_eq_band hw d, Nat.max_eq_right (Nat.zero_le _)]
          by_cases hrw_top : (gammaRun w d).val = i.val
          · have hrw_eq : gammaRun w d = i := Fin.ext hrw_top
            have hb := localOffset_bounds hw d
            rw [hrw_eq] at hb
            have hx := lenX_lt_stride lenX lenY i
            rw [hrw_top]
            generalize (4 * stride lenX lenY) * i.val = B
            omega
          · have hrw_lt_i : (gammaRun w d).val < i.val := by
              have := (gammaRun w d).isLt; omega
            exact Nat.le_of_lt (band_lt_band (2 * stride lenX lenY + 2 * lenY i + 1)
              (localOffset_lt hw d) hrw_lt_i)
        · left
          intro w hw
          have hnext : (nextRun hk i).val = i.val + 1 := by
            simp only [nextRun, val_cycNext]
            rw [if_pos (by omega)]
          have htu : theta (.xPort (lenY := lenY) (linkX hk lenX ⟨i, true⟩)) =
              (4 * stride lenX lenY) * (i.val + 1) + 0 := by
            dsimp [linkX, theta, localOffset]
            rw [hnext]
          have htv : theta (.link (lenX := lenX) (lenY := lenY) ⟨i, true⟩) =
              (4 * stride lenX lenY) * i.val + (2 * stride lenX lenY + 2 * lenY i + 1) := rfl
          rw [htu, htv, theta_eq_band hw d]
          have hy := lenY_lt_stride lenX lenY i
          have hiv_lt : (4 * stride lenX lenY) * i.val + (2 * stride lenX lenY + 2 * lenY i + 1) <
              (4 * stride lenX lenY) * (i.val + 1) + 0 :=
            band_lt_band 0 (by omega) (Nat.lt_succ_self i.val)
          rintro ⟨hmin, hmax⟩
          have h1 : (4 * stride lenX lenY) * i.val + (2 * stride lenX lenY + 2 * lenY i + 1) <
              (4 * stride lenX lenY) * (gammaRun w d).val + localOffset w := by omega
          have h2 : (4 * stride lenX lenY) * (gammaRun w d).val + localOffset w <
              (4 * stride lenX lenY) * (i.val + 1) + 0 := by omega
          have hge_i : i.val ≤ (gammaRun w d).val := le_of_band_lt (localOffset_lt hw d) h1
          have hle_i : (gammaRun w d).val ≤ i.val := by
            by_cases hle : (gammaRun w d).val ≤ i.val
            · exact hle
            · have hgt : i.val + 1 ≤ (gammaRun w d).val := by omega
              have hmul : (4 * stride lenX lenY) * (i.val + 1) ≤
                  (4 * stride lenX lenY) * (gammaRun w d).val :=
                Nat.mul_le_mul_left _ hgt
              omega
          have hrw_val : (gammaRun w d).val = i.val := by omega
          have hrw_eq : gammaRun w d = i := Fin.ext hrw_val
          have hb := localOffset_bounds hw d
          dsimp only at hb
          rw [hrw_eq] at hb
          have hx := lenX_lt_stride lenX lenY i
          rw [hrw_val] at h1
          generalize (4 * stride lenX lenY) * i.val = B at h1
          omega
  | yEdge b =>
    cases v with
    | bot | base | top => exact False.elim (hv trivial)
    | xPort _ | xEdge _ | yEdge _ | link _ => exact False.elim hc
    | yPort y =>
      dsimp [codeCover] at hc
      rcases hc with ⟨hrun, hi0 | hi1⟩
      · refine .inl fun w _ => ?_
        generalize theta w = tw
        dsimp [theta, localOffset]
        rw [congrArg Fin.val hrun]
        generalize 4 * stride lenX lenY * y.run.val = By
        generalize 4 * stride lenX lenY * b.run.val = Bb
        omega
      · refine .inl fun w _ => ?_
        generalize theta w = tw
        dsimp [theta, localOffset]
        rw [congrArg Fin.val hrun]
        generalize 4 * stride lenX lenY * y.run.val = By
        generalize 4 * stride lenX lenY * b.run.val = Bb
        omega
  | link e =>
    cases v with
    | bot | base | top => exact False.elim (hv trivial)
    | xPort _ | xEdge _ | yEdge _ | link _ => exact False.elim hc
    | yPort y =>
      dsimp [codeCover] at hc; subst hc
      rcases e with ⟨i, eb⟩
      cases eb
      · left
        intro w hw
        have htu : theta (.link (lenX := lenX) (lenY := lenY) ⟨i, false⟩) =
            (4 * stride lenX lenY) * i.val + (2 * lenX i + 1) := rfl
        have htv : theta (.yPort (lenX := lenX) (linkY lenY ⟨i, false⟩)) =
            (4 * stride lenX lenY) * i.val + 2 * stride lenX lenY := by
          dsimp [linkY, theta, localOffset]
        rw [htu, htv, theta_eq_band hw d]
        have hx := lenX_lt_stride lenX lenY i
        have hy := lenY_lt_stride lenX lenY i
        rintro ⟨hmin, hmax⟩
        have h1 : (4 * stride lenX lenY) * i.val + (2 * lenX i + 1) <
            (4 * stride lenX lenY) * (gammaRun w d).val + localOffset w := by
          generalize (4 * stride lenX lenY) * i.val = B at *; omega
        have h2 : (4 * stride lenX lenY) * (gammaRun w d).val + localOffset w <
            (4 * stride lenX lenY) * i.val + 2 * stride lenX lenY := by
          generalize (4 * stride lenX lenY) * i.val = B at *; omega
        have hge_i : i.val ≤ (gammaRun w d).val := le_of_band_lt (localOffset_lt hw d) h1
        have hle_i : (gammaRun w d).val ≤ i.val := le_of_band_lt (by omega) h2
        have hrw_val : (gammaRun w d).val = i.val := by omega
        have hrw_eq : gammaRun w d = i := Fin.ext hrw_val
        have hb := localOffset_bounds hw d
        dsimp only at hb
        rw [hrw_eq] at hb
        rw [hrw_val] at h1 h2
        generalize (4 * stride lenX lenY) * i.val = B at h1 h2
        omega
      · refine .inl fun w _ => ?_
        dsimp [linkY, theta, localOffset]
        generalize 4 * stride lenX lenY * i.val = B
        generalize theta w = tw
        omega

private theorem gamma_edge_step {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (hu : inGamma u) (hv : inGamma v)
    (he : codeEdge hk u v) :
    (∀ w : Code k lenX lenY, inGamma w →
      ¬(min (theta u) (theta v) < theta w ∧ theta w < max (theta u) (theta v))) ∨
    (∀ w : Code k lenX lenY, inGamma w →
      min (theta u) (theta v) ≤ theta w ∧ theta w ≤ max (theta u) (theta v)) := by
  rcases he with hc | hc
  · exact gamma_cover_step hk hu hv hc
  · have h := gamma_cover_step hk hv hu hc
    rw [Nat.min_comm (theta v) (theta u), Nat.max_comm (theta v) (theta u)] at h
    exact h

private theorem arc_hasPChainCut {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {s t wX wY : Code k lenX lenY}
    (hs : inGamma s) (ht : inGamma t)
    (hX : isXSide wX) (hY : isYSide wY)
    (hsep :
      let t1 := min (theta wX) (theta wY)
      let t2 := max (theta wX) (theta wY)
      ((t1 < theta s ∧ theta s < t2) ∧ (theta t < t1 ∨ t2 < theta t)) ∨
      ((theta s < t1 ∨ t2 < theta s) ∧ (t1 < theta t ∧ theta t < t2))) :
    HasPChainCut hk s t := by
  let z0 : Fin k := ⟨0, by omega⟩
  have hwX_gamma : inGamma wX := by cases wX <;> first | exact False.elim hX | exact fun h => False.elim h
  have hwY_gamma : inGamma wY := by cases wY <;> first | exact False.elim hY | exact fun h => False.elim h
  have half : ∀ {s' t' : Code k lenX lenY}, inGamma s' → inGamma t' →
      min (theta wX) (theta wY) < theta s' → theta s' < max (theta wX) (theta wY) →
      (theta t' < min (theta wX) (theta wY) ∨ max (theta wX) (theta wY) < theta t') →
      HasPChainCut hk s' t' := by
    intro s' t' hs' ht' hs1 hs2 ht_out
    let t1 := min (theta wX) (theta wY)
    let t2 := max (theta wX) (theta wY)
    have ht12 : t1 < t2 := by omega
    let xc := pickXChoice wX z0
    let yc := pickYChoice wY z0
    let L (u : Code k lenX lenY) : Prop := isHub u ∨ (t1 ≤ theta u ∧ theta u ≤ t2)
    let R (u : Code k lenX lenY) : Prop := isHub u ∨ (theta u ≤ t1 ∨ t2 ≤ theta u)
    have memChain : ∀ u, L u → R u → PChain xc yc u ∧ u ≠ s' ∧ u ≠ t' := by
      intro u lu ru
      by_cases hhub : isHub u
      · refine ⟨?_, fun heq => hs' (heq ▸ hhub), fun heq => ht' (heq ▸ hhub)⟩
        cases u <;> first | exact False.elim hhub | trivial
      · have hug : inGamma u := hhub
        have hlu : t1 ≤ theta u ∧ theta u ≤ t2 := lu.resolve_left hhub
        have hru : theta u ≤ t1 ∨ t2 ≤ theta u := ru.resolve_left hhub
        have hteq : theta u = theta wX ∨ theta u = theta wY := by
          dsimp [t1, t2] at hlu hru ht12; omega
        have hueq : u = wX ∨ u = wY := by
          rcases hteq with h1 | h2
          · exact .inl (theta_inj_gamma hk hug hwX_gamma h1)
          · exact .inr (theta_inj_gamma hk hug hwY_gamma h2)
        rcases hueq with rfl | rfl
        · refine ⟨mem_pChain_pickX hX z0 yc, ?_, ?_⟩ <;> (intro h; subst h; omega)
        · refine ⟨mem_pChain_pickY hY xc z0, ?_, ?_⟩ <;> (intro h; subst h; omega)
    refine ⟨xc, yc,
      { left := L
        right := R
        start := ⟨.inr ⟨by omega, by omega⟩, fun hr => by
          rcases hr with hh | _
          · exact hs' hh
          · omega⟩
        finish := ⟨.inr (by omega), fun hl => by
          rcases hl with hh | _
          · exact ht' hh
          · omega⟩
        cover := fun a b hab => by
          by_cases ha : isHub a
          · by_cases hb : isHub b
            · exact .inl ⟨.inl ha, .inl hb⟩
            · by_cases hbin : t1 ≤ theta b ∧ theta b ≤ t2
              · exact .inl ⟨.inl ha, .inr hbin⟩
              · exact .inr ⟨.inl ha, .inr (by omega)⟩
          · by_cases hb : isHub b
            · by_cases hain : t1 ≤ theta a ∧ theta a ≤ t2
              · exact .inl ⟨.inr hain, .inl hb⟩
              · exact .inr ⟨.inr (by omega), .inl hb⟩
            · rcases gamma_edge_step hk ha hb hab with hnw | hwr
              · have h1 := hnw wX hwX_gamma
                have h2 := hnw wY hwY_gamma
                by_cases hain : t1 ≤ theta a ∧ theta a ≤ t2
                · by_cases hbin : t1 ≤ theta b ∧ theta b ≤ t2
                  · exact .inl ⟨.inr hain, .inr hbin⟩
                  · refine .inr ⟨.inr ?_, .inr (by omega)⟩
                    dsimp [t1, t2] at hain hbin ht12 ⊢; omega
                · refine .inr ⟨.inr (by omega), .inr ?_⟩
                  dsimp [t1, t2] at hain ht12 ⊢; omega
              · have h1 := hwr wX hwX_gamma
                have h2 := hwr wY hwY_gamma
                refine .inr ⟨.inr ?_, .inr ?_⟩ <;>
                  (dsimp [t1, t2] at ht12 ⊢; omega)
        chain := fun a b la ra lb rb =>
          pChain_comp hk xc yc (memChain a la ra).1 (memChain b lb rb).1
      }, memChain⟩
  rcases hsep with ⟨⟨hs1, hs2⟩, ht_out⟩ | ⟨hs_out, ⟨ht1, ht2⟩⟩
  · exact half hs ht hs1 hs2 ht_out
  · exact hasPChainCut_symm (half ht hs ht1 ht2 hs_out)

private theorem xSide_offset_bounds {k : Nat} {lenX lenY : Fin k → Nat}
    {u : Code k lenX lenY} (hu : isXSide u) (d : Fin k) :
    localOffset u ≤ 2 * lenX (gammaRun u d) ∧ localOffset u < 2 * stride lenX lenY := by
  cases u with
  | xPort x =>
    have hx := lenX_lt_stride lenX lenY x.run
    have := x.idx.isLt
    dsimp [gammaRun, localOffset]; omega
  | xEdge a =>
    have hx := lenX_lt_stride lenX lenY a.run
    have := a.idx.isLt
    dsimp [gammaRun, localOffset]; omega
  | _ => exact False.elim hu

private theorem ySide_offset_bounds {k : Nat} {lenX lenY : Fin k → Nat}
    {u : Code k lenX lenY} (hu : isYSide u) (d : Fin k) :
    2 * stride lenX lenY ≤ localOffset u ∧
      localOffset u ≤ 2 * stride lenX lenY + 2 * lenY (gammaRun u d) ∧
      localOffset u < 4 * stride lenX lenY := by
  cases u with
  | yPort y =>
    have hy := lenY_lt_stride lenX lenY y.run
    have := y.idx.isLt
    dsimp [gammaRun, localOffset]; omega
  | yEdge b =>
    have hy := lenY_lt_stride lenX lenY b.run
    have := b.idx.isLt
    dsimp [gammaRun, localOffset]; omega
  | _ => exact False.elim hu

/-- Master sufficiency theorem: whenever there are at least 3 distinct X-side elements and
at least 3 distinct Y-side elements, EVERY incomparable pair has a maximal `P`-chain `Cut`. -/
theorem hasPChainCut_of_three_sides {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (hX3 : ∃ u1 u2 u3 : Code k lenX lenY,
      isXSide u1 ∧ isXSide u2 ∧ isXSide u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3)
    (hY3 : ∃ v1 v2 v3 : Code k lenX lenY,
      isYSide v1 ∧ isYSide v2 ∧ isYSide v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3)
    {s t : Code k lenX lenY} (hinc : ¬codeComp hk s t) :
    HasPChainCut hk s t := by
  let z0 : Fin k := ⟨0, by omega⟩
  cases hs_case : s with
  | bot => exact False.elim (hinc (.inl (hs_case ▸ trivial)))
  | top => exact False.elim (hinc (.inr (hs_case ▸ codeLe_top hk t)))
  | link e =>
    exact hasPChainCut_symm (link_hasPChainCut hk t e (fun hc =>
      hinc (hs_case ▸ codeComp_symm hc)))
  | base =>
    cases ht_case : t with
    | link e => exact link_hasPChainCut hk .base e (hs_case ▸ ht_case ▸ hinc)
    | bot | xPort _ | xEdge _ =>
      exact False.elim (hinc (.inr (by rw [hs_case, ht_case]; trivial)))
    | base | yEdge _ | yPort _ | top =>
      exact False.elim (hinc (.inl (by rw [hs_case, ht_case]; trivial)))
  | xPort _ | xEdge _ =>
    rw [← hs_case]
    have hsX : isXSide s := by rw [hs_case]; trivial
    cases ht_case : t with
    | bot => exact False.elim (hinc (.inr (ht_case ▸ trivial)))
    | link e => exact link_hasPChainCut hk s e (ht_case ▸ hinc)
    | base | yEdge _ | yPort _ | top =>
      exact False.elim (hinc (.inl (by rw [hs_case, ht_case]; trivial)))
    | xPort _ | xEdge _ =>
      rw [← ht_case]
      have htX : isXSide t := by rw [ht_case]; trivial
      have halfXX : ∀ {a b : Code k lenX lenY}, isXSide a → isXSide b →
          ¬codeComp hk a b → theta a < theta b → HasPChainCut hk a b := by
        intro a b haX hbX hab hlt
        have hag : inGamma a := by cases a <;> first | exact False.elim haX | exact fun h => False.elim h
        have hbg : inGamma b := by cases b <;> first | exact False.elim hbX | exact fun h => False.elim h
        let ia := gammaRun a z0
        let ib := gammaRun b z0
        have ha_band := theta_eq_band hag z0
        have hb_band := theta_eq_band hbg z0
        have ha_off := xSide_offset_bounds haX z0
        have hb_off := xSide_offset_bounds hbX z0
        have hiab : ia.val ≤ ib.val := by
          apply le_of_band_lt (localOffset_lt hbg z0)
          dsimp [ia, ib]
          rw [← ha_band, ← hb_band]
          exact hlt
        by_cases heq_i : ia.val = ib.val
        · have hia_eq : ia = ib := Fin.ext heq_i
          -- Same X-run `ia`: show `localOffset a + 2 ≤ localOffset b` and pick `wX` at `theta a + 1`.
          have hgap : localOffset a + 2 ≤ localOffset b := by
            have hlt_off : localOffset a < localOffset b := by
              rw [ha_band, hb_band] at hlt
              dsimp [ia, ib] at heq_i
              rw [heq_i] at hlt
              generalize (4 * stride lenX lenY) * (gammaRun b z0).val = B at hlt
              omega
            by_cases h1 : localOffset b = localOffset a + 1
            · cases a with
              | xPort xa =>
                cases b with
                | xPort xb => dsimp [localOffset] at h1; omega
                | xEdge ab =>
                  dsimp [ia, ib, gammaRun] at hia_eq
                  dsimp [localOffset] at h1
                  exact False.elim (hab (.inl ⟨hia_eq.symm, .inl (by omega)⟩))
                | _ => exact False.elim hbX
              | xEdge aa =>
                cases b with
                | xEdge ab => dsimp [localOffset] at h1; omega
                | xPort xb =>
                  dsimp [ia, ib, gammaRun] at hia_eq
                  dsimp [localOffset] at h1
                  exact False.elim (hab (.inr ⟨hia_eq, .inr (by omega)⟩))
                | _ => exact False.elim hbX
              | _ => exact False.elim haX
            · omega
          have hex_mid : ∃ wX : Code k lenX lenY, isXSide wX ∧ theta wX = theta a + 1 := by
            cases a with
            | xPort xa =>
              have hjlt : xa.idx.1 < lenX xa.run := by
                have hbo := hb_off.1
                have hgap' : 2 * xa.idx.1 + 2 ≤ localOffset b := hgap
                have hia_eq' : xa.run = gammaRun b z0 := hia_eq
                rw [← hia_eq'] at hbo
                omega
              refine ⟨.xEdge ⟨xa.run, ⟨xa.idx.1, hjlt⟩⟩, trivial, ?_⟩
              dsimp [theta, localOffset]
              omega
            | xEdge aa =>
              refine ⟨.xPort ⟨aa.run, ⟨aa.idx.1 + 1, Nat.succ_lt_succ aa.idx.isLt⟩⟩, trivial, ?_⟩
              dsimp [theta, localOffset]
              omega
            | _ => exact False.elim haX
          obtain ⟨wX, hwX, htwX⟩ := hex_mid
          let wY : Code k lenX lenY := .yPort ⟨ia, ⟨0, Nat.zero_lt_succ _⟩⟩
          have htwY : theta wY = (4 * stride lenX lenY) * ia.val + 2 * stride lenX lenY := rfl
          apply arc_hasPChainCut hk hag hbg hwX (wY := wY) trivial
          right
          rw [htwX, htwY, ha_band, hb_band]
          dsimp [ia, ib] at heq_i ⊢
          rw [heq_i]
          have hbo2 := hb_off.2
          generalize (4 * stride lenX lenY) * (gammaRun b z0).val = B at *
          omega
        · obtain ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23⟩ := hX3
          have hexX : ∃ wX, isXSide wX ∧ wX ≠ a ∧ wX ≠ b := by
            by_cases h1a : u1 = a
            · by_cases h2b : u2 = b
              · exact ⟨u3, hu3, h1a ▸ h13.symm, h2b ▸ h23.symm⟩
              · exact ⟨u2, hu2, h1a ▸ h12.symm, h2b⟩
            · by_cases h1b : u1 = b
              · by_cases h2a : u2 = a
                · exact ⟨u3, hu3, h2a ▸ h23.symm, h1b ▸ h13.symm⟩
                · exact ⟨u2, hu2, h2a, h1b ▸ h12.symm⟩
              · exact ⟨u1, hu1, h1a, h1b⟩
          obtain ⟨wX, hwX, hwa, hwb⟩ := hexX
          have hwXg : inGamma wX := by cases wX <;> first | exact False.elim hwX | exact fun h => False.elim h
          have htwa : theta wX ≠ theta a := fun h => hwa (theta_inj_gamma hk hwXg hag h)
          have htwb : theta wX ≠ theta b := fun h => hwb (theta_inj_gamma hk hwXg hbg h)
          have hlt_i : ia.val < ib.val := by omega
          let wYa : Code k lenX lenY := .yPort ⟨ia, ⟨0, Nat.zero_lt_succ _⟩⟩
          let wYb : Code k lenX lenY := .yPort ⟨ib, ⟨0, Nat.zero_lt_succ _⟩⟩
          have htwYa : theta wYa = (4 * stride lenX lenY) * (gammaRun a z0).val + 2 * stride lenX lenY := rfl
          have htwYb : theta wYb = (4 * stride lenX lenY) * (gammaRun b z0).val + 2 * stride lenX lenY := rfl
          have hta_lt_ya : theta a < theta wYa := by
            rw [ha_band, htwYa]
            exact Nat.add_lt_add_left ha_off.2 _
          have hya_lt_b : theta wYa < theta b := by
            rw [hb_band, htwYa]
            exact band_lt_band (localOffset b) (by dsimp [stride]; omega) hlt_i
          have htb_lt_yb : theta b < theta wYb := by
            rw [hb_band, htwYb]
            exact Nat.add_lt_add_left hb_off.2 _
          by_cases hinside : theta a < theta wX ∧ theta wX < theta b
          · apply arc_hasPChainCut hk hag hbg hwX (wY := wYb) trivial
            dsimp only; omega
          · apply arc_hasPChainCut hk hag hbg hwX (wY := wYa) trivial
            dsimp only; omega
      have hsag : inGamma s := by rw [hs_case] <;> exact fun h => False.elim h
      have htbg : inGamma t := by rw [ht_case] <;> exact fun h => False.elim h
      have hne_st : theta s ≠ theta t := fun h =>
        hinc (.inl (theta_inj_gamma hk hsag htbg h ▸ codeLe_refl hk s))
      rcases Nat.lt_or_gt_of_ne hne_st with hlt | hgt
      · exact halfXX hsX htX hinc hlt
      · exact hasPChainCut_symm (halfXX htX hsX (fun hc => hinc (codeComp_symm hc)) hgt)
  | yEdge _ | yPort _ =>
    rw [← hs_case]
    have hsY : isYSide s := by rw [hs_case]; trivial
    cases ht_case : t with
    | top => exact False.elim (hinc (.inl (ht_case ▸ codeLe_top hk s)))
    | link e => exact link_hasPChainCut hk s e (ht_case ▸ hinc)
    | bot | xPort _ | xEdge _ | base =>
      exact False.elim (hinc (.inr (by rw [hs_case, ht_case]; trivial)))
    | yEdge _ | yPort _ =>
      rw [← ht_case]
      have htY : isYSide t := by rw [ht_case]; trivial
      have halfYY : ∀ {a b : Code k lenX lenY}, isYSide a → isYSide b →
          ¬codeComp hk a b → theta a < theta b → HasPChainCut hk a b := by
        intro a b haY hbY hab hlt
        have hag : inGamma a := by cases a <;> first | exact False.elim haY | exact fun h => False.elim h
        have hbg : inGamma b := by cases b <;> first | exact False.elim hbY | exact fun h => False.elim h
        let ia := gammaRun a z0
        let ib := gammaRun b z0
        have ha_band := theta_eq_band hag z0
        have hb_band := theta_eq_band hbg z0
        have ha_off := ySide_offset_bounds haY z0
        have hb_off := ySide_offset_bounds hbY z0
        have hiab : ia.val ≤ ib.val := by
          apply le_of_band_lt (localOffset_lt hbg z0)
          dsimp [ia, ib]
          rw [← ha_band, ← hb_band]
          exact hlt
        by_cases heq_i : ia.val = ib.val
        · have hia_eq : ia = ib := Fin.ext heq_i
          have hgap : localOffset a + 2 ≤ localOffset b := by
            have hlt_off : localOffset a < localOffset b := by
              rw [ha_band, hb_band] at hlt
              dsimp [ia, ib] at heq_i
              rw [heq_i] at hlt
              generalize (4 * stride lenX lenY) * (gammaRun b z0).val = B at hlt
              omega
            by_cases h1 : localOffset b = localOffset a + 1
            · cases a with
              | yPort ya =>
                cases b with
                | yPort yb => dsimp [localOffset] at h1; omega
                | yEdge bb =>
                  dsimp [ia, ib, gammaRun] at hia_eq
                  dsimp [localOffset] at h1
                  exact False.elim (hab (.inr ⟨hia_eq.symm, .inl (by omega)⟩))
                | _ => exact False.elim hbY
              | yEdge ba =>
                cases b with
                | yEdge bb => dsimp [localOffset] at h1; omega
                | yPort yb =>
                  dsimp [ia, ib, gammaRun] at hia_eq
                  dsimp [localOffset] at h1
                  exact False.elim (hab (.inl ⟨hia_eq, .inr (by omega)⟩))
                | _ => exact False.elim hbY
              | _ => exact False.elim haY
            · omega
          have hex_mid : ∃ wY : Code k lenX lenY, isYSide wY ∧ theta wY = theta a + 1 := by
            cases a with
            | yPort ya =>
              have hjlt : ya.idx.1 < lenY ya.run := by
                have hbo := hb_off.2.1
                have hgap' : (2 * stride lenX lenY + 2 * ya.idx.1) + 2 ≤ localOffset b := hgap
                have hia_eq' : ya.run = gammaRun b z0 := hia_eq
                rw [← hia_eq'] at hbo
                omega
              refine ⟨.yEdge ⟨ya.run, ⟨ya.idx.1, hjlt⟩⟩, trivial, ?_⟩
              dsimp [theta, localOffset]
              omega
            | yEdge ba =>
              refine ⟨.yPort ⟨ba.run, ⟨ba.idx.1 + 1, Nat.succ_lt_succ ba.idx.isLt⟩⟩, trivial, ?_⟩
              dsimp [theta, localOffset]
              omega
            | _ => exact False.elim haY
          obtain ⟨wY, hwY, htwY⟩ := hex_mid
          let wX : Code k lenX lenY := .xPort ⟨ia, ⟨0, Nat.zero_lt_succ _⟩⟩
          have htwX : theta wX = (4 * stride lenX lenY) * ia.val + 0 := rfl
          apply arc_hasPChainCut hk hag hbg (wX := wX) trivial hwY
          left
          rw [htwX, htwY, ha_band, hb_band]
          dsimp [ia, ib] at heq_i ⊢
          rw [heq_i]
          have hao1 := ha_off.1
          have hsh : 0 < 2 * stride lenX lenY := by dsimp [stride]; omega
          generalize (4 * stride lenX lenY) * (gammaRun b z0).val = B at *
          omega
        · obtain ⟨v1, v2, v3, hv1, hv2, hv3, h12, h13, h23⟩ := hY3
          have hexY : ∃ wY, isYSide wY ∧ wY ≠ a ∧ wY ≠ b := by
            by_cases h1a : v1 = a
            · by_cases h2b : v2 = b
              · exact ⟨v3, hv3, h1a ▸ h13.symm, h2b ▸ h23.symm⟩
              · exact ⟨v2, hv2, h1a ▸ h12.symm, h2b⟩
            · by_cases h1b : v1 = b
              · by_cases h2a : v2 = a
                · exact ⟨v3, hv3, h2a ▸ h23.symm, h1b ▸ h13.symm⟩
                · exact ⟨v2, hv2, h2a, h1b ▸ h12.symm⟩
              · exact ⟨v1, hv1, h1a, h1b⟩
          obtain ⟨wY, hwY, hwa, hwb⟩ := hexY
          have hwYg : inGamma wY := by cases wY <;> first | exact False.elim hwY | exact fun h => False.elim h
          have htwa : theta wY ≠ theta a := fun h => hwa (theta_inj_gamma hk hwYg hag h)
          have htwb : theta wY ≠ theta b := fun h => hwb (theta_inj_gamma hk hwYg hbg h)
          have hlt_i : ia.val < ib.val := by omega
          let wXa : Code k lenX lenY := .xPort ⟨ia, ⟨0, Nat.zero_lt_succ _⟩⟩
          let wXb : Code k lenX lenY := .xPort ⟨ib, ⟨0, Nat.zero_lt_succ _⟩⟩
          have htwXa : theta wXa = (4 * stride lenX lenY) * (gammaRun a z0).val + 0 := rfl
          have htwXb : theta wXb = (4 * stride lenX lenY) * (gammaRun b z0).val + 0 := rfl
          have hsh : 0 < localOffset a := by
            have := ha_off.1; dsimp [stride] at this; omega
          have hshb : 0 < localOffset b := by
            have := hb_off.1; dsimp [stride] at this; omega
          have hxa_lt_a : theta wXa < theta a := by
            rw [ha_band, htwXa]
            exact Nat.add_lt_add_left hsh _
          have ha_lt_xb : theta a < theta wXb := by
            rw [ha_band, htwXb]
            exact band_lt_band 0 (localOffset_lt hag z0) hlt_i
          have hxb_lt_b : theta wXb < theta b := by
            rw [hb_band, htwXb]
            exact Nat.add_lt_add_left hshb _
          by_cases hinside : theta a < theta wY ∧ theta wY < theta b
          · apply arc_hasPChainCut hk hag hbg (wX := wXa) trivial hwY
            dsimp only; omega
          · apply arc_hasPChainCut hk hag hbg (wX := wXb) trivial hwY
            dsimp only; omega
      have hsag : inGamma s := by rw [hs_case] <;> exact fun h => False.elim h
      have htbg : inGamma t := by rw [ht_case] <;> exact fun h => False.elim h
      have hne_st : theta s ≠ theta t := fun h =>
        hinc (.inl (theta_inj_gamma hk hsag htbg h ▸ codeLe_refl hk s))
      rcases Nat.lt_or_gt_of_ne hne_st with hlt | hgt
      · exact halfYY hsY htY hinc hlt
      · exact hasPChainCut_symm (halfYY htY hsY (fun hc => hinc (codeComp_symm hc)) hgt)

/-- Sufficiency for `3 ≤ k`: every complete-core path cycle of cycle length `k ≥ 3` has
pairwise maximal `P`-chain cuts regardless of `lenX` and `lenY`. -/
theorem hasPChainCut_of_three_le {k : Nat} (hk3 : 3 ≤ k) {lenX lenY : Fin k → Nat}
    {s t : Code k lenX lenY} (hinc : ¬codeComp (by omega) s t) :
    HasPChainCut (by omega) s t := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; injection h with h'; omega
  have h02 : i0 ≠ i2 := by intro h; injection h with h'; omega
  have h12 : i1 ≠ i2 := by intro h; injection h with h'; omega
  apply hasPChainCut_of_three_sides (by omega)
  · refine ⟨.xPort ⟨i0, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .xPort ⟨i1, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .xPort ⟨i2, ⟨0, Nat.zero_lt_succ _⟩⟩,
            trivial, trivial, trivial, ?_, ?_, ?_⟩
    · intro h; injection h with hx; exact h01 (congrArg XPort.run hx)
    · intro h; injection h with hx; exact h02 (congrArg XPort.run hx)
    · intro h; injection h with hx; exact h12 (congrArg XPort.run hx)
  · refine ⟨.yPort ⟨i0, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .yPort ⟨i1, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .yPort ⟨i2, ⟨0, Nat.zero_lt_succ _⟩⟩,
            trivial, trivial, trivial, ?_, ?_, ?_⟩
    · intro h; injection h with hy; exact h01 (congrArg YPort.run hy)
    · intro h; injection h with hy; exact h02 (congrArg YPort.run hy)
    · intro h; injection h with hy; exact h12 (congrArg YPort.run hy)
  · exact hinc

/-- Sufficiency for `2 ≤ k` when both shores have at least one positive-length path run. -/
theorem hasPChainCut_of_both_shores_pos {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (hX : ∃ i, 0 < lenX i) (hY : ∃ j, 0 < lenY j)
    {s t : Code k lenX lenY} (hinc : ¬codeComp hk s t) :
    HasPChainCut hk s t := by
  obtain ⟨ix, hix⟩ := hX
  obtain ⟨jy, hjy⟩ := hY
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; injection h with h'; omega
  apply hasPChainCut_of_three_sides hk
  · refine ⟨.xPort ⟨i0, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .xPort ⟨i1, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .xEdge ⟨ix, ⟨0, hix⟩⟩,
            trivial, trivial, trivial, ?_, by nofun, by nofun⟩
    intro h; injection h with hx; exact h01 (congrArg XPort.run hx)
  · refine ⟨.yPort ⟨i0, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .yPort ⟨i1, ⟨0, Nat.zero_lt_succ _⟩⟩,
            .yEdge ⟨jy, ⟨0, hjy⟩⟩,
            trivial, trivial, trivial, ?_, by nofun, by nofun⟩
    intro h; injection h with hy; exact h01 (congrArg YPort.run hy)
  · exact hinc

/-! ### Necessity at `k = 2`: One-Shore Subdivisions of `C_4` Have No Chain Separator -/

private def onArcY {lenX lenY : Fin 2 → Nat} (r : Fin 2) : Code 2 lenX lenY → Prop
  | .link e => e.run = r
  | .yPort y => y.run = r
  | .yEdge b => b.run = r
  | _ => False

private theorem onArcY_incomp {lenX lenY : Fin 2 → Nat} {r1 r2 : Fin 2} (hne : r1 ≠ r2)
    {u v : Code 2 lenX lenY} (hu : onArcY r1 u) (hv : onArcY r2 v) :
    ¬codeComp (by decide) u v := by
  have half : ∀ {a b : Code 2 lenX lenY} {ra rb : Fin 2},
      onArcY ra a → onArcY rb b → codeLe (by decide) a b → ra = rb := by
    intro a b ra rb ha hb hle
    cases a with
    | link ea =>
      dsimp [onArcY] at ha
      cases b with
      | link eb =>
        dsimp [codeLe, onArcY] at hb hle
        subst hle
        exact ha.symm.trans hb
      | yPort yb =>
        dsimp [codeLe, onArcY] at hb hle
        have hr : (linkY lenY ea).run = yb.run := congrArg YPort.run hle
        rcases ea with ⟨er, ebool⟩
        cases ebool <;> (dsimp [linkY] at ha hr; exact ha.symm.trans (hr.trans hb))
      | bot | xPort _ | xEdge _ | base | yEdge _ | top =>
        first | exact False.elim hle | exact False.elim hb
    | yEdge ba =>
      dsimp [onArcY] at ha
      cases b with
      | yEdge bb => dsimp [codeLe, onArcY] at hb hle; subst hle; exact ha.symm.trans hb
      | yPort yb => dsimp [codeLe, onArcY] at hb hle; exact ha.symm.trans (hle.1.trans hb)
      | bot | xPort _ | xEdge _ | base | link _ | top =>
        first | exact False.elim hle | exact False.elim hb
    | yPort ya =>
      dsimp [onArcY] at ha
      cases b with
      | yPort yb => dsimp [codeLe, onArcY] at hb hle; subst hle; exact ha.symm.trans hb
      | bot | xPort _ | xEdge _ | base | yEdge _ | link _ | top =>
        first | exact False.elim hle | exact False.elim hb
    | bot | xPort _ | xEdge _ | base | top => exact False.elim ha
  rintro (hle | hge)
  · exact hne (half hu hv hle)
  · exact hne (half hv hu hge).symm

private theorem arcY_walk {lenX lenY : Fin 2 → Nat}
    {s t : Code 2 lenX lenY}
    (c : Cut (codeEdge (by decide)) (codeComp (by decide)) s t)
    (r : Fin 2)
    (h0 : c.left (.yPort ⟨r, ⟨0, Nat.zero_lt_succ _⟩⟩) ∧
          ¬c.right (.yPort ⟨r, ⟨0, Nat.zero_lt_succ _⟩⟩)) :
    ∀ (m : Nat) (hm : m ≤ lenY r),
      (∃ w, onArcY r w ∧ c.left w ∧ c.right w) ∨
      (c.left (.yPort ⟨r, ⟨m, Nat.lt_succ_of_le hm⟩⟩) ∧
       ¬c.right (.yPort ⟨r, ⟨m, Nat.lt_succ_of_le hm⟩⟩))
  | 0, _ => .inr h0
  | m + 1, hm => by
      rcases arcY_walk c r h0 m (Nat.le_of_succ_le hm) with hex | ⟨hlm, hnrm⟩
      · exact .inl hex
      · let ym : YPort 2 lenY := ⟨r, ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩⟩
        let bm : YEdge 2 lenY := ⟨r, ⟨m, hm⟩⟩
        let ym1 : YPort 2 lenY := ⟨r, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩
        have hstep1 : c.left (.yEdge bm) := by
          rcases c.cover (.yPort ym) (.yEdge bm) (.inr ⟨rfl, .inl rfl⟩) with ⟨_, hl⟩ | ⟨hr, _⟩
          · exact hl
          · exact False.elim (hnrm hr)
        by_cases hrbm : c.right (.yEdge bm)
        · exact .inl ⟨.yEdge bm, rfl, hstep1, hrbm⟩
        · have hstep2 : c.left (.yPort ym1) := by
            rcases c.cover (.yEdge bm) (.yPort ym1) (.inl ⟨rfl, .inr rfl⟩) with ⟨_, hl⟩ | ⟨hr, _⟩
            · exact hl
            · exact False.elim (hrbm hr)
          by_cases hrym1 : c.right (.yPort ym1)
          · exact .inl ⟨.yPort ym1, rfl, hstep2, hrym1⟩
          · exact .inr ⟨hstep2, hrym1⟩

private theorem arcY_crosses {lenX lenY : Fin 2 → Nat}
    (hX0 : ∀ i : Fin 2, lenX i = 0) (r : Fin 2)
    (c : Cut (V := Code 2 lenX lenY) (codeEdge (by decide)) (codeComp (by decide))
      (.xPort ⟨r, ⟨0, Nat.zero_lt_succ (lenX r)⟩⟩)
      (.xPort ⟨nextRun (by decide) r, ⟨0, Nat.zero_lt_succ (lenX (nextRun (by decide) r))⟩⟩)) :
    ∃ w : Code 2 lenX lenY, onArcY r w ∧ c.left w ∧ c.right w := by
  let xStart : Code 2 lenX lenY := .xPort ⟨r, ⟨0, Nat.zero_lt_succ _⟩⟩
  let l0 : Code 2 lenX lenY := .link ⟨r, false⟩
  let y0 : Code 2 lenX lenY := .yPort ⟨r, ⟨0, Nat.zero_lt_succ _⟩⟩
  let yTop : Code 2 lenX lenY := .yPort ⟨r, ⟨lenY r, Nat.lt_succ_self _⟩⟩
  let l1 : Code 2 lenX lenY := .link ⟨r, true⟩
  let xEnd : Code 2 lenX lenY := .xPort ⟨nextRun (by decide) r, ⟨0, Nat.zero_lt_succ _⟩⟩
  have hedge0 : codeEdge (by decide) xStart l0 :=
    .inl ((xport_eq_iff _ _).mpr ⟨rfl, hX0 r⟩)
  have hll0 : c.left l0 := by
    rcases c.cover xStart l0 hedge0 with ⟨_, hl⟩ | ⟨hr, _⟩
    · exact hl
    · exact False.elim (c.start.2 hr)
  by_cases hrl0 : c.right l0
  · exact ⟨l0, rfl, hll0, hrl0⟩
  · have hly0 : c.left y0 := by
      rcases c.cover l0 y0 (.inl rfl) with ⟨_, hl⟩ | ⟨hr, _⟩
      · exact hl
      · exact False.elim (hrl0 hr)
    by_cases hry0 : c.right y0
    · exact ⟨y0, rfl, hly0, hry0⟩
    · rcases arcY_walk c r ⟨hly0, hry0⟩ (lenY r) (Nat.le_refl _) with hex | ⟨hlyTop, hnryTop⟩
      · exact hex
      · have hll1 : c.left l1 := by
          rcases c.cover yTop l1 (.inr rfl) with ⟨_, hl⟩ | ⟨hr, _⟩
          · exact hl
          · exact False.elim (hnryTop hr)
        by_cases hrl1 : c.right l1
        · exact ⟨l1, rfl, hll1, hrl1⟩
        · rcases c.cover l1 xEnd (.inr rfl) with ⟨_, hlEnd⟩ | ⟨hr1, _⟩
          · exact False.elim (c.finish.2 hlEnd)
          · exact False.elim (hrl1 hr1)

theorem c4_noCut_of_noLenX {lenX lenY : Fin 2 → Nat}
    (hX0 : ∀ i : Fin 2, lenX i = 0) :
    ∃ s t : Code 2 lenX lenY, ¬codeComp (by decide) s t ∧
      (∀ _ : Cut (codeEdge (by decide)) (codeComp (by decide)) s t, False) := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let s : Code 2 lenX lenY := .xPort ⟨i0, ⟨0, Nat.zero_lt_succ _⟩⟩
  let t : Code 2 lenX lenY := .xPort ⟨i1, ⟨0, Nat.zero_lt_succ _⟩⟩
  refine ⟨s, t, ?_, ?_⟩
  · rintro (h | h) <;>
      (dsimp [s, t, codeLe] at h; injection h with hr _; exact absurd (congrArg Fin.val hr) (by decide))
  · intro c
    have hn0 : nextRun (by decide) i0 = i1 := by decide
    have hn1 : nextRun (by decide) i1 = i0 := by decide
    let c0 : Cut (V := Code 2 lenX lenY) (codeEdge (by decide)) (codeComp (by decide))
        (.xPort ⟨i0, ⟨0, Nat.zero_lt_succ (lenX i0)⟩⟩)
        (.xPort ⟨nextRun (by decide) i0, ⟨0, Nat.zero_lt_succ (lenX (nextRun (by decide) i0))⟩⟩) :=
      { left := c.left
        right := c.right
        start := c.start
        finish := by rw [hn0]; exact c.finish
        cover := c.cover
        chain := c.chain }
    let c1 : Cut (V := Code 2 lenX lenY) (codeEdge (by decide)) (codeComp (by decide))
        (.xPort ⟨i1, ⟨0, Nat.zero_lt_succ (lenX i1)⟩⟩)
        (.xPort ⟨nextRun (by decide) i1, ⟨0, Nat.zero_lt_succ (lenX (nextRun (by decide) i1))⟩⟩) :=
      { left := c.right
        right := c.left
        start := c.finish
        finish := by rw [hn1]; exact c.start
        cover := fun a b hab => (c.symm (@codeEdge_symm 2 (by decide) lenX lenY)).cover a b hab
        chain := fun a b la ra lb rb => c.chain a b ra la rb lb }
    obtain ⟨u, hu, lu, ru⟩ := arcY_crosses hX0 i0 c0
    obtain ⟨v, hv, rv, lv⟩ := arcY_crosses hX0 i1 c1
    exact onArcY_incomp (by decide) hu hv (c.chain u v lu ru lv rv)

theorem c4_noCut_of_noLenY {lenX lenY : Fin 2 → Nat}
    (hY0 : ∀ i : Fin 2, lenY i = 0) :
    ∃ s t : Code 2 lenX lenY, ¬codeComp (by decide) s t ∧
      (∀ _ : Cut (codeEdge (by decide)) (codeComp (by decide)) s t, False) := by
  let z2 : Fin 2 → Nat := fun _ => 0
  have hY_eq : lenY = dualLenY (by decide) z2 :=
    funext fun i => hY0 i
  subst hY_eq
  obtain ⟨s0, t0, hinc0, hnocut0⟩ :=
    c4_noCut_of_noLenX (lenX := z2) (lenY := lenX) (fun _ => rfl)
  refine ⟨dualCode (by decide) s0, dualCode (by decide) t0,
    fun hc => hinc0 ((dualCode_comp_iff (by decide) s0 t0).mp hc), ?_⟩
  intro c
  exact hnocut0
    { left := fun u => c.left (dualCode (by decide) u)
      right := fun u => c.right (dualCode (by decide) u)
      start := c.start
      finish := c.finish
      cover := fun a b hab =>
        c.cover (dualCode (by decide) a) (dualCode (by decide) b)
          ((dualCode_edge_iff (by decide) a b).mpr hab)
      chain := fun a b la ra lb rb =>
        (dualCode_comp_iff (by decide) a b).mp (c.chain _ _ la ra lb rb) }

/-! ### Lifting `HasPChainCut` and `Cut` to Row-Intersection Intents -/

private theorem intentEdge_symm {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {A B : Col k lenX lenY → Prop} (h : intentEdge hk A B) : intentEdge hk B A :=
  h.symm

private theorem intentEdge_intents {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {D E : Col k lenX lenY → Prop} (h : intentEdge hk D E) :
    IsIntent hk D ∧ IsIntent hk E := by
  rcases h with ⟨hD, hE, _, _⟩ | ⟨hE, hD, _, _⟩ <;> exact ⟨hD, hE⟩

/-- Membership in the maximal `P`-chain `P(xc, yc)` on actual row-intersection intents. -/
def IntentPChain {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (xc : XChoice k lenX) (yc : YChoice k lenY) (D : Col k lenX lenY → Prop) : Prop :=
  ∃ w : Code k lenX lenY, D = eval hk w ∧ PChain xc yc w

theorem intentPChain_comp {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (xc : XChoice k lenX) (yc : YChoice k lenY) {D E : Col k lenX lenY → Prop}
    (hD : IntentPChain hk xc yc D) (hE : IntentPChain hk xc yc E) :
    intentComp D E := by
  obtain ⟨u, rfl, hu⟩ := hD
  obtain ⟨v, rfl, hv⟩ := hE
  rcases pChain_comp hk xc yc hu hv with h | h
  · exact .inl ((subset_eval_iff hk u v).mpr h)
  · exact .inr ((subset_eval_iff hk v u).mpr h)

theorem intentPChain_maximal {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (xc : XChoice k lenX) (yc : YChoice k lenY) {D : Col k lenX lenY → Prop}
    (hI : IsIntent hk D)
    (h : ∀ E, IntentPChain hk xc yc E → intentComp D E) :
    IntentPChain hk xc yc D := by
  obtain ⟨w, rfl⟩ := (isIntent_iff hk D).mp hI
  refine ⟨w, rfl, pChain_maximal hk xc yc fun u hu => ?_⟩
  rcases h (eval hk u) ⟨u, rfl, hu⟩ with hle | hge
  · exact .inl ((subset_eval_iff hk w u).mp hle)
  · exact .inr ((subset_eval_iff hk u w).mp hge)

/-- A `Cut` in the actual row-intersection cover graph whose separator `left ∩ right`
is contained in a single maximal `P`-chain `IntentPChain hk xc yc`. -/
def HasIntentPChainCut {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (A B : Col k lenX lenY → Prop) : Prop :=
  ∃ (xc : XChoice k lenX) (yc : YChoice k lenY)
    (c : Cut (intentEdge hk) intentComp A B),
    ∀ D, c.left D → c.right D → IntentPChain hk xc yc D ∧ D ≠ A ∧ D ≠ B

theorem hasIntentPChainCut_chainSeparates {k : Nat} {hk : 2 ≤ k} {lenX lenY : Fin k → Nat}
    {A B : Col k lenX lenY → Prop} (h : HasIntentPChainCut hk A B) :
    ∃ xc yc C, (∀ D, C D → IntentPChain hk xc yc D) ∧
      ChainSeparates (intentEdge hk) intentComp C A B := by
  obtain ⟨xc, yc, c, hc⟩ := h
  refine ⟨xc, yc, fun D => c.left D ∧ c.right D, fun D ⟨lD, rD⟩ => (hc D lD rD).1, ?_⟩
  refine ⟨fun heq => c.finish.2 (heq ▸ c.start.1),
    fun ⟨_, rA⟩ => c.start.2 rA,
    fun ⟨lB, _⟩ => c.finish.2 lB,
    fun D E ⟨lD, rD⟩ ⟨lE, rE⟩ => c.chain D E lD rD lE rE,
    fun vs path => crosses c path⟩

theorem hasIntentPChainCut_of_code {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY} (h : HasPChainCut hk u v) :
    HasIntentPChainCut hk (eval hk u) (eval hk v) := by
  let ev : Code k lenX lenY → Col k lenX lenY → Prop := eval hk
  obtain ⟨xc, yc, c, hc⟩ := h
  let L' (D : Col k lenX lenY → Prop) : Prop := ∃ w, D = ev w ∧ c.left w
  let R' (D : Col k lenX lenY → Prop) : Prop := (¬IsIntent hk D) ∨ ∃ w, D = ev w ∧ c.right w
  have sepMem : ∀ D, L' D → R' D → IntentPChain hk xc yc D ∧ D ≠ ev u ∧ D ≠ ev v := by
    intro D ⟨w, hw, lw⟩ rD
    have hID : IsIntent hk D := hw ▸ isIntent_eval hk w
    obtain ⟨w', hw', rw'⟩ := rD.resolve_left (fun hn => hn hID)
    have hww' : w = w' := eval_injective hk (hw.symm.trans hw')
    subst hww'
    obtain ⟨hpq, hnu, hnv⟩ := hc w lw rw'
    exact ⟨⟨w, hw, hpq⟩,
      fun heq => hnu (eval_injective hk (hw.symm.trans heq)),
      fun heq => hnv (eval_injective hk (hw.symm.trans heq))⟩
  refine ⟨xc, yc,
    { left := L'
      right := R'
      start := ⟨⟨u, rfl, c.start.1⟩, fun rA => by
        rcases rA with hn | ⟨w, hw, rw'⟩
        · exact hn (isIntent_eval hk u)
        · exact c.start.2 (eval_injective hk hw ▸ rw')⟩
      finish := ⟨.inr ⟨v, rfl, c.finish.1⟩, fun ⟨w, hw, lw⟩ =>
        c.finish.2 (eval_injective hk hw ▸ lw)⟩
      cover := fun D E hDE => by
        obtain ⟨hID, hIE⟩ := intentEdge_intents hDE
        obtain ⟨d, rfl⟩ := (isIntent_iff hk D).mp hID
        obtain ⟨e, rfl⟩ := (isIntent_iff hk E).mp hIE
        have hce : codeEdge hk d e := by
          rcases hDE with hc' | hc'
          · exact .inl ((intentCover_eval_iff hk d e).mp hc')
          · exact .inr ((intentCover_eval_iff hk e d).mp hc')
        rcases c.cover d e hce with ⟨ld, le⟩ | ⟨rd, re⟩
        · exact .inl ⟨⟨d, rfl, ld⟩, ⟨e, rfl, le⟩⟩
        · exact .inr ⟨.inr ⟨d, rfl, rd⟩, .inr ⟨e, rfl, re⟩⟩
      chain := fun D E lD rD lE rE =>
        intentPChain_comp hk xc yc (sepMem D lD rD).1 (sepMem E lE rE).1
    }, sepMem⟩

def codeCut_of_intentCut {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    {u v : Code k lenX lenY}
    (c : Cut (intentEdge hk) intentComp (eval hk u) (eval hk v)) :
    Cut (codeEdge hk) (codeComp hk) u v :=
  let ev : Code k lenX lenY → Col k lenX lenY → Prop := eval hk
  { left := fun w => c.left (ev w)
    right := fun w => c.right (ev w)
    start := c.start
    finish := c.finish
    cover := fun d e hde => by
      apply c.cover (ev d) (ev e)
      rcases hde with hc | hc
      · exact .inl ((intentCover_eval_iff hk d e).mpr hc)
      · exact .inr ((intentCover_eval_iff hk e d).mpr hc)
    chain := fun d e ld rd le re => by
      rcases c.chain (ev d) (ev e) ld rd le re with h | h
      · exact .inl ((subset_eval_iff hk d e).mp h)
      · exact .inr ((subset_eval_iff hk e d).mp h) }

/-- Main all-size separator theorem (`k ≥ 3`) on actual row-intersection intents:
every incomparable pair of intents admits a maximal `P`-chain `Cut`. -/
theorem separator_of_three_le {k : Nat} (hk3 : 3 ≤ k) {lenX lenY : Fin k → Nat}
    {A B : Col k lenX lenY → Prop}
    (hA : IsIntent (by omega) A) (hB : IsIntent (by omega) B)
    (hinc : ¬intentComp A B) :
    HasIntentPChainCut (by omega) A B := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨u, rfl⟩ := (isIntent_iff hk2 A).mp hA
  obtain ⟨v, rfl⟩ := (isIntent_iff hk2 B).mp hB
  have hinc_code : ¬codeComp hk2 u v := by
    rintro (h | h)
    · exact hinc (.inl ((subset_eval_iff hk2 u v).mpr h))
    · exact hinc (.inr ((subset_eval_iff hk2 v u).mpr h))
  exact hasIntentPChainCut_of_code hk2 (hasPChainCut_of_three_le hk3 hinc_code)

/-- Sufficiency on actual row-intersection intents when both shores have a positive-length run. -/
theorem separator_of_both_shores_pos {k : Nat} (hk : 2 ≤ k) {lenX lenY : Fin k → Nat}
    (hX : ∃ i, 0 < lenX i) (hY : ∃ j, 0 < lenY j)
    {A B : Col k lenX lenY → Prop}
    (hA : IsIntent hk A) (hB : IsIntent hk B)
    (hinc : ¬intentComp A B) :
    HasIntentPChainCut hk A B := by
  obtain ⟨u, rfl⟩ := (isIntent_iff hk A).mp hA
  obtain ⟨v, rfl⟩ := (isIntent_iff hk B).mp hB
  have hinc_code : ¬codeComp hk u v := by
    rintro (h | h)
    · exact hinc (.inl ((subset_eval_iff hk u v).mpr h))
    · exact hinc (.inr ((subset_eval_iff hk v u).mpr h))
  exact hasIntentPChainCut_of_code hk (hasPChainCut_of_both_shores_pos hk hX hY hinc_code)

/-- Exact `C_4` (`k = 2`) separator classification on actual row-intersection intents:
every incomparable pair of intents admits a chain separator in the cover graph iff
both shores subdivide at least one core vertex (`(∃ i, 0 < lenX i) ∧ (∃ j, 0 < lenY j)`),
in which case a maximal `P`-chain `Cut` exists. -/
theorem c4_separator_iff (lenX lenY : Fin 2 → Nat) :
    (∀ A B : Col 2 lenX lenY → Prop,
      IsIntent (by decide) A → IsIntent (by decide) B →
      ¬intentComp A B →
      ∃ C, ChainSeparates (intentEdge (by decide)) intentComp C A B) ↔
      (∃ i, 0 < lenX i) ∧ (∃ j, 0 < lenY j) := by
  constructor
  · intro hall
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    refine ⟨?_, ?_⟩
    · by_cases hpos : 0 < lenX i0 ∨ 0 < lenX i1
      · rcases hpos with h0 | h1
        · exact ⟨i0, h0⟩
        · exact ⟨i1, h1⟩
      · have h0 : lenX i0 = 0 := by have : ¬0 < lenX i0 := fun h => hpos (.inl h); omega
        have h1 : lenX i1 = 0 := by have : ¬0 < lenX i1 := fun h => hpos (.inr h); omega
        have hX0 : ∀ i : Fin 2, lenX i = 0 := by
          intro ⟨v, hv⟩
          match v with
          | 0 => exact h0
          | 1 => exact h1
          | _ + 2 => omega
        obtain ⟨u, v, hinc_code, hnocut⟩ := c4_noCut_of_noLenX (lenY := lenY) hX0
        have hinc : ¬intentComp (eval (by decide) u) (eval (by decide) v) := by
          rintro (h | h)
          · exact hinc_code (.inl ((subset_eval_iff (by decide) u v).mp h))
          · exact hinc_code (.inr ((subset_eval_iff (by decide) v u).mp h))
        obtain ⟨C, hC⟩ := hall _ _
          (isIntent_eval (by decide) u) (isIntent_eval (by decide) v) hinc
        obtain ⟨c⟩ := (cut_iff_chainSeparates (@intentEdge_symm 2 (by decide) lenX lenY)).mpr ⟨C, hC⟩
        exact False.elim (hnocut (codeCut_of_intentCut (by decide) c))
    · by_cases hpos : 0 < lenY i0 ∨ 0 < lenY i1
      · rcases hpos with h0 | h1
        · exact ⟨i0, h0⟩
        · exact ⟨i1, h1⟩
      · have h0 : lenY i0 = 0 := by have : ¬0 < lenY i0 := fun h => hpos (.inl h); omega
        have h1 : lenY i1 = 0 := by have : ¬0 < lenY i1 := fun h => hpos (.inr h); omega
        have hY0 : ∀ j : Fin 2, lenY j = 0 := by
          intro ⟨v, hv⟩
          match v with
          | 0 => exact h0
          | 1 => exact h1
          | _ + 2 => omega
        obtain ⟨u, v, hinc_code, hnocut⟩ := c4_noCut_of_noLenY (lenX := lenX) hY0
        have hinc : ¬intentComp (eval (by decide) u) (eval (by decide) v) := by
          rintro (h | h)
          · exact hinc_code (.inl ((subset_eval_iff (by decide) u v).mp h))
          · exact hinc_code (.inr ((subset_eval_iff (by decide) v u).mp h))
        obtain ⟨C, hC⟩ := hall _ _
          (isIntent_eval (by decide) u) (isIntent_eval (by decide) v) hinc
        obtain ⟨c⟩ := (cut_iff_chainSeparates (@intentEdge_symm 2 (by decide) lenX lenY)).mpr ⟨C, hC⟩
        exact False.elim (hnocut (codeCut_of_intentCut (by decide) c))
  · rintro ⟨hx, hy⟩ A B hA hB hinc
    obtain ⟨_, _, C, _, hC⟩ := hasIntentPChainCut_chainSeparates
      (separator_of_both_shores_pos (by decide) hx hy hA hB hinc)
    exact ⟨C, hC⟩

/-- Complete all-size (`k ≥ 2`, arbitrary path-run lengths `lenX, lenY`) necessary and
sufficient classification of complete-core path-cycle matrices whose concept lattices
satisfy the pairwise chain-separator property on all incomparable pairs of row-intersection
intents (equivalently, the maximal `P`-chain separator property). -/
theorem allSize_separator_iff {k : Nat} (hk : 2 ≤ k) (lenX lenY : Fin k → Nat) :
    (∀ A B : Col k lenX lenY → Prop,
      IsIntent hk A → IsIntent hk B →
      ¬intentComp A B →
      ∃ C, ChainSeparates (intentEdge hk) intentComp C A B) ↔
      (3 ≤ k ∨ ((∃ i, 0 < lenX i) ∧ (∃ j, 0 < lenY j))) := by
  by_cases hk3 : 3 ≤ k
  · constructor
    · intro _; exact .inl hk3
    · intro _ A B hA hB hinc
      obtain ⟨_, _, C, _, hC⟩ := hasIntentPChainCut_chainSeparates
        (separator_of_three_le hk3 hA hB hinc)
      exact ⟨C, hC⟩
  · have hk_eq : k = 2 := by omega
    subst hk_eq
    constructor
    · intro hall
      exact .inr ((c4_separator_iff lenX lenY).mp hall)
    · rintro (h3 | hxy)
      · omega
      · exact (c4_separator_iff lenX lenY).mpr hxy

end Separators
end CoreForests.PathCycles

#print axioms CoreForests.PathCycles.inc_dual
#print axioms CoreForests.PathCycles.square_dim
#print axioms CoreForests.PathCycles.chordalBipartite
#print axioms CoreForests.PathCycles.isIntent_iff
#print axioms CoreForests.PathCycles.intentCover_eval_iff
#print axioms CoreForests.PathCycles.dualCode_cover_iff
#print axioms CoreForests.PathCycles.noChainBags
#print axioms CoreForests.PathCycles.intentPChain_maximal
#print axioms CoreForests.PathCycles.separator_of_three_le
#print axioms CoreForests.PathCycles.c4_separator_iff
#print axioms CoreForests.PathCycles.allSize_separator_iff
