import Std
import NPCompleteness
import PlanarIntervals

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace ChainBags.TreeConvex

open ChainBags.NPCompleteness
open ChainBags.PlanarIntervals

/-!
# Tree-Convex Bipartite Matrices, Leaf-Distance Order Dimension, and Host-Tree Complexity Dichotomies

We formalize in Lean 4.19.0 (`Std` only, `-DwarningAsError=true`, zero `sorry`, zero `native_decide`),
directly atop `ChainBags.NPCompleteness` and `ChainBags.PlanarIntervals`, the structural and
computational theory of **tree-convex, bitree-convex, caterpillar-convex, subcubic-tree-convex,
and star-convex binary matrices** for chain-bag recognition (`w(A) = 1`):

1. **General Dushnik–Miller Order Dimension (`HasDimLe`) & Constructive Product Realizers**:
   Any coordinate embedding `Φ : Fin d → Fin q → Int` (`d ≥ 1`) of a finite poset `(Fin q, le)` into
   `(ℤ^d, ≤_prod)` constructively yields `d` injective linear extensions realizing `le`
   (`hasDimLe_of_productEmbedding`), with `HasDimLe le 2 ↔ PlanarIntervals.HasDimLeTwo le`.

2. **Host-Tree Metrics, Subtree Intersection Closure, and the Leaf-Distance Dimension Theorem**:
   For any finite tree `t : FinRootedTree n` (`n ≥ 2`) with leaf list `Λ` covering all degree-`1`
   leaves of `t`, every row-`t`-convex matrix `A` (without any chordal-bipartite assumption) has
   all nonempty intents connected in `t` (`intent_isTreeConvexSet_of_rowTreeConvex`), and embeds
   `intentPosetLe A` into `(ℤ^|Λ|, ≤_prod)` via negative leaf-to-intent distances, establishing
   `HasDimLe (intentPosetLe A) Λ.length` (`rowTreeConvex_intent_dim_le_leaves`) and its dual
   column-`t`-convex counterpart (`colTreeConvex_intent_dim_le_leaves`). When `|Λ| = 2` (paths),
   this immediately recovers `HasDimLeTwo` and `MatrixChainBags A`.

3. **Exact Dimension Sharpness on `ℓ`-Leaf Stars `K_{1, ℓ}` (`starCrownMatrix ℓ`)**:
   For every `ℓ ≥ 2`, the `ℓ × (ℓ + 1)` matrix `[1 | J_ℓ - I_ℓ]` is row-tree-convex on the
   `ℓ`-leaf star `K_{1, ℓ}`, satisfies `HasDimLe (intentPosetLe (starCrownMatrix ℓ)) ℓ`, and
   admits no realizer of size `d < ℓ` (`starCrownMatrix_not_dimLe` via standard-example crowns).
   At `ℓ = 3`, `¬ MatrixChainBags (starCrownMatrix 3)` shows that `3`-leaf tree convexity alone
   (without chordal bipartiteness) already fails `w(A) = 1`.

4. **Sharp Host-Tree Parameter Dichotomies on Totally Balanced (`Γ`-Free) Matrices**:
   Even on `Γ`-free (hence chordal-bipartite) matrices, we prove end-to-end `3-SAT` equivalences
   pinpointing exact tractability boundaries across host-tree morphology:
   - **Caterpillar & Bitree Convexity (`phatMatrix_isBitreeConvex`, `sat3_iff_caterpillarBitree_chainBags`)**:
     Every `phatMatrix G` is simultaneously row-tree-convex (depth `≤ 3`) and column-caterpillar-convex
     (all internal vertices on a single spine path, pathwidth `1`).
   - **Maximum Degree Dichotomy `Δ(T) ≤ 2` vs `Δ(T) ≤ 3` (`sat3_iff_subcubicTreeConvex_chainBags`)**:
     Fixed-stride spine duplication turns the caterpillar host tree into an explicit subcubic comb
     tree of maximum degree `Δ(T) ≤ 3` while preserving `Γ`-freeness and `MatrixChainBags`
     (contrasting with `Δ(T) ≤ 2` paths, where `MatrixChainBags` holds unconditionally in `O(1)`).
   - **Diameter Dichotomy `diam(T) ≤ 1` vs `diam(T) ≤ 2` (`sat3_iff_starConvex_chainBags`)**:
     Right-keyed hub-column lifting `M ↦ [M | 1]` embeds every `Γ`-free matrix into a `Γ`-free
     row-star-convex matrix on `K_{1, n}` (diameter `≤ 2`, depth `≤ 1`) with isomorphic intent
     poset and identical `MatrixChainBags` truth value.

5. **`k`-Chain Column Cycle Bounds & Unique `4`-Leaf Double-Star Forcing on `gammaFreeWitness6`**:
   If the columns of `A` partition into `k` inclusion chains, no induced `2m`-hole (`m ≥ 3`) can
   visit two columns from the same chain (`kChain_hole_chainId_inj`), bounding all induced holes to
   length `≤ 2k`, proving every `2`-chain matrix is chordal bipartite (`twoChain_chordalBipartite`),
   and reducing `3`-chain chordal bipartiteness to `6`-hole-freeness
   (`threeChain_chordalBipartite_iff_no_sixHole`). Finally, `gammaFreeWitness6` is bitree-convex on
   `4`-leaf subcubic double stars `S_{2, 2}`, and **every** row or column host tree of
   `gammaFreeWitness6` is forced to have the exact edge set of `S_{2, 2}` and hence **at least `4`
   leaves** (`witness6_rowHostTree_leaves_ge_four`, `witness6_colHostTree_leaves_ge_four`).
-/

/-! ## Section 1: Cross-Module Bridges and General Order Dimension `HasDimLe` -/

section Bridges

private def npTreeToPi {m : Nat} (t : NPCompleteness.FinRootedTree m) :
    PlanarIntervals.FinRootedTree m where
  root := t.root
  parent := t.parent
  depth := t.depth
  depth_root := t.depth_root
  parent_root := t.parent_root
  depth_parent := t.depth_parent

private def piTreeToNp {m : Nat} (t : PlanarIntervals.FinRootedTree m) :
    NPCompleteness.FinRootedTree m where
  root := t.root
  parent := t.parent
  depth := t.depth
  depth_root := t.depth_root
  parent_root := t.parent_root
  depth_parent := t.depth_parent

private theorem iterParent_np_eq_pi {m : Nat} (t : NPCompleteness.FinRootedTree m) :
    ∀ (k : Nat) (x : Fin m),
      PlanarIntervals.iterParent (npTreeToPi t) k x = NPCompleteness.iterParent t k x
  | 0, _ => rfl
  | k + 1, x => iterParent_np_eq_pi t k (t.parent x)

private theorem anc_np_iff_pi {m : Nat} (t : NPCompleteness.FinRootedTree m) (a x : Fin m) :
    PlanarIntervals.anc (npTreeToPi t) a x ↔ NPCompleteness.anc t a x := by
  unfold PlanarIntervals.anc NPCompleteness.anc
  have hd : ∀ y, (npTreeToPi t).depth y = t.depth y := fun _ => rfl
  simp only [hd, iterParent_np_eq_pi]

private theorem root_np_iff_pi {m : Nat} (t : NPCompleteness.FinRootedTree m)
    (P : Fin m → Prop) (a : Fin m) :
    PlanarIntervals.Root (npTreeToPi t) P a ↔ NPCompleteness.Root t P a := by
  constructor
  · intro ⟨hm, hab, hp⟩
    refine ⟨hm, fun hx => (anc_np_iff_pi t _ _).mp (hab hx),
      fun hx h1 h2 => hp hx ((anc_np_iff_pi t _ _).mpr h1) ((anc_np_iff_pi t _ _).mpr h2)⟩
  · intro ⟨hm, hab, hp⟩
    refine ⟨hm, fun hx => (anc_np_iff_pi t _ _).mpr (hab hx),
      fun hx h1 h2 => hp hx ((anc_np_iff_pi t _ _).mp h1) ((anc_np_iff_pi t _ _).mp h2)⟩

private theorem finList_np_eq_pi : ∀ n : Nat, NPCompleteness.finList n = PlanarIntervals.finList n
  | 0 => rfl
  | n + 1 => by
    simp only [NPCompleteness.finList, PlanarIntervals.finList, finList_np_eq_pi n]

private theorem foldRowAnd_np_eq_pi {n : Nat} :
    ∀ (acc : Fin n → Bool) (rs : List (Fin n → Bool)),
      NPCompleteness.foldRowAnd acc rs = PlanarIntervals.foldRowAnd acc rs
  | acc, [] => rfl
  | acc, r :: rs => by
    simp only [NPCompleteness.foldRowAnd, PlanarIntervals.foldRowAnd]
    have hrow : NPCompleteness.rowAnd acc r = PlanarIntervals.rowAnd acc r := rfl
    rw [hrow, foldRowAnd_np_eq_pi _ rs]

theorem npIsIntentOf_iff_piIsIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (x : Fin nC → Bool) :
    NPCompleteness.IsIntentOf A x ↔ PlanarIntervals.IsIntentOf A x := by
  dsimp only [NPCompleteness.IsIntentOf, PlanarIntervals.IsIntentOf,
    NPCompleteness.IsIntent, PlanarIntervals.IsIntent]
  rw [finList_np_eq_pi]
  constructor <;>
  · rintro ⟨S, hsub, rfl⟩
    refine ⟨S, hsub, ?_⟩
    first | exact (foldRowAnd_np_eq_pi _ S).symm | exact foldRowAnd_np_eq_pi _ S

theorem npIsIntentCover_iff_piIsIntentCover {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (x y : Fin nC → Bool) :
    NPCompleteness.IsIntentCover A x y ↔ PlanarIntervals.IsIntentCover A x y := by
  have hbsub : ∀ a b : Fin nC → Bool,
      NPCompleteness.BoolStrictSub a b ↔ PlanarIntervals.BoolStrictSub a b :=
    fun _ _ => Iff.rfl
  dsimp only [NPCompleteness.IsIntentCover, PlanarIntervals.IsIntentCover]
  constructor
  · rintro ⟨hx, hy, hxy, hno⟩
    exact ⟨(npIsIntentOf_iff_piIsIntentOf A x).mp hx,
      (npIsIntentOf_iff_piIsIntentOf A y).mp hy,
      (hbsub x y).mp hxy,
      fun z hz h => hno z ((npIsIntentOf_iff_piIsIntentOf A z).mpr hz)
        ⟨(hbsub x z).mpr h.1, (hbsub z y).mpr h.2⟩⟩
  · rintro ⟨hx, hy, hxy, hno⟩
    exact ⟨(npIsIntentOf_iff_piIsIntentOf A x).mpr hx,
      (npIsIntentOf_iff_piIsIntentOf A y).mpr hy,
      (hbsub x y).mpr hxy,
      fun z hz h => hno z ((npIsIntentOf_iff_piIsIntentOf A z).mp hz)
        ⟨(hbsub x z).mp h.1, (hbsub z y).mp h.2⟩⟩

/-- Exact equivalence between `NPCompleteness.MatrixChainBags` and `PlanarIntervals.MatrixChainBags`. -/
theorem npMatrixChainBags_iff_piMatrixChainBags {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    NPCompleteness.MatrixChainBags A ↔ PlanarIntervals.MatrixChainBags A := by
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩
    refine ⟨m, npTreeToPi t, bag, rootOf, ?_, ?_, ?_⟩
    · intro x hx
      exact (root_np_iff_pi t _ _).mpr (hroot x ((npIsIntentOf_iff_piIsIntentOf A x).mpr hx))
    · intro x y hxy
      exact hcov x y ((npIsIntentCover_iff_piIsIntentCover A x y).mpr hxy)
    · intro b x y hx hy hbx hby
      exact hchain b x y
        ((npIsIntentOf_iff_piIsIntentOf A x).mpr hx)
        ((npIsIntentOf_iff_piIsIntentOf A y).mpr hy) hbx hby
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩
    have hpi : npTreeToPi (piTreeToNp t) = t := by cases t; rfl
    refine ⟨m, piTreeToNp t, bag, rootOf, ?_, ?_, ?_⟩
    · intro x hx
      apply (root_np_iff_pi (piTreeToNp t) _ _).mp
      rw [hpi]
      exact hroot x ((npIsIntentOf_iff_piIsIntentOf A x).mp hx)
    · intro x y hxy
      exact hcov x y ((npIsIntentCover_iff_piIsIntentCover A x y).mp hxy)
    · intro b x y hx hy hbx hby
      exact hchain b x y
        ((npIsIntentOf_iff_piIsIntentOf A x).mp hx)
        ((npIsIntentOf_iff_piIsIntentOf A y).mp hy) hbx hby

theorem npIsGammaFree_iff_piIsGammaFree {R C : Type} (inc : R → C → Bool)
    (rKey : R → Nat) (cKey : C → Nat) :
    NPCompleteness.IsGammaFree inc rKey cKey ↔ PlanarIntervals.IsGammaFree inc rKey cKey :=
  Iff.rfl

theorem npChordalBipartite_iff_piChordalBipartite {R C : Type} (inc : R → C → Bool) :
    NPCompleteness.ChordalBipartite inc ↔ PlanarIntervals.ChordalBipartite inc := by
  have hcyc : ∀ k i, NPCompleteness.cycNext k i = PlanarIntervals.cycNext k i := fun _ _ => rfl
  dsimp only [NPCompleteness.ChordalBipartite, PlanarIntervals.ChordalBipartite,
    NPCompleteness.BipartiteHole, PlanarIntervals.BipartiteHole]
  simp only [hcyc]

end Bridges

section OrderDimension

/-- Dushnik–Miller order dimension `≤ d` (`HasDimLe le d`): `(Fin q, le)` is the intersection of
`d` injective `Nat`-valued linear extensions. -/
def HasDimLe {q : Nat} (le : Fin q → Fin q → Bool) (d : Nat) : Prop :=
  ∃ r : Fin d → Fin q → Nat,
    (∀ (k : Fin d) (u v : Fin q), r k u = r k v → u = v) ∧
    ∀ u v : Fin q, le u v = decide (∀ k : Fin d, r k u ≤ r k v)

/-- Order embedding of `(Fin q, le)` into `(ℤ^d, ≤_prod)`. -/
def HasProductEmbedding {q : Nat} (le : Fin q → Fin q → Bool) (d : Nat) : Prop :=
  ∃ Φ : Fin d → Fin q → Int,
    ∀ u v : Fin q, le u v = true ↔ ∀ k : Fin d, Φ k u ≤ Φ k v

theorem hasDimLe_two_iff {q : Nat} (le : Fin q → Fin q → Bool) :
    HasDimLe le 2 ↔ PlanarIntervals.HasDimLeTwo le := by
  constructor
  · rintro ⟨r, hinj, hdec⟩
    let k0 : Fin 2 := ⟨0, by decide⟩
    let k1 : Fin 2 := ⟨1, by decide⟩
    refine ⟨r k0, r k1, hinj k0, hinj k1, fun u v => ?_⟩
    rw [hdec u v]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨h k0, h k1⟩, fun ⟨h0, h1⟩ ⟨k, hk⟩ => by
      match k, hk with
      | 0, _ => exact h0
      | 1, _ => exact h1⟩
  · rintro ⟨r₁, r₂, hinj₁, hinj₂, hdec⟩
    let r : Fin 2 → Fin q → Nat := fun k u => if k.val = 0 then r₁ u else r₂ u
    refine ⟨r, ?_, ?_⟩
    · intro ⟨k, hk⟩ u v heq
      match k, hk with
      | 0, _ => exact hinj₁ u v heq
      | 1, _ => exact hinj₂ u v heq
    · intro u v
      rw [hdec u v]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨h0, h1⟩ ⟨k, hk⟩ => by
        match k, hk with
        | 0, _ => exact h0
        | 1, _ => exact h1,
        fun h => ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩⟩

theorem hasDimLe_mono {q : Nat} {le : Fin q → Fin q → Bool} {d₁ d₂ : Nat}
    (hd1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) (h : HasDimLe le d₁) : HasDimLe le d₂ := by
  obtain ⟨r, hinj, hdec⟩ := h
  let k0 : Fin d₁ := ⟨0, hd1⟩
  let r' : Fin d₂ → Fin q → Nat := fun k u =>
    if hk : k.val < d₁ then r ⟨k.val, hk⟩ u else r k0 u
  refine ⟨r', ?_, ?_⟩
  · intro k u v heq
    dsimp only [r'] at heq
    split at heq
    · exact hinj _ u v heq
    · exact hinj k0 u v heq
  · intro u v
    rw [hdec u v]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hall k
      dsimp only [r']
      split
      · exact hall _
      · exact hall k0
    · intro hall k
      have hk := hall ⟨k.val, Nat.lt_of_lt_of_le k.isLt hle⟩
      dsimp only [r'] at hk
      rw [dif_pos k.isLt, dif_pos k.isLt] at hk
      exact hk

private theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | b :: bs, hnd => by
    rw [List.nodup_cons] at hnd
    dsimp only [List.filter]
    cases p b
    · exact nodup_filter_of_nodup p hnd.2
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_of_nodup p hnd.2⟩

private theorem filter_strict_subset_length {α : Type} [DecidableEq α]
    {p₁ p₂ : α → Bool} (himp : ∀ x, p₁ x = true → p₂ x = true) :
    ∀ {l : List α} {z : α}, l.Nodup → z ∈ l → p₁ z = false → p₂ z = true →
      (l.filter p₁).length < (l.filter p₂).length
  | [], _, _, hz, _, _ => nomatch hz
  | a :: as, z, hnd, hz, hp1z, hp2z => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hz with rfl | hzas
    · have hsub : ∀ x ∈ as.filter p₁, x ∈ as.filter p₂ := by
        intro x hx
        rw [List.mem_filter] at hx ⊢
        exact ⟨hx.1, himp x hx.2⟩
      have hle := NPCompleteness.nodup_length_le_of_subset
        (nodup_filter_of_nodup p₁ hnd.2) hsub
      simp only [List.filter, hp1z, hp2z, List.length_cons]
      omega
    · have ih := filter_strict_subset_length himp hnd.2 hzas hp1z hp2z
      simp only [List.filter]
      cases h1 : p₁ a <;> cases h2 : p₂ a
      · exact ih
      · simp only [List.length_cons]; omega
      · exfalso; rw [himp a h1] at h2; cases h2
      · simp only [List.length_cons]; omega

private def minIntList (f : Nat → Int) : List Nat → Int
  | [] => 0
  | [x] => f x
  | x :: y :: ys => min (f x) (minIntList f (y :: ys))

private theorem minIntList_le (f : Nat → Int) :
    ∀ (l : List Nat) (x : Nat), x ∈ l → minIntList f l ≤ f x
  | [], _, hx => nomatch hx
  | [a], x, hx => by
    rcases List.mem_cons.mp hx with rfl | hnil
    · exact Int.le_refl _
    · nomatch hnil
  | a :: b :: bs, x, hx => by
    dsimp only [minIntList]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (minIntList_le f (b :: bs) x hrest)

/-- **Constructive Product-Embedding Realizer Theorem (`hasDimLe_of_productEmbedding`)**:
Any coordinate order embedding `Φ : Fin d → Fin q → Int` of a finite poset
`(Fin q, le)` into `(ℤ^d, ≤_prod)` yields `HasDimLe le d`. -/
theorem hasDimLe_of_productEmbedding {q d : Nat} {le : Fin q → Fin q → Bool}
    (hp : PlanarIntervals.IsPoset le)
    (hemb : HasProductEmbedding le d) : HasDimLe le d := by
  obtain ⟨Φ, hΦ⟩ := hemb
  let downCard (u : Fin q) : Nat := ((PlanarIntervals.finList q).filter (fun w => le w u)).length
  let τ (u : Fin q) : Nat := downCard u * (q + 1) + u.val
  let M : Nat := (q + 1) * (q + 1) + 1
  have hdown_le : ∀ u : Fin q, downCard u ≤ q := by
    intro u
    have h1 : ((PlanarIntervals.finList q).filter (fun w => le w u)).length ≤
        (PlanarIntervals.finList q).length := List.length_filter_le _ _
    rw [PlanarIntervals.length_finList] at h1
    exact h1
  have hτ_lt_M : ∀ u : Fin q, τ u < M := by
    intro u
    have := hdown_le u
    have := u.isLt
    dsimp only [τ, M]
    have hmul : downCard u * (q + 1) ≤ q * (q + 1) := Nat.mul_le_mul_right (q + 1) (hdown_le u)
    have hqq : q * (q + 1) + u.val < (q + 1) * (q + 1) + 1 := by
      have : (q + 1) * (q + 1) = q * (q + 1) + (q + 1) := Nat.succ_mul q (q + 1)
      omega
    omega
  have hτ_inj : ∀ u v : Fin q, τ u = τ v → u = v := by
    intro u v heq
    have hu := u.isLt; have hv := v.isLt
    dsimp only [τ] at heq
    have hd_eq : downCard u = downCard v := by
      rcases Nat.lt_trichotomy (downCard u) (downCard v) with hlt | heqd | hgt
      · exfalso
        have h1 : (downCard u + 1) * (q + 1) ≤ downCard v * (q + 1) :=
          Nat.mul_le_mul_right (q + 1) hlt
        have h2 : (downCard u + 1) * (q + 1) = downCard u * (q + 1) + (q + 1) :=
          Nat.succ_mul (downCard u) (q + 1)
        omega
      · exact heqd
      · exfalso
        have h1 : (downCard v + 1) * (q + 1) ≤ downCard u * (q + 1) :=
          Nat.mul_le_mul_right (q + 1) hgt
        have h2 : (downCard v + 1) * (q + 1) = downCard v * (q + 1) + (q + 1) :=
          Nat.succ_mul (downCard v) (q + 1)
        omega
    rw [hd_eq] at heq
    exact Fin.ext (by omega)
  have hτ_strict : ∀ u v : Fin q, u ≠ v → le u v = true → τ u < τ v := by
    intro u v hne huv
    have hv_not : le v u = false := Bool.eq_false_iff.mpr fun hvu => hne (hp.antisymm u v huv hvu)
    have hlt_card : downCard u < downCard v :=
      filter_strict_subset_length (fun w hwu => hp.trans w u v hwu huv)
        (PlanarIntervals.nodup_finList q) (PlanarIntervals.mem_finList v) hv_not (hp.refl v)
    have hmul : (downCard u + 1) * (q + 1) ≤ downCard v * (q + 1) :=
      Nat.mul_le_mul_right (q + 1) hlt_card
    have := u.isLt
    dsimp only [τ]
    have hexp : (downCard u + 1) * (q + 1) = downCard u * (q + 1) + (q + 1) :=
      Nat.succ_mul (downCard u) (q + 1)
    omega
  let base (k : Fin d) : Int :=
    minIntList (fun idx => if h : idx < q then Φ k ⟨idx, h⟩ else 0) (List.range q)
  have hbase_le : ∀ (k : Fin d) (u : Fin q), base k ≤ Φ k u := by
    intro k u
    have hmem : u.val ∈ List.range q := List.mem_range.mpr u.isLt
    have hle := minIntList_le (fun idx => if h : idx < q then Φ k ⟨idx, h⟩ else 0)
      (List.range q) u.val hmem
    simpa [u.isLt] using hle
  let shiftΦ (k : Fin d) (u : Fin q) : Nat := (Φ k u - base k).toNat
  have hshift_iff : ∀ (k : Fin d) (u v : Fin q),
      shiftΦ k u ≤ shiftΦ k v ↔ Φ k u ≤ Φ k v := by
    intro k u v
    have hbu := hbase_le k u
    have hbv := hbase_le k v
    dsimp only [shiftΦ]
    omega
  let r (k : Fin d) (u : Fin q) : Nat := shiftΦ k u * M + τ u
  refine ⟨r, ?_, ?_⟩
  · intro k u v heq
    have h1 := hτ_lt_M u
    have h2 := hτ_lt_M v
    have hm : r k u % M = r k v % M := congrArg (· % M) heq
    dsimp only [r] at hm
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1,
        Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h2] at hm
    exact hτ_inj u v hm
  · intro u v
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hΦ u v]
    constructor
    · intro hall k
      by_cases huv : u = v
      · subst huv; exact Nat.le_refl _
      · have hle_uv : le u v = true := (hΦ u v).mpr hall
        have hτ_uv : τ u < τ v := hτ_strict u v huv hle_uv
        have hs : shiftΦ k u ≤ shiftΦ k v := (hshift_iff k u v).mpr (hall k)
        have hmul : shiftΦ k u * M ≤ shiftΦ k v * M := Nat.mul_le_mul_right M hs
        dsimp only [r]
        omega
    · intro hall k
      apply (hshift_iff k u v).mp
      have hrk := hall k
      dsimp only [r] at hrk
      have h1 := hτ_lt_M u
      have h2 := hτ_lt_M v
      exact Classical.byContradiction fun hgt => by
        have hs1 : shiftΦ k v + 1 ≤ shiftΦ k u := by omega
        have hmul : (shiftΦ k v + 1) * M ≤ shiftΦ k u * M := Nat.mul_le_mul_right M hs1
        have hexp : (shiftΦ k v + 1) * M = shiftΦ k v * M + M := Nat.succ_mul _ M
        omega

end OrderDimension

/-! ## Section 2: Host-Tree Metric, Geodesic Convexity, and Leaf-Distance Order Dimension -/

section LeafDimension

/-- Undirected shortest-path distance in a rooted tree `t`:
    `dist_T(x, y) = depth(x) + depth(y) - 2 * lcaDepth(x, y)`. -/
def treeDist {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y : Fin n) : Nat :=
  t.depth x + t.depth y - 2 * NPCompleteness.lcaDepth t x y

/-- Undirected edge adjacency in the underlying unrooted tree of `t`. -/
def treeAdj {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y : Fin n) : Bool :=
  decide (x ≠ y ∧ (t.parent x = y ∨ t.parent y = x))

/-- Undirected degree of vertex `v` in `t`. -/
def treeDeg {n : Nat} (t : NPCompleteness.FinRootedTree n) (v : Fin n) : Nat :=
  ((PlanarIntervals.finList n).filter (fun w => treeAdj t v w)).length

/-- Predicate that `v` is a leaf (degree `1`) of the underlying undirected tree of `t`. -/
def isTreeLeaf {n : Nat} (t : NPCompleteness.FinRootedTree n) (v : Fin n) : Prop :=
  treeDeg t v = 1

instance {n : Nat} (t : NPCompleteness.FinRootedTree n) (v : Fin n) :
    Decidable (isTreeLeaf t v) :=
  inferInstanceAs (Decidable (_ = _))

/-- Boolean subset `S : Fin n → Bool` is a rooted-subtree (connected) subset of `t`:
    either `S` is empty or `S` has a unique minimum-depth root `a` with `Root t S a`. -/
def IsTreeConvexSet {n : Nat} (t : NPCompleteness.FinRootedTree n) (S : Fin n → Bool) : Prop :=
  (∀ v : Fin n, S v = false) ∨ ∃ a : Fin n, NPCompleteness.Root t (fun v => S v = true) a

/-- Metric betweenness / geodesic path convexity in the undirected tree metric `treeDist`:
    for all `x, y ∈ S`, every vertex `z` with `dist(x, z) + dist(z, y) = dist(x, y)` lies in `S`. -/
def IsTreePathConvex {n : Nat} (t : NPCompleteness.FinRootedTree n) (S : Fin n → Bool) : Prop :=
  ∀ x y z : Fin n, S x = true → S y = true →
    treeDist t x z + treeDist t z y = treeDist t x y → S z = true

/-- Matrix `A` is row-tree-convex on column host tree `t` when every row induces a connected
    subtree of `t`. -/
def IsRowTreeConvex {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (t : NPCompleteness.FinRootedTree nC) : Prop :=
  ∀ i : Fin nR, IsTreeConvexSet t (A i)

/-- Matrix `A` is column-tree-convex on row host tree `t` when every column induces a connected
    subtree of `t`. -/
def IsColTreeConvex {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (t : NPCompleteness.FinRootedTree nR) : Prop :=
  ∀ j : Fin nC, IsTreeConvexSet t (fun i => A i j)

/-- Matrix `A` is bitree-convex on `(tCol, tRow)` when rows are `tCol`-convex and columns are
    `tRow`-convex. -/
def IsBitreeConvex {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (tCol : NPCompleteness.FinRootedTree nC) (tRow : NPCompleteness.FinRootedTree nR) : Prop :=
  IsRowTreeConvex A tCol ∧ IsColTreeConvex A tRow

theorem treeDist_self {n : Nat} (t : NPCompleteness.FinRootedTree n) (x : Fin n) :
    treeDist t x x = 0 := by
  unfold treeDist
  rw [NPCompleteness.lcaDepth_self]
  omega

theorem treeDist_symm {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y : Fin n) :
    treeDist t x y = treeDist t y x := by
  unfold treeDist
  rw [NPCompleteness.lcaDepth_symm t x y]
  omega

theorem treeAdj_irrefl {n : Nat} (t : NPCompleteness.FinRootedTree n) (x : Fin n) :
    treeAdj t x x = false := by
  unfold treeAdj
  exact decide_eq_false (fun h => h.1 rfl)

theorem treeAdj_symm {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y : Fin n) :
    treeAdj t x y = treeAdj t y x := by
  unfold treeAdj
  cases h : decide (x ≠ y ∧ (t.parent x = y ∨ t.parent y = x))
  · symm; refine decide_eq_false (fun hyx => of_decide_eq_false h ?_)
    exact ⟨hyx.1.symm, hyx.2.symm⟩
  · symm; refine decide_eq_true ?_
    have hxy := of_decide_eq_true h
    exact ⟨hxy.1.symm, hxy.2.symm⟩

private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: as, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_on f hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hab := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
    exact hnd.1 (hab ▸ hb)

/-- Every vertex in an `n`-vertex rooted tree has depth strictly less than `n`. -/
theorem depth_lt_card {n : Nat} (t : NPCompleteness.FinRootedTree n) (x : Fin n) :
    t.depth x < n := by
  let chain : List (Fin n) := (List.range (t.depth x + 1)).map (fun k => NPCompleteness.iterParent t k x)
  have hlen : chain.length = t.depth x + 1 := by
    dsimp only [chain]
    rw [List.length_map, List.length_range]
  have hnd : chain.Nodup := by
    refine nodup_map_of_inj_on (fun k => NPCompleteness.iterParent t k x) List.nodup_range ?_
    intro i hi j hj heq
    have hi_le : i ≤ t.depth x := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    have hj_le : j ≤ t.depth x := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    have hdi := NPCompleteness.depth_iterParent t i x
    have hdj := NPCompleteness.depth_iterParent t j x
    dsimp only at heq
    rw [heq] at hdi
    omega
  have hle := NPCompleteness.nodup_length_le_of_subset hnd
    (fun y _ => PlanarIntervals.mem_finList y)
  rw [hlen, PlanarIntervals.length_finList] at hle
  omega

theorem treeDist_lt_two_mul {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y : Fin n) :
    treeDist t x y < 2 * n := by
  have hx := depth_lt_card t x
  have hy := depth_lt_card t y
  unfold treeDist
  omega

/-- Geodesic path characterization in `FinRootedTree`:
    `dist(x, z) + dist(z, y) = dist(x, y)` iff `z` is a descendant of `lca(x, y)` and an
    ancestor of `x` or `y`. -/
theorem treeDist_add_eq_iff {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y z : Fin n) :
    treeDist t x z + treeDist t z y = treeDist t x y ↔
      ∃ c : Fin n, t.depth c = NPCompleteness.lcaDepth t x y ∧
        NPCompleteness.anc t c x ∧ NPCompleteness.anc t c y ∧
        NPCompleteness.anc t c z ∧ (NPCompleteness.anc t z x ∨ NPCompleteness.anc t z y) := by
  obtain ⟨c, hcd, hcx, hcy⟩ := NPCompleteness.lcaDepth_spec t x y
  have hlxy_x := NPCompleteness.lcaDepth_le_left t x y
  have hlxy_y := NPCompleteness.lcaDepth_le_right t x y
  have hlxz_x := NPCompleteness.lcaDepth_le_left t x z
  have hlxz_z := NPCompleteness.lcaDepth_le_right t x z
  have hlzy_z := NPCompleteness.lcaDepth_le_left t z y
  have hlzy_y := NPCompleteness.lcaDepth_le_right t z y
  constructor
  · intro heq
    unfold treeDist at heq
    have hsum : NPCompleteness.lcaDepth t x z + NPCompleteness.lcaDepth t z y =
        t.depth z + NPCompleteness.lcaDepth t x y := by omega
    have hultra := NPCompleteness.lcaDepth_ultrametric t x z y
    refine ⟨c, hcd, hcx, hcy, ?_⟩
    by_cases hcmp : NPCompleteness.lcaDepth t x z ≤ NPCompleteness.lcaDepth t z y
    · rw [Nat.min_eq_left hcmp] at hultra
      have hzy_eq : NPCompleteness.lcaDepth t z y = t.depth z := by omega
      have hcz_le : t.depth c ≤ t.depth z := by omega
      obtain ⟨w, hwd, hwz, hwy⟩ := NPCompleteness.lcaDepth_spec t z y
      have hw_eq_z : w = z := by
        refine NPCompleteness.anc_antisymm t hwz ?_
        have h1 : t.depth z ≤ t.depth w := by omega
        exact NPCompleteness.anc_along t (NPCompleteness.anc_refl t z) hwz h1
      have hzy : NPCompleteness.anc t z y := hw_eq_z ▸ hwy
      exact ⟨NPCompleteness.anc_along t hcy hzy hcz_le, Or.inr hzy⟩
    · have hcmp' : NPCompleteness.lcaDepth t z y ≤ NPCompleteness.lcaDepth t x z := by omega
      rw [Nat.min_eq_right hcmp'] at hultra
      have hxz_eq : NPCompleteness.lcaDepth t x z = t.depth z := by omega
      have hcz_le : t.depth c ≤ t.depth z := by omega
      obtain ⟨w, hwd, hwx, hwz⟩ := NPCompleteness.lcaDepth_spec t x z
      have hw_eq_z : w = z := by
        refine NPCompleteness.anc_antisymm t hwz ?_
        have h1 : t.depth z ≤ t.depth w := by omega
        exact NPCompleteness.anc_along t (NPCompleteness.anc_refl t z) hwz h1
      have hzx : NPCompleteness.anc t z x := hw_eq_z ▸ hwx
      exact ⟨NPCompleteness.anc_along t hcx hzx hcz_le, Or.inl hzx⟩
  · rintro ⟨c', hc'd, hc'x, hc'y, hc'z, hzx | hzy⟩
    · have hlxz : NPCompleteness.lcaDepth t x z = t.depth z :=
        Nat.le_antisymm hlxz_z
          (NPCompleteness.depth_le_lcaDepth_of_anc t hzx (NPCompleteness.anc_refl t z))
      have hlzy : NPCompleteness.lcaDepth t z y = NPCompleteness.lcaDepth t x y := by
        refine Nat.le_antisymm ?_ ?_
        · obtain ⟨w, hwd, hwz, hwy⟩ := NPCompleteness.lcaDepth_spec t z y
          have hwx := NPCompleteness.anc_trans t hwz hzx
          have := NPCompleteness.depth_le_lcaDepth_of_anc t hwx hwy
          omega
        · have := NPCompleteness.depth_le_lcaDepth_of_anc t hc'z hc'y
          omega
      unfold treeDist
      omega
    · have hlzy : NPCompleteness.lcaDepth t z y = t.depth z :=
        Nat.le_antisymm hlzy_z
          (NPCompleteness.depth_le_lcaDepth_of_anc t (NPCompleteness.anc_refl t z) hzy)
      have hlxz : NPCompleteness.lcaDepth t x z = NPCompleteness.lcaDepth t x y := by
        refine Nat.le_antisymm ?_ ?_
        · obtain ⟨w, hwd, hwx, hwz⟩ := NPCompleteness.lcaDepth_spec t x z
          have hwy := NPCompleteness.anc_trans t hwz hzy
          have := NPCompleteness.depth_le_lcaDepth_of_anc t hwx hwy
          omega
        · have := NPCompleteness.depth_le_lcaDepth_of_anc t hc'x hc'z
          omega
      unfold treeDist
      omega

private theorem exists_argmin_list {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, f m ≤ f x
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hnil
      · exact Nat.le_refl _
      · nomatch hnil⟩
  | a :: b :: bs, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_argmin_list f (List.cons_ne_nil b bs)
    by_cases hle : f a ≤ f m
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans hle (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmin x hx'

private theorem exists_argmax_list {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, f x ≤ f m
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hnil
      · exact Nat.le_refl _
      · nomatch hnil⟩
  | a :: b :: bs, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_argmax_list f (List.cons_ne_nil b bs)
    by_cases hge : f m ≤ f a
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax x hx') hge
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmax x hx'

/-- Rooted-subtree convexity (`IsTreeConvexSet`) is equivalent to undirected metric geodesic
    convexity (`IsTreePathConvex`). -/
theorem isTreeConvexSet_iff_pathConvex {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (S : Fin n → Bool) :
    IsTreeConvexSet t S ↔ IsTreePathConvex t S := by
  constructor
  · rintro (hemp | ⟨a, hroot⟩) x y z hx hy hpath
    · rw [hemp x] at hx; cases hx
    · obtain ⟨c, hcd, hcx, hcy, hcz, hzx | hzy⟩ := (treeDist_add_eq_iff t x y z).mp hpath
      · have hax : NPCompleteness.anc t a x := hroot.above hx
        have hay : NPCompleteness.anc t a y := hroot.above hy
        have hac_le : t.depth a ≤ t.depth c := by
          have := NPCompleteness.depth_le_lcaDepth_of_anc t hax hay
          omega
        have hac : NPCompleteness.anc t a c := NPCompleteness.anc_along t hax hcx hac_le
        have haz : NPCompleteness.anc t a z := NPCompleteness.anc_trans t hac hcz
        exact hroot.path hx haz hzx
      · have hax : NPCompleteness.anc t a x := hroot.above hx
        have hay : NPCompleteness.anc t a y := hroot.above hy
        have hac_le : t.depth a ≤ t.depth c := by
          have := NPCompleteness.depth_le_lcaDepth_of_anc t hax hay
          omega
        have hac : NPCompleteness.anc t a c := NPCompleteness.anc_along t hay hcy hac_le
        have haz : NPCompleteness.anc t a z := NPCompleteness.anc_trans t hac hcz
        exact hroot.path hy haz hzy
  · intro hpath
    let pts := (PlanarIntervals.finList n).filter (fun v => S v)
    by_cases hemp : pts = []
    · refine Or.inl (fun v => ?_)
      cases hv : S v
      · rfl
      · exfalso
        have hmem : v ∈ pts := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList v, hv⟩
        rw [hemp] at hmem; cases hmem
    · obtain ⟨a, ha_mem, ha_min⟩ := exists_argmin_list (fun v => t.depth v) hemp
      have haS : S a = true := (List.mem_filter.mp ha_mem).2
      refine Or.inr ⟨a, ⟨haS, ?_, ?_⟩⟩
      · intro x hxS
        obtain ⟨c, hcd, hca, hcx⟩ := NPCompleteness.lcaDepth_spec t a x
        have hon : treeDist t a c + treeDist t c x = treeDist t a x :=
          (treeDist_add_eq_iff t a x c).mpr
            ⟨c, hcd, hca, hcx, NPCompleteness.anc_refl t c, Or.inl hca⟩
        have hcS : S c = true := hpath a x c haS hxS hon
        have hc_mem : c ∈ pts := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList c, hcS⟩
        have hle1 : t.depth a ≤ t.depth c := ha_min c hc_mem
        have hca_eq : c = a :=
          NPCompleteness.anc_antisymm t hca
            (NPCompleteness.anc_along t (NPCompleteness.anc_refl t a) hca hle1)
        exact hca_eq ▸ hcx
      · intro x y hxS hay hyx
        have hax : NPCompleteness.anc t a x := NPCompleteness.anc_trans t hay hyx
        have hlax : t.depth a = NPCompleteness.lcaDepth t a x :=
          Nat.le_antisymm
            (NPCompleteness.depth_le_lcaDepth_of_anc t (NPCompleteness.anc_refl t a) hax)
            (NPCompleteness.lcaDepth_le_left t a x)
        have hon : treeDist t a y + treeDist t y x = treeDist t a x :=
          (treeDist_add_eq_iff t a x y).mpr
            ⟨a, hlax, NPCompleteness.anc_refl t a, hax, hay, Or.inr hyx⟩
        exact hpath a x y haS hxS hon

/-- Subtree convexity is closed under bitwise intersection (`rowAnd`). -/
theorem isTreeConvexSet_rowAnd {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {S₁ S₂ : Fin n → Bool} (h₁ : IsTreeConvexSet t S₁) (h₂ : IsTreeConvexSet t S₂) :
    IsTreeConvexSet t (PlanarIntervals.rowAnd S₁ S₂) := by
  let S := PlanarIntervals.rowAnd S₁ S₂
  by_cases hne : ∃ x₀ : Fin n, S x₀ = true
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : S₁ x₀ = true ∧ S₂ x₀ = true := by
      dsimp only [S, PlanarIntervals.rowAnd] at hx₀
      exact Bool.and_eq_true_iff.mp hx₀
    rcases h₁ with hemp1 | ⟨a₁, hr₁⟩
    · rw [hemp1 x₀] at hx₀'; cases hx₀'.1
    rcases h₂ with hemp2 | ⟨a₂, hr₂⟩
    · rw [hemp2 x₀] at hx₀'; cases hx₀'.2
    by_cases hle : t.depth a₁ ≤ t.depth a₂
    · obtain ⟨ha12, hS1_a2⟩ := NPCompleteness.enter hr₁ hr₂ ⟨x₀, hx₀'.1, hx₀'.2⟩ hle
      refine Or.inr ⟨a₂, ⟨?_, ?_, ?_⟩⟩
      · dsimp only [PlanarIntervals.rowAnd]
        exact Bool.and_eq_true_iff.mpr ⟨hS1_a2, hr₂.mem⟩
      · intro z hz
        dsimp only [PlanarIntervals.rowAnd] at hz
        exact hr₂.above (Bool.and_eq_true_iff.mp hz).2
      · intro z y hz hay hyz
        dsimp only [PlanarIntervals.rowAnd] at hz ⊢
        obtain ⟨hz1, hz2⟩ := Bool.and_eq_true_iff.mp hz
        exact Bool.and_eq_true_iff.mpr
          ⟨hr₁.path hz1 (NPCompleteness.anc_trans t ha12 hay) hyz,
           hr₂.path hz2 hay hyz⟩
    · have hle' : t.depth a₂ ≤ t.depth a₁ := by omega
      obtain ⟨ha21, hS2_a1⟩ := NPCompleteness.enter hr₂ hr₁ ⟨x₀, hx₀'.2, hx₀'.1⟩ hle'
      refine Or.inr ⟨a₁, ⟨?_, ?_, ?_⟩⟩
      · dsimp only [PlanarIntervals.rowAnd]
        exact Bool.and_eq_true_iff.mpr ⟨hr₁.mem, hS2_a1⟩
      · intro z hz
        dsimp only [PlanarIntervals.rowAnd] at hz
        exact hr₁.above (Bool.and_eq_true_iff.mp hz).1
      · intro z y hz hay hyz
        dsimp only [PlanarIntervals.rowAnd] at hz ⊢
        obtain ⟨hz1, hz2⟩ := Bool.and_eq_true_iff.mp hz
        exact Bool.and_eq_true_iff.mpr
          ⟨hr₁.path hz1 hay hyz,
           hr₂.path hz2 (NPCompleteness.anc_trans t ha21 hay) hyz⟩
  · refine Or.inl (fun v => ?_)
    cases hv : S v
    · exact hv
    · exact False.elim (hne ⟨v, hv⟩)

private theorem foldRowAnd_isTreeConvexSet {n : Nat} (t : NPCompleteness.FinRootedTree n) :
    ∀ (S : List (Fin n → Bool)) (acc : Fin n → Bool),
      (∀ r ∈ S, IsTreeConvexSet t r) → IsTreeConvexSet t acc →
      IsTreeConvexSet t (PlanarIntervals.foldRowAnd acc S)
  | [], _acc, _, hacc => hacc
  | r :: rs, acc, hS, hacc =>
    foldRowAnd_isTreeConvexSet t rs (PlanarIntervals.rowAnd acc r)
      (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      (isTreeConvexSet_rowAnd t hacc (hS r List.mem_cons_self))

private theorem piIntent_isTreeConvexSet_of_rowTreeConvex {nR nC : Nat}
    {A : Fin nR → Fin nC → Bool} {t : NPCompleteness.FinRootedTree nC}
    (hconv : IsRowTreeConvex A t) {U : Fin nC → Bool}
    (hU : PlanarIntervals.IsIntentOf A U) :
    IsTreeConvexSet t U := by
  obtain ⟨S, hSrows, rfl⟩ := hU
  have hall_top : IsTreeConvexSet t (fun _ : Fin nC => true) := by
    by_cases hn : nC = 0
    · exact Or.inl (fun v => Fin.elim0 (hn ▸ v))
    · exact Or.inr ⟨t.root, ⟨rfl, fun _ => NPCompleteness.anc_root t _, fun _ _ _ => rfl⟩⟩
  refine foldRowAnd_isTreeConvexSet t S (fun _ => true) ?_ hall_top
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hSrows r hr)
  exact hconv i

/-- Every concept intent of a row-tree-convex matrix `A` is itself a tree-convex subset of `t`. -/
theorem intent_isTreeConvexSet_of_rowTreeConvex {nR nC : Nat}
    {A : Fin nR → Fin nC → Bool} {t : NPCompleteness.FinRootedTree nC}
    (hconv : IsRowTreeConvex A t) {U : Fin nC → Bool}
    (hU : NPCompleteness.IsIntentOf A U) :
    IsTreeConvexSet t U :=
  piIntent_isTreeConvexSet_of_rowTreeConvex hconv ((npIsIntentOf_iff_piIsIntentOf A U).mp hU)

private theorem filter_unique_length {α : Type} (p : α → Bool) (a : α) :
    ∀ {l : List α}, l.Nodup → a ∈ l → (∀ w ∈ l, p w = true ↔ w = a) →
      (l.filter p).length = 1
  | [], _, ha, _ => nomatch ha
  | x :: xs, hnd, ha, hiff => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with heq | haxs
    · subst heq
      have hp_a : p a = true := (hiff a List.mem_cons_self).mpr rfl
      have hall_false : xs.filter p = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro w hw hpw
        have hwa : w = a := (hiff w (List.mem_cons_of_mem _ hw)).mp hpw
        exact hnd.1 (hwa ▸ hw)
      simp only [List.filter, hp_a, hall_false, List.length_singleton]
    · have hp_x : p x = false := by
        cases hpx : p x
        · rfl
        · exfalso
          have hxa : x = a := (hiff x List.mem_cons_self).mp hpx
          exact hnd.1 (hxa ▸ haxs)
      simp only [List.filter, hp_x]
      exact filter_unique_length p a hnd.2 haxs
        (fun w hw => hiff w (List.mem_cons_of_mem _ hw))

/-- A non-root vertex with no children in `t` has undirected degree `1` (`isTreeLeaf`). -/
theorem isTreeLeaf_of_nonroot_no_child {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {v : Fin n} (hv_ne : v ≠ t.root)
    (hno_child : ∀ w : Fin n, w ≠ t.root → t.parent w ≠ v) :
    isTreeLeaf t v := by
  unfold isTreeLeaf treeDeg
  refine filter_unique_length (fun w => treeAdj t v w) (t.parent v)
    (PlanarIntervals.nodup_finList n) (PlanarIntervals.mem_finList (t.parent v)) ?_
  intro w _
  unfold treeAdj
  constructor
  · intro hadj
    rcases (of_decide_eq_true hadj).2 with hpv | hpw
    · exact hpv.symm
    · exfalso
      by_cases hw_root : w = t.root
      · rw [hw_root, t.parent_root] at hpw
        exact hv_ne hpw.symm
      · exact hno_child w hw_root hpw
  · rintro rfl
    refine decide_eq_true ⟨?_, Or.inl rfl⟩
    intro heq
    have hdp := t.depth_parent v hv_ne
    rw [← heq] at hdp
    omega

/-- If `t.root` has a unique child `c₀`, then `t.root` has undirected degree `1` (`isTreeLeaf`). -/
theorem isTreeLeaf_root_of_unique_child {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {c₀ : Fin n} (hc₀_ne : c₀ ≠ t.root) (hc₀_par : t.parent c₀ = t.root)
    (huniq : ∀ w : Fin n, w ≠ t.root → t.parent w = t.root → w = c₀) :
    isTreeLeaf t t.root := by
  unfold isTreeLeaf treeDeg
  refine filter_unique_length (fun w => treeAdj t t.root w) c₀
    (PlanarIntervals.nodup_finList n) (PlanarIntervals.mem_finList c₀) ?_
  intro w _
  unfold treeAdj
  constructor
  · intro hadj
    obtain ⟨hne, hpar⟩ := of_decide_eq_true hadj
    rcases hpar with hpr | hpw
    · exfalso; rw [t.parent_root] at hpr; exact hne hpr
    · exact huniq w hne.symm hpw
  · rintro rfl
    exact decide_eq_true ⟨hc₀_ne.symm, Or.inr hc₀_par⟩

/-- Number of leaves (degree-`1` vertices) in the underlying undirected tree of `t`. -/
def leafCount {n : Nat} (t : NPCompleteness.FinRootedTree n) : Nat :=
  ((PlanarIntervals.finList n).filter (fun v => decide (isTreeLeaf t v))).length

/-- Helper: maximum-depth descendant of `u` in `t`; when `u ≠ t.root`, it is a leaf of `t`. -/
private theorem exists_leaf_descendant_of_nonroot {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {u : Fin n} (hu_ne : u ≠ t.root) :
    ∃ l : Fin n, NPCompleteness.anc t u l ∧ isTreeLeaf t l := by
  let desc := (PlanarIntervals.finList n).filter (fun x => decide (NPCompleteness.anc t u x))
  have hne : desc ≠ [] := by
    intro hemp
    have hu_mem : u ∈ desc :=
      List.mem_filter.mpr ⟨PlanarIntervals.mem_finList u, decide_eq_true (NPCompleteness.anc_refl t u)⟩
    rw [hemp] at hu_mem; cases hu_mem
  obtain ⟨l, hl_mem, hl_max⟩ := exists_argmax_list (fun x => t.depth x) hne
  have hul : NPCompleteness.anc t u l := of_decide_eq_true (List.mem_filter.mp hl_mem).2
  have hu_pos : 0 < t.depth u := by
    have hdp := t.depth_parent u hu_ne
    omega
  have hl_pos : 0 < t.depth l := Nat.lt_of_lt_of_le hu_pos hul.1
  have hl_ne : l ≠ t.root := fun hr => by rw [hr, t.depth_root] at hl_pos; omega
  refine ⟨l, hul, isTreeLeaf_of_nonroot_no_child t hl_ne ?_⟩
  intro w hw_ne hpw
  have hdp := t.depth_parent w hw_ne
  rw [hpw] at hdp
  have hlw : NPCompleteness.anc t l w := by
    refine ⟨by omega, ?_⟩
    have hdiff : t.depth w - t.depth l = 1 := by omega
    rw [hdiff]
    exact hpw
  have huw : NPCompleteness.anc t u w := NPCompleteness.anc_trans t hul hlw
  have hw_mem : w ∈ desc :=
    List.mem_filter.mpr ⟨PlanarIntervals.mem_finList w, decide_eq_true huw⟩
  have hle := hl_max w hw_mem
  omega

/-- Every rooted tree on `n ≥ 2` vertices has at least `2` leaves (`2 ≤ leafCount t`). -/
theorem two_le_leafCount {n : Nat} (t : NPCompleteness.FinRootedTree n) (hn : 2 ≤ n) :
    2 ≤ leafCount t := by
  have hex_nonroot : ∃ v : Fin n, v ≠ t.root := by
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    by_cases h0 : v0 = t.root
    · refine ⟨v1, fun h1 => ?_⟩
      have h01 : v0.val = v1.val := congrArg Fin.val (h0.trans h1.symm)
      dsimp only [v0, v1] at h01
      omega
    · exact ⟨v0, h0⟩
  obtain ⟨v_nr, hv_nr⟩ := hex_nonroot
  obtain ⟨l₁, hv_l1, hl₁_leaf⟩ := exists_leaf_descendant_of_nonroot t hv_nr
  have hl₁_pos : 0 < t.depth l₁ := by
    have := t.depth_parent v_nr hv_nr
    have := hv_l1.1
    omega
  let w₁ : Fin n := NPCompleteness.iterParent t (t.depth l₁ - 1) l₁
  have hw₁_depth : t.depth w₁ = 1 := by
    dsimp only [w₁]
    have := NPCompleteness.depth_iterParent t (t.depth l₁ - 1) l₁
    omega
  have hw₁_ne : w₁ ≠ t.root := fun hr => by rw [hr, t.depth_root] at hw₁_depth; omega
  have hw₁_par : t.parent w₁ = t.root := by
    have hdp := t.depth_parent w₁ hw₁_ne
    exact NPCompleteness.eq_root_of_depth_zero t (by omega)
  have hw₁_anc_l₁ : NPCompleteness.anc t w₁ l₁ := by
    refine ⟨by omega, ?_⟩
    rw [hw₁_depth]
  have htwo_distinct_leaves : ∃ l₂ : Fin n, l₂ ≠ l₁ ∧ isTreeLeaf t l₂ := by
    by_cases huniq : ∀ w : Fin n, w ≠ t.root → t.parent w = t.root → w = w₁
    · refine ⟨t.root, ?_, isTreeLeaf_root_of_unique_child t hw₁_ne hw₁_par huniq⟩
      intro heq; rw [← heq, t.depth_root] at hl₁_pos; omega
    · have hex_w2 : ∃ w₂ : Fin n, w₂ ≠ t.root ∧ t.parent w₂ = t.root ∧ w₂ ≠ w₁ := by
        let bad := (PlanarIntervals.finList n).filter
          (fun w => decide (w ≠ t.root ∧ t.parent w = t.root ∧ w ≠ w₁))
        cases hbad : bad with
        | nil =>
          exfalso; apply huniq
          intro w hw_ne hwp
          by_cases hww : w = w₁
          · exact hww
          · exfalso
            have hm : w ∈ bad := List.mem_filter.mpr
              ⟨PlanarIntervals.mem_finList w, decide_eq_true ⟨hw_ne, hwp, hww⟩⟩
            rw [hbad] at hm; cases hm
        | cons w₂ ws =>
          have hm : w₂ ∈ bad := by rw [hbad]; exact List.mem_cons_self
          exact ⟨w₂, of_decide_eq_true (List.mem_filter.mp hm).2⟩
      obtain ⟨w₂, hw₂_ne, hw₂_par, hw₂_ne_w₁⟩ := hex_w2
      have hw₂_depth : t.depth w₂ = 1 := by
        have hdp := t.depth_parent w₂ hw₂_ne
        rw [hw₂_par, t.depth_root] at hdp
        omega
      obtain ⟨l₂, hw₂_anc_l₂, hl₂_leaf⟩ := exists_leaf_descendant_of_nonroot t hw₂_ne
      refine ⟨l₂, ?_, hl₂_leaf⟩
      intro heq
      rw [heq] at hw₂_anc_l₂
      have hw₂1 : NPCompleteness.anc t w₂ w₁ :=
        NPCompleteness.anc_along t hw₂_anc_l₂ hw₁_anc_l₁ (by omega)
      have hw₁2 : NPCompleteness.anc t w₁ w₂ :=
        NPCompleteness.anc_along t hw₁_anc_l₁ hw₂_anc_l₂ (by omega)
      exact hw₂_ne_w₁ (NPCompleteness.anc_antisymm t hw₂1 hw₁2)
  obtain ⟨l₂, hl₂_ne, hl₂_leaf⟩ := htwo_distinct_leaves
  unfold leafCount
  have hsub : ∀ x ∈ [l₁, l₂],
      x ∈ (PlanarIntervals.finList n).filter (fun v => decide (isTreeLeaf t v)) := by
    intro x hx
    rcases List.mem_cons.mp hx with heq1 | hx'
    · subst heq1
      exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x, decide_eq_true hl₁_leaf⟩
    · rcases List.mem_cons.mp hx' with heq2 | hnil
      · subst heq2
        exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x, decide_eq_true hl₂_leaf⟩
      · cases hnil
  have hnd12 : ([l₁, l₂] : List (Fin n)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ⟨List.not_mem_nil, List.Pairwise.nil⟩⟩
    rcases List.mem_cons.mp hm with heq | hnil
    · exact hl₂_ne heq.symm
    · cases hnil
  have hle := NPCompleteness.nodup_length_le_of_subset hnd12 hsub
  simpa using hle

/-- Minimum of a non-empty list of natural numbers (returns `0` on `[]`). -/
def minNatList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | [x] => f x
  | x :: y :: ys => Nat.min (f x) (minNatList f (y :: ys))

private theorem minNatList_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (x : α), x ∈ l → minNatList f l ≤ f x
  | [], _, hx => nomatch hx
  | [a], x, hx => by
    rcases List.mem_cons.mp hx with rfl | hnil
    · exact Nat.le_refl _
    · nomatch hnil
  | a :: b :: bs, x, hx => by
    dsimp only [minNatList]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (minNatList_le f (b :: bs) x hx')

private theorem exists_mem_eq_minNatList {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, f x = minNatList f l
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self, rfl⟩
  | a :: b :: bs, _ => by
    obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_minNatList f (List.cons_ne_nil b bs)
    dsimp only [minNatList]
    by_cases hle : f a ≤ minNatList f (b :: bs)
    · exact ⟨a, List.mem_cons_self, (Nat.min_eq_left hle).symm⟩
    · have hle' : minNatList f (b :: bs) ≤ f a := by omega
      exact ⟨m, List.mem_cons_of_mem _ hm, hmeq.trans (Nat.min_eq_right hle').symm⟩

/-- Truncated set distance `dist_T(z, S)` in `Nat` (equals `2 * n + 1` when `S = ∅`). -/
def setDistBound {n : Nat} (t : NPCompleteness.FinRootedTree n) (z : Fin n)
    (S : Fin n → Bool) : Nat :=
  let pts := (PlanarIntervals.finList n).filter (fun v => S v)
  if pts = [] then 2 * n + 1
  else minNatList (fun v => treeDist t z v) pts

private theorem setDistBound_anti {n : Nat} (t : NPCompleteness.FinRootedTree n) (z : Fin n)
    {U V : Fin n → Bool} (hsub : PlanarIntervals.BoolSub U V) :
    setDistBound t z V ≤ setDistBound t z U := by
  unfold setDistBound
  let ptsU := (PlanarIntervals.finList n).filter (fun v => U v)
  let ptsV := (PlanarIntervals.finList n).filter (fun v => V v)
  change (if ptsV = [] then 2 * n + 1 else minNatList (fun v => treeDist t z v) ptsV) ≤
         (if ptsU = [] then 2 * n + 1 else minNatList (fun v => treeDist t z v) ptsU)
  by_cases hU : ptsU = []
  · rw [if_pos hU]
    by_cases hV : ptsV = []
    · rw [if_pos hV]; exact Nat.le_refl _
    · rw [if_neg hV]
      obtain ⟨v, _, hveq⟩ := exists_mem_eq_minNatList (fun v => treeDist t z v) hV
      have hlt := treeDist_lt_two_mul t z v
      omega
  · rw [if_neg hU]
    obtain ⟨u, hu_mem, hueq⟩ := exists_mem_eq_minNatList (fun v => treeDist t z v) hU
    have huU : U u = true := (List.mem_filter.mp hu_mem).2
    have huV : V u = true := hsub u huU
    have hu_memV : u ∈ ptsV := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList u, huV⟩
    have hV : ptsV ≠ [] := fun hemp => by rw [hemp] at hu_memV; cases hu_memV
    rw [if_neg hV, ← hueq]
    exact minNatList_le (fun v => treeDist t z v) ptsV u hu_memV

/-- **Key Leaf-Separation Lemma**: If `2 ≤ n` and `V` is a tree-convex subset of `t`, then for
    every subset `U : Fin n → Bool`, `U ⊆ V` holds iff `setDistBound t l V ≤ setDistBound t l U`
    for every leaf `l` of `t`. -/
theorem boolSub_iff_leaf_setDistBound {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (hn : 2 ≤ n) {U V : Fin n → Bool} (hV : IsTreeConvexSet t V) :
    PlanarIntervals.BoolSub U V ↔
      ∀ l : Fin n, isTreeLeaf t l → setDistBound t l V ≤ setDistBound t l U := by
  constructor
  · intro hsub l _
    exact setDistBound_anti t l hsub
  · intro hall u₀ hu₀U
    cases hu₀V : V u₀
    · exfalso
      have hsetDistU_le : ∀ l : Fin n, setDistBound t l U ≤ treeDist t l u₀ := by
        intro l
        unfold setDistBound
        let ptsU := (PlanarIntervals.finList n).filter (fun v => U v)
        have hu₀_mem : u₀ ∈ ptsU := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList u₀, hu₀U⟩
        have hneU : ptsU ≠ [] := fun hemp => by rw [hemp] at hu₀_mem; cases hu₀_mem
        rw [if_neg hneU]
        exact minNatList_le (fun v => treeDist t l v) ptsU u₀ hu₀_mem
      rcases hV with hempV | ⟨a, hrootV⟩
      · have hlc := two_le_leafCount t hn
        unfold leafCount at hlc
        let lvs := (PlanarIntervals.finList n).filter (fun v => decide (isTreeLeaf t v))
        cases hlvs : lvs with
        | nil =>
          change lvs.length ≥ 2 at hlc; rw [hlvs] at hlc; cases hlc
        | cons l _ =>
          have hm : l ∈ lvs := by rw [hlvs]; exact List.mem_cons_self
          have hl_leaf : isTreeLeaf t l := of_decide_eq_true (List.mem_filter.mp hm).2
          have hle := hall l hl_leaf
          have hV_val : setDistBound t l V = 2 * n + 1 := by
            unfold setDistBound
            have hemp_pts : (PlanarIntervals.finList n).filter (fun v => V v) = [] :=
              List.filter_eq_nil_iff.mpr (fun v _ hv => by rw [hempV v] at hv; cases hv)
            rw [if_pos hemp_pts]
          have hU_le := hsetDistU_le l
          have hlt := treeDist_lt_two_mul t l u₀
          omega
      · have hcontra_of_sep : (∃ l : Fin n, isTreeLeaf t l ∧
            ∀ v : Fin n, V v = true → treeDist t l u₀ < treeDist t l v) → False := by
          rintro ⟨l, hl_leaf, hsep⟩
          have hle := hall l hl_leaf
          have hU_le := hsetDistU_le l
          unfold setDistBound at hle
          let ptsV := (PlanarIntervals.finList n).filter (fun v => V v)
          have ha_mem : a ∈ ptsV :=
            List.mem_filter.mpr ⟨PlanarIntervals.mem_finList a, hrootV.mem⟩
          have hneV : ptsV ≠ [] := fun hemp => by rw [hemp] at ha_mem; cases ha_mem
          change (if ptsV = [] then 2 * n + 1 else minNatList (fun v => treeDist t l v) ptsV) ≤
            setDistBound t l U at hle
          rw [if_neg hneV] at hle
          obtain ⟨v_star, hv_mem, hv_eq⟩ := exists_mem_eq_minNatList (fun v => treeDist t l v) hneV
          have hvV : V v_star = true := (List.mem_filter.mp hv_mem).2
          have hlt := hsep v_star hvV
          omega
        apply hcontra_of_sep
        by_cases hu₀a : NPCompleteness.anc t u₀ a
        · have hdu_lt_da : t.depth u₀ < t.depth a := by
            have hle := hu₀a.1
            by_cases heq : t.depth u₀ = t.depth a
            · exfalso
              have hau₀ : NPCompleteness.anc t a u₀ :=
                NPCompleteness.anc_along t (NPCompleteness.anc_refl t a) hu₀a (by omega)
              have heq_v := NPCompleteness.anc_antisymm t hu₀a hau₀
              rw [heq_v, hrootV.mem] at hu₀V; cases hu₀V
            · omega
          let w : Fin n := NPCompleteness.iterParent t (t.depth a - (t.depth u₀ + 1)) a
          have hw_depth : t.depth w = t.depth u₀ + 1 := by
            dsimp only [w]
            have := NPCompleteness.depth_iterParent t (t.depth a - (t.depth u₀ + 1)) a
            omega
          have hwa : NPCompleteness.anc t w a := by
            refine ⟨by omega, ?_⟩
            rw [hw_depth]
          have hu₀w : NPCompleteness.anc t u₀ w :=
            NPCompleteness.anc_along t hu₀a hwa (by omega)
          have hex_leaf_outside : ∃ l : Fin n, isTreeLeaf t l ∧ ¬ NPCompleteness.anc t w l := by
            let w₁ : Fin n := NPCompleteness.iterParent t (t.depth w - 1) w
            have hw₁_depth : t.depth w₁ = 1 := by
              dsimp only [w₁]
              have := NPCompleteness.depth_iterParent t (t.depth w - 1) w
              omega
            have hw₁_ne : w₁ ≠ t.root := fun hr => by rw [hr, t.depth_root] at hw₁_depth; omega
            have hw₁_par : t.parent w₁ = t.root := by
              have hdp := t.depth_parent w₁ hw₁_ne
              exact NPCompleteness.eq_root_of_depth_zero t (by omega)
            have hw₁_anc_w : NPCompleteness.anc t w₁ w := by
              refine ⟨by omega, ?_⟩
              rw [hw₁_depth]
            by_cases huniq : ∀ y : Fin n, y ≠ t.root → t.parent y = t.root → y = w₁
            · refine ⟨t.root, isTreeLeaf_root_of_unique_child t hw₁_ne hw₁_par huniq, ?_⟩
              intro hwr
              have := hwr.1
              rw [t.depth_root] at this; omega
            · let bad := (PlanarIntervals.finList n).filter
                (fun y => decide (y ≠ t.root ∧ t.parent y = t.root ∧ y ≠ w₁))
              have hex_w2 : ∃ w₂ : Fin n, w₂ ≠ t.root ∧ t.parent w₂ = t.root ∧ w₂ ≠ w₁ := by
                cases hbad : bad with
                | nil =>
                  exfalso; apply huniq
                  intro y hy_ne hyp
                  by_cases hyw : y = w₁
                  · exact hyw
                  · exfalso
                    have hm : y ∈ bad := List.mem_filter.mpr
                      ⟨PlanarIntervals.mem_finList y, decide_eq_true ⟨hy_ne, hyp, hyw⟩⟩
                    rw [hbad] at hm; cases hm
                | cons w₂ _ =>
                  have hm : w₂ ∈ bad := by rw [hbad]; exact List.mem_cons_self
                  exact ⟨w₂, of_decide_eq_true (List.mem_filter.mp hm).2⟩
              obtain ⟨w₂, hw₂_ne, hw₂_par, hw₂_ne_w₁⟩ := hex_w2
              have hw₂_depth : t.depth w₂ = 1 := by
                have hdp := t.depth_parent w₂ hw₂_ne
                rw [hw₂_par, t.depth_root] at hdp; omega
              obtain ⟨l, hw₂_anc_l, hl_leaf⟩ := exists_leaf_descendant_of_nonroot t hw₂_ne
              refine ⟨l, hl_leaf, ?_⟩
              intro hwl
              have hw₁_anc_l : NPCompleteness.anc t w₁ l := NPCompleteness.anc_trans t hw₁_anc_w hwl
              have hw₂1 := NPCompleteness.anc_along t hw₂_anc_l hw₁_anc_l (by omega)
              have hw₁2 := NPCompleteness.anc_along t hw₁_anc_l hw₂_anc_l (by omega)
              exact hw₂_ne_w₁ (NPCompleteness.anc_antisymm t hw₂1 hw₁2)
          obtain ⟨l, hl_leaf, hnwl⟩ := hex_leaf_outside
          refine ⟨l, hl_leaf, fun v hvV => ?_⟩
          have hav : NPCompleteness.anc t a v := hrootV.above hvV
          have hwv : NPCompleteness.anc t w v := NPCompleteness.anc_trans t hwa hav
          have hu₀v : NPCompleteness.anc t u₀ v := NPCompleteness.anc_trans t hu₀w hwv
          have hdv_gt : t.depth u₀ < t.depth v := by
            have := hav.1
            omega
          have hlca_eq : NPCompleteness.lcaDepth t l v = NPCompleteness.lcaDepth t l u₀ := by
            refine Nat.le_antisymm ?_ ?_
            · obtain ⟨c, hcd, hcl, hcv⟩ := NPCompleteness.lcaDepth_spec t l v
              have hc_lt_w : t.depth c < t.depth w := by
                by_cases hge : t.depth w ≤ t.depth c
                · exfalso
                  have hwc : NPCompleteness.anc t w c := NPCompleteness.anc_along t hwv hcv hge
                  exact hnwl (NPCompleteness.anc_trans t hwc hcl)
                · omega
              have hcu₀ : NPCompleteness.anc t c u₀ :=
                NPCompleteness.anc_along t hcv hu₀v (by omega)
              have := NPCompleteness.depth_le_lcaDepth_of_anc t hcl hcu₀
              omega
            · obtain ⟨c, hcd, hcl, hcu₀⟩ := NPCompleteness.lcaDepth_spec t l u₀
              have hcv : NPCompleteness.anc t c v := NPCompleteness.anc_trans t hcu₀ hu₀v
              have := NPCompleteness.depth_le_lcaDepth_of_anc t hcl hcv
              omega
          have hlu₀_le_u₀ := NPCompleteness.lcaDepth_le_right t l u₀
          have hlu₀_le_l := NPCompleteness.lcaDepth_le_left t l u₀
          unfold treeDist
          omega
        · have hu₀_ne_root : u₀ ≠ t.root := fun hr => hu₀a (hr ▸ NPCompleteness.anc_root t a)
          obtain ⟨l, hu₀l, hl_leaf⟩ := exists_leaf_descendant_of_nonroot t hu₀_ne_root
          refine ⟨l, hl_leaf, fun v hvV => ?_⟩
          have hav : NPCompleteness.anc t a v := hrootV.above hvV
          have hlca_lt : NPCompleteness.lcaDepth t l v < t.depth u₀ := by
            obtain ⟨c, hcd, hcl, hcv⟩ := NPCompleteness.lcaDepth_spec t l v
            by_cases hge : t.depth u₀ ≤ t.depth c
            · exfalso
              have hu₀c : NPCompleteness.anc t u₀ c := NPCompleteness.anc_along t hu₀l hcl hge
              have hu₀v : NPCompleteness.anc t u₀ v := NPCompleteness.anc_trans t hu₀c hcv
              by_cases hle_au : t.depth a ≤ t.depth u₀
              · have hau₀ : NPCompleteness.anc t a u₀ := NPCompleteness.anc_along t hav hu₀v hle_au
                have hu₀_in : V u₀ = true := hrootV.path hvV hau₀ hu₀v
                rw [hu₀_in] at hu₀V; cases hu₀V
              · have hu₀a' : NPCompleteness.anc t u₀ a :=
                  NPCompleteness.anc_along t hu₀v hav (by omega)
                exact hu₀a hu₀a'
            · omega
          have hl_u₀ : NPCompleteness.lcaDepth t l u₀ = t.depth u₀ :=
            Nat.le_antisymm (NPCompleteness.lcaDepth_le_right t l u₀)
              (NPCompleteness.depth_le_lcaDepth_of_anc t hu₀l (NPCompleteness.anc_refl t u₀))
          have hlv_le_v := NPCompleteness.lcaDepth_le_right t l v
          have hdu₀_le_dl := hu₀l.1
          unfold treeDist
          omega
    · rfl

/-- **Master Theorem 1a (Leaf-Distance Order-Dimension Theorem, Row-Convex Form)**:
    If `A : Fin nR → Fin nC → Bool` (`2 ≤ nC`) is row-tree-convex on `t`, then the concept
    intent lattice `(IntentIdx A, intentPosetLe A)` of `A` has Dushnik–Miller order dimension
    at most `leafCount t`. -/
theorem rowTreeConvex_intent_dim_le_leaves {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC) (hnC : 2 ≤ nC)
    (hconv : IsRowTreeConvex A t) :
    HasDimLe (PlanarIntervals.intentPosetLe A) (leafCount t) := by
  let leaves := (PlanarIntervals.finList nC).filter (fun v => decide (isTreeLeaf t v))
  let leafAt (k : Fin (leafCount t)) : Fin nC := leaves[k.val]'k.isLt
  refine hasDimLe_of_productEmbedding (PlanarIntervals.intentPoset_isPoset A)
    ⟨fun k u => -((setDistBound t (leafAt k) (PlanarIntervals.intentAt A u) : Int)), ?_⟩
  intro u v
  have hV_conv : IsTreeConvexSet t (PlanarIntervals.intentAt A v) :=
    piIntent_isTreeConvexSet_of_rowTreeConvex hconv (PlanarIntervals.intentAt_isIntentOf A v)
  rw [PlanarIntervals.intentPosetLe_iff, boolSub_iff_leaf_setDistBound t hnC hV_conv]
  constructor
  · intro hall k
    have hmem : leafAt k ∈ leaves := List.getElem_mem k.isLt
    have hleaf : isTreeLeaf t (leafAt k) := of_decide_eq_true (List.mem_filter.mp hmem).2
    have hle := hall (leafAt k) hleaf
    dsimp only
    omega
  · intro hall l hl_leaf
    have hmem : l ∈ leaves :=
      List.mem_filter.mpr ⟨PlanarIntervals.mem_finList l, decide_eq_true hl_leaf⟩
    obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hmem
    have hle := hall ⟨idx, hlt⟩
    dsimp only [leafAt] at hle
    rw [hget] at hle
    omega

/-- **Master Theorem 1b (Leaf-Distance Order-Dimension Theorem, Column-Convex Form)**:
    If `A : Fin nR → Fin nC → Bool` (`2 ≤ nR`) is column-tree-convex on `t`, then by Galois
    extent duality the concept intent lattice of `A` also has order dimension at most
    `leafCount t`. -/
theorem colTreeConvex_intent_dim_le_leaves {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nR) (hnR : 2 ≤ nR)
    (hconv : IsColTreeConvex A t) :
    HasDimLe (PlanarIntervals.intentPosetLe A) (leafCount t) := by
  let leaves := (PlanarIntervals.finList nR).filter (fun v => decide (isTreeLeaf t v))
  let leafAt (k : Fin (leafCount t)) : Fin nR := leaves[k.val]'k.isLt
  refine hasDimLe_of_productEmbedding (PlanarIntervals.intentPoset_isPoset A)
    ⟨fun k u => ((setDistBound t (leafAt k)
      (PlanarIntervals.extentOf A (PlanarIntervals.intentAt A u)) : Int)), ?_⟩
  intro u v
  have hAt : IsRowTreeConvex (PlanarIntervals.transposeMatrix A) t := hconv
  have hU_ext_conv : IsTreeConvexSet t
      (PlanarIntervals.extentOf A (PlanarIntervals.intentAt A u)) :=
    piIntent_isTreeConvexSet_of_rowTreeConvex hAt
      (PlanarIntervals.isIntentOf_transpose_extent A (PlanarIntervals.intentAt A u))
  rw [PlanarIntervals.intentPosetLe_iff,
      PlanarIntervals.extentOf_sub_iff A
        (PlanarIntervals.intentAt_isIntentOf A u)
        (PlanarIntervals.intentAt_isIntentOf A v),
      boolSub_iff_leaf_setDistBound t hnR hU_ext_conv]
  constructor
  · intro hall k
    have hmem : leafAt k ∈ leaves := List.getElem_mem k.isLt
    have hleaf : isTreeLeaf t (leafAt k) := of_decide_eq_true (List.mem_filter.mp hmem).2
    have hle := hall (leafAt k) hleaf
    dsimp only
    omega
  · intro hall l hl_leaf
    have hmem : l ∈ leaves :=
      List.mem_filter.mpr ⟨PlanarIntervals.mem_finList l, decide_eq_true hl_leaf⟩
    obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hmem
    have hle := hall ⟨idx, hlt⟩
    dsimp only [leafAt] at hle
    rw [hget] at hle
    omega

/-- **Corollary 1c (2-Leaf / Path Host-Tree Dichotomy Base)**:
    Every matrix row-tree-convex on a host tree with at most `2` leaves (`leafCount t ≤ 2`)
    admits chain bags (`MatrixChainBags A`), recovering the interval-matrix theorem. -/
theorem twoLeaf_rowTreeConvex_hasChainBags {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC) (hnC : 2 ≤ nC)
    (hconv : IsRowTreeConvex A t) (hleaves : leafCount t ≤ 2) :
    NPCompleteness.MatrixChainBags A := by
  rw [npMatrixChainBags_iff_piMatrixChainBags,
      PlanarIntervals.matrixChainBags_iff_intentPosetChainBags,
      PlanarIntervals.posetChainBags_iff_peo]
  have hdim_lc := rowTreeConvex_intent_dim_le_leaves A t hnC hconv
  have hlc_ge : 1 ≤ leafCount t := Nat.le_trans (by decide : 1 ≤ 2) (two_le_leafCount t hnC)
  have hdim2 : HasDimLe (PlanarIntervals.intentPosetLe A) 2 :=
    hasDimLe_mono hlc_ge hleaves hdim_lc
  exact PlanarIntervals.dim2_lattice_hasPEOSandwich
    (PlanarIntervals.intentPoset_isLattice A)
    ((hasDimLe_two_iff _).mp hdim2)

/-- **Corollary 1d (2-Leaf Column Host-Tree Dichotomy Base)**:
    Every matrix column-tree-convex on a host tree with at most `2` leaves (`leafCount t ≤ 2`)
    admits chain bags (`MatrixChainBags A`). -/
theorem twoLeaf_colTreeConvex_hasChainBags {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nR) (hnR : 2 ≤ nR)
    (hconv : IsColTreeConvex A t) (hleaves : leafCount t ≤ 2) :
    NPCompleteness.MatrixChainBags A := by
  rw [npMatrixChainBags_iff_piMatrixChainBags, ← PlanarIntervals.matrixChainBags_transpose_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags]
  exact twoLeaf_rowTreeConvex_hasChainBags (PlanarIntervals.transposeMatrix A) t hnR hconv hleaves

end LeafDimension

/-! ## Section 3: Star-Crown Sharpness & Exact 3-Leaf Dichotomy Boundary

For every `ℓ ≥ 2`, the `(ℓ + 1)`-vertex star tree `starTree ℓ = K_{1,ℓ}` (hub `0` and
pendant leaves `1, …, ℓ`) has diameter `2` (`treeDist ≤ 2`) and `leafCount = ℓ`.
The `ℓ × (ℓ + 1)` star-crown matrix `starCrownMatrix ℓ` (`M[i, j] = (j ≠ i + 1)`) is
row-tree-convex on `starTree ℓ`, has concept-intent lattice isomorphic to `B_ℓ`, and
realizes the standard example `S_ℓ`, proving:
1. Exact order dimension `dim(L(starCrownMatrix ℓ)) = ℓ` (`HasDimLe _ ℓ` and `¬ HasDimLe _ d` for `d < ℓ`).
2. Failure of chain bags at `ℓ = 3`: `¬ NPCompleteness.MatrixChainBags (starCrownMatrix 3)`,
   establishing `leafCount ≤ 2` vs `leafCount ≥ 3` as the exact tractable/intractable boundary
   for host-tree leaf count (`K_{1,2}` path vs `K_{1,3}` claw). -/

section StarCrownSharpness

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at hnd
    refine ⟨fun hm => ?_, nodup_map_of_inj hf hnd.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    exact hnd.1 (hf y x hfy ▸ hy)

/-- Star rooted tree `K_{1,ℓ}` on `Fin (ℓ + 1)` with hub `0` as root and `1, …, ℓ` at depth `1`. -/
def starTree (ℓ : Nat) : NPCompleteness.FinRootedTree (ℓ + 1) where
  root := ⟨0, Nat.zero_lt_succ ℓ⟩
  parent := fun _ => ⟨0, Nat.zero_lt_succ ℓ⟩
  depth := fun v => if v.val = 0 then 0 else 1
  depth_root := by simp
  parent_root := rfl
  depth_parent := fun x hx => by
    have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
    simp [hx0]

/-- Every pair of vertices in `starTree ℓ` has tree distance at most `2` (diameter `≤ 2`). -/
theorem starTree_diam_le_two (ℓ : Nat) (x y : Fin (ℓ + 1)) :
    treeDist (starTree ℓ) x y ≤ 2 := by
  have hx : (starTree ℓ).depth x ≤ 1 := by
    dsimp [starTree]
    split <;> omega
  have hy : (starTree ℓ).depth y ≤ 1 := by
    dsimp [starTree]
    split <;> omega
  dsimp [treeDist]
  omega

/-- For `ℓ ≥ 2`, the leaves of `starTree ℓ` are precisely the `ℓ` non-hub vertices `v.val ≠ 0`. -/
theorem starTree_leaf_iff {ℓ : Nat} (hℓ : 2 ≤ ℓ) (v : Fin (ℓ + 1)) :
    isTreeLeaf (starTree ℓ) v ↔ v.val ≠ 0 := by
  let r0 : Fin (ℓ + 1) := ⟨0, Nat.zero_lt_succ ℓ⟩
  constructor
  · intro hleaf hv0
    have hv : v = r0 := Fin.ext hv0
    subst hv
    let w1 : Fin (ℓ + 1) := ⟨1, by omega⟩
    let w2 : Fin (ℓ + 1) := ⟨2, by omega⟩
    let nbrs := (PlanarIntervals.finList (ℓ + 1)).filter (fun w => treeAdj (starTree ℓ) r0 w)
    have hw1 : w1 ∈ nbrs := by
      refine List.mem_filter.mpr ⟨PlanarIntervals.mem_finList w1, decide_eq_true ⟨?_, Or.inr rfl⟩⟩
      intro h; have hv1 := congrArg Fin.val h; simp [r0, w1] at hv1
    have hw2 : w2 ∈ nbrs := by
      refine List.mem_filter.mpr ⟨PlanarIntervals.mem_finList w2, decide_eq_true ⟨?_, Or.inr rfl⟩⟩
      intro h; have hv2 := congrArg Fin.val h; simp [r0, w2] at hv2
    have hsub : ([w1, w2] : List (Fin (ℓ + 1))) ⊆ nbrs := by
      intro z hz
      rcases List.mem_cons.mp hz with heq | hz'
      · subst heq; exact hw1
      · rcases List.mem_cons.mp hz' with heq | hnil
        · subst heq; exact hw2
        · cases hnil
    have hnd : ([w1, w2] : List (Fin (ℓ + 1))).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ⟨List.not_mem_nil, List.Pairwise.nil⟩⟩
      rcases List.mem_cons.mp hm with heq | hnil
      · have hv12 := congrArg Fin.val heq
        simp [w1, w2] at hv12
      · cases hnil
    have hge2 := NPCompleteness.nodup_length_le_of_subset hnd hsub
    dsimp [isTreeLeaf, treeDeg] at hleaf
    dsimp [nbrs] at hge2
    simp at hge2
    omega
  · intro hv0
    have hv_ne : v ≠ (starTree ℓ).root := fun h => hv0 (congrArg Fin.val h)
    exact isTreeLeaf_of_nonroot_no_child (starTree ℓ) hv_ne (fun _ _ hpw => hv_ne hpw.symm)

/-- For `ℓ ≥ 2`, `starTree ℓ` has exactly `ℓ` leaves (`leafCount (starTree ℓ) = ℓ`). -/
theorem leafCount_starTree {ℓ : Nat} (hℓ : 2 ≤ ℓ) :
    leafCount (starTree ℓ) = ℓ := by
  let emb : Fin ℓ → Fin (ℓ + 1) := fun i => ⟨i.val + 1, by omega⟩
  let L1 : List (Fin (ℓ + 1)) := (PlanarIntervals.finList ℓ).map emb
  let leaves := (PlanarIntervals.finList (ℓ + 1)).filter
    (fun v => decide (isTreeLeaf (starTree ℓ) v))
  have hnd1 : L1.Nodup := by
    refine nodup_map_of_inj (fun a b hab => ?_) (PlanarIntervals.nodup_finList ℓ)
    have hv := congrArg Fin.val hab
    exact Fin.ext (by dsimp [emb] at hv; omega)
  have hnd2 : leaves.Nodup := (PlanarIntervals.nodup_finList (ℓ + 1)).filter _
  have hsub1 : L1 ⊆ leaves := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    refine List.mem_filter.mpr ⟨PlanarIntervals.mem_finList _, ?_⟩
    exact decide_eq_true ((starTree_leaf_iff hℓ (emb i)).mpr (by dsimp [emb]; omega))
  have hsub2 : leaves ⊆ L1 := by
    intro v hv
    have hleaf : isTreeLeaf (starTree ℓ) v := of_decide_eq_true (List.mem_filter.mp hv).2
    have hv0 : v.val ≠ 0 := (starTree_leaf_iff hℓ v).mp hleaf
    refine List.mem_map.mpr ⟨⟨v.val - 1, by omega⟩, PlanarIntervals.mem_finList _, ?_⟩
    exact Fin.ext (by dsimp [emb]; omega)
  have hle1 := NPCompleteness.nodup_length_le_of_subset hnd1 hsub1
  have hle2 := NPCompleteness.nodup_length_le_of_subset hnd2 hsub2
  have hlen1 : L1.length = ℓ := by simp [L1, PlanarIntervals.length_finList]
  dsimp [leafCount]
  dsimp [leaves] at hle1 hle2
  omega

/-- The `ℓ × (ℓ + 1)` star-crown matrix: row `i` contains the hub `0` and all leaves except `i + 1`. -/
def starCrownMatrix (ℓ : Nat) : Fin ℓ → Fin (ℓ + 1) → Bool :=
  fun i j => decide (j.val ≠ i.val + 1)

/-- Every row of `starCrownMatrix ℓ` is a connected subtree of `starTree ℓ` rooted at hub `0`. -/
theorem starCrownMatrix_rowTreeConvex (ℓ : Nat) :
    IsRowTreeConvex (starCrownMatrix ℓ) (starTree ℓ) := by
  intro i
  right
  refine ⟨(starTree ℓ).root, ⟨by simp [starCrownMatrix, starTree],
    fun _ => NPCompleteness.anc_root (starTree ℓ) _, ?_⟩⟩
  intro x y hx _ hanc_yx
  by_cases hy0 : y.val = 0
  · have hyr : y = ⟨0, Nat.zero_lt_succ ℓ⟩ := Fin.ext hy0
    subst hyr
    simp [starCrownMatrix]
  · have hdy : (starTree ℓ).depth y = 1 := by simp [starTree, hy0]
    have hdx : (starTree ℓ).depth x ≤ 1 := by dsimp [starTree]; split <;> omega
    rcases hanc_yx with ⟨hle, hit⟩
    have h0 : (starTree ℓ).depth x - (starTree ℓ).depth y = 0 := by omega
    rw [h0] at hit
    dsimp [NPCompleteness.iterParent] at hit
    rwa [← hit]

/-- **Upper Bound (`dim ≤ ℓ`)**: For `ℓ ≥ 2`, `L(starCrownMatrix ℓ)` has order dimension `≤ ℓ`. -/
theorem starCrownMatrix_hasDimLe {ℓ : Nat} (hℓ : 2 ≤ ℓ) :
    HasDimLe (PlanarIntervals.intentPosetLe (starCrownMatrix ℓ)) ℓ := by
  have h := rowTreeConvex_intent_dim_le_leaves
    (starCrownMatrix ℓ) (starTree ℓ) (by omega) (starCrownMatrix_rowTreeConvex ℓ)
  rwa [leafCount_starTree hℓ] at h

/-- Lower standard-example intent `{0, i + 1}` of `starCrownMatrix ℓ`. -/
def crownLower (ℓ : Nat) (i : Fin ℓ) : Fin (ℓ + 1) → Bool :=
  fun j => decide (j.val = 0 ∨ j.val = i.val + 1)

/-- Upper standard-example intent `Fin (ℓ + 1) \ {i + 1}` of `starCrownMatrix ℓ`. -/
def crownUpper (ℓ : Nat) (i : Fin ℓ) : Fin (ℓ + 1) → Bool :=
  starCrownMatrix ℓ i

private theorem crownUpper_isIntent (ℓ : Nat) (i : Fin ℓ) :
    PlanarIntervals.IsIntentOf (starCrownMatrix ℓ) (crownUpper ℓ i) := by
  refine ⟨[starCrownMatrix ℓ i], ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hnil
    · exact List.mem_map.mpr ⟨i, PlanarIntervals.mem_finList i, rfl⟩
    · cases hnil
  · funext j
    simp [crownUpper, PlanarIntervals.foldRowAnd, PlanarIntervals.rowAnd]

private theorem crownLower_isIntent (ℓ : Nat) (i : Fin ℓ) :
    PlanarIntervals.IsIntentOf (starCrownMatrix ℓ) (crownLower ℓ i) := by
  let idxs := (PlanarIntervals.finList ℓ).filter (fun k : Fin ℓ => decide (k ≠ i))
  let S := idxs.map (starCrownMatrix ℓ)
  refine ⟨S, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨k, PlanarIntervals.mem_finList k, rfl⟩
  · funext j
    suffices hiff : crownLower ℓ i j = true ↔ PlanarIntervals.foldRowAnd (fun _ => true) S j = true from
      (Bool.eq_iff_iff.mpr hiff).symm
    rw [PlanarIntervals.foldRowAnd_eq_true_iff]
    constructor
    · intro hj
      have hj' : j.val = 0 ∨ j.val = i.val + 1 := of_decide_eq_true hj
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hr
      have hk_ne : k ≠ i := of_decide_eq_true (List.mem_filter.mp hk_mem).2
      dsimp [starCrownMatrix]
      apply decide_eq_true
      rcases hj' with h0 | hi1
      · omega
      · intro heq
        apply hk_ne
        exact Fin.ext (by omega)
    · intro ⟨_, hall⟩
      dsimp [crownLower]
      apply decide_eq_true
      by_cases hj0 : j.val = 0
      · exact Or.inl hj0
      · right
        let k : Fin ℓ := ⟨j.val - 1, by omega⟩
        by_cases hki : k = i
        · have hkv : k.val = i.val := congrArg Fin.val hki
          dsimp [k] at hkv
          omega
        · exfalso
          have hk_mem : k ∈ idxs :=
            List.mem_filter.mpr ⟨PlanarIntervals.mem_finList k, decide_eq_true hki⟩
          have hr_mem : starCrownMatrix ℓ k ∈ S := List.mem_map.mpr ⟨k, hk_mem, rfl⟩
          have htrue := hall _ hr_mem
          have hne : j.val ≠ k.val + 1 := of_decide_eq_true htrue
          apply hne
          dsimp [k]
          omega

private theorem crownLower_sub_crownUpper_iff {ℓ : Nat} (i k : Fin ℓ) :
    PlanarIntervals.BoolSub (crownLower ℓ i) (crownUpper ℓ k) ↔ i ≠ k := by
  constructor
  · intro hsub heq
    subst heq
    have h1 : crownLower ℓ i ⟨i.val + 1, by omega⟩ = true := by
      simp [crownLower]
    have h2 := hsub ⟨i.val + 1, by omega⟩ h1
    simp [crownUpper, starCrownMatrix] at h2
  · intro hne j hj
    have hj' : j.val = 0 ∨ j.val = i.val + 1 := of_decide_eq_true hj
    dsimp [crownUpper, starCrownMatrix]
    apply decide_eq_true
    rcases hj' with h0 | hi1
    · omega
    · intro heq
      apply hne
      exact Fin.ext (by omega)

/-- **Theorem 2a (Sharpness of the Leaf-Dimension Bound)**:
    For every `ℓ ≥ 2` and every `d < ℓ`, `L(starCrownMatrix ℓ)` does NOT have order
    dimension `≤ d` (`¬ HasDimLe (intentPosetLe (starCrownMatrix ℓ)) d`).
    Combined with `starCrownMatrix_hasDimLe`, the concept-intent lattice of `starCrownMatrix ℓ`
    has exact Dushnik–Miller order dimension `ℓ = leafCount (starTree ℓ)`. -/
theorem starCrownMatrix_not_hasDimLe_of_lt {ℓ d : Nat} (_hℓ : 2 ≤ ℓ) (hd : d < ℓ) :
    ¬ HasDimLe (PlanarIntervals.intentPosetLe (starCrownMatrix ℓ)) d := by
  rintro ⟨r, _hr_inj, hr_iff⟩
  have hlo : ∀ i : Fin ℓ, ∃ u : PlanarIntervals.IntentIdx (starCrownMatrix ℓ),
      PlanarIntervals.intentAt (starCrownMatrix ℓ) u = crownLower ℓ i :=
    fun i => PlanarIntervals.exists_intentIdx_of_isIntentOf _ (crownLower_isIntent ℓ i)
  have hhi : ∀ i : Fin ℓ, ∃ v : PlanarIntervals.IntentIdx (starCrownMatrix ℓ),
      PlanarIntervals.intentAt (starCrownMatrix ℓ) v = crownUpper ℓ i :=
    fun i => PlanarIntervals.exists_intentIdx_of_isIntentOf _ (crownUpper_isIntent ℓ i)
  let lo : Fin ℓ → PlanarIntervals.IntentIdx (starCrownMatrix ℓ) := fun i => Classical.choose (hlo i)
  let hi : Fin ℓ → PlanarIntervals.IntentIdx (starCrownMatrix ℓ) := fun i => Classical.choose (hhi i)
  have hlo_spec : ∀ i, PlanarIntervals.intentAt (starCrownMatrix ℓ) (lo i) = crownLower ℓ i :=
    fun i => Classical.choose_spec (hlo i)
  have hhi_spec : ∀ i, PlanarIntervals.intentAt (starCrownMatrix ℓ) (hi i) = crownUpper ℓ i :=
    fun i => Classical.choose_spec (hhi i)
  have hrel : ∀ i k : Fin ℓ,
      PlanarIntervals.intentPosetLe (starCrownMatrix ℓ) (lo i) (hi k) = true ↔ i ≠ k := by
    intro i k
    rw [PlanarIntervals.intentPosetLe_iff, hlo_spec i, hhi_spec k]
    exact crownLower_sub_crownUpper_iff i k
  have hex_coord : ∀ i : Fin ℓ, ∃ c : Fin d, r c (hi i) < r c (lo i) := by
    intro i
    apply Classical.byContradiction
    intro hno
    have hall : ∀ c : Fin d, r c (lo i) ≤ r c (hi i) := fun c =>
      Classical.byContradiction fun hnot => hno ⟨c, by omega⟩
    have hle : PlanarIntervals.intentPosetLe (starCrownMatrix ℓ) (lo i) (hi i) = true := by
      rw [hr_iff (lo i) (hi i)]
      exact decide_eq_true hall
    exact (hrel i i).mp hle rfl
  let κ : Fin ℓ → Fin d := fun i => Classical.choose (hex_coord i)
  have hκ : ∀ i : Fin ℓ, r (κ i) (hi i) < r (κ i) (lo i) :=
    fun i => Classical.choose_spec (hex_coord i)
  have hκ_inj : ∀ i k : Fin ℓ, κ i = κ k → i = k := by
    intro i k heq
    apply Classical.byContradiction
    intro hne
    let c := κ i
    have h1_le : PlanarIntervals.intentPosetLe (starCrownMatrix ℓ) (lo i) (hi k) = true :=
      (hrel i k).mpr hne
    rw [hr_iff (lo i) (hi k)] at h1_le
    have h1 : r c (lo i) ≤ r c (hi k) := (of_decide_eq_true h1_le) c
    have h2_le : PlanarIntervals.intentPosetLe (starCrownMatrix ℓ) (lo k) (hi i) = true :=
      (hrel k i).mpr (fun hki => hne hki.symm)
    rw [hr_iff (lo k) (hi i)] at h2_le
    have h2 : r c (lo k) ≤ r c (hi i) := (of_decide_eq_true h2_le) c
    have h3 : r c (hi i) < r c (lo i) := hκ i
    have h4 : r c (hi k) < r c (lo k) := by
      dsimp [c]
      rw [heq]
      exact hκ k
    omega
  have hnd : ((PlanarIntervals.finList ℓ).map κ).Nodup :=
    nodup_map_of_inj hκ_inj (PlanarIntervals.nodup_finList ℓ)
  have hsub : (PlanarIntervals.finList ℓ).map κ ⊆ PlanarIntervals.finList d :=
    fun x _ => PlanarIntervals.mem_finList x
  have hle_len := NPCompleteness.nodup_length_le_of_subset hnd hsub
  simp [PlanarIntervals.length_finList] at hle_len
  omega

/-- Decidable Boolean witness that `U ≺ V` is a cover in `L(A)`. -/
private def isIntentCoverBool {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (U V : Fin nC → Bool) : Bool :=
  PlanarIntervals.boolVecEq (PlanarIntervals.intentClosure A U) U &&
  PlanarIntervals.boolVecEq (PlanarIntervals.intentClosure A V) V &&
  PlanarIntervals.boolSubBool U V &&
  !(PlanarIntervals.boolVecEq U V) &&
  (PlanarIntervals.allBoolVecs nC).all (fun Z =>
    !(PlanarIntervals.boolVecEq (PlanarIntervals.intentClosure A Z) Z) ||
    !(PlanarIntervals.boolSubBool U Z) ||
    !(PlanarIntervals.boolSubBool Z V) ||
    PlanarIntervals.boolVecEq U Z ||
    PlanarIntervals.boolVecEq Z V)

private theorem isIntentCover_of_bool {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    {U V : Fin nC → Bool} (h : isIntentCoverBool A U V = true) :
    PlanarIntervals.IsIntentCover A U V ∧
    ∀ u v : PlanarIntervals.IntentIdx A,
      PlanarIntervals.intentAt A u = U → PlanarIntervals.intentAt A v = V →
      u ≠ v ∧ PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A) u v = true := by
  unfold isIntentCoverBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hU, hV⟩, hsub⟩, hne_uv⟩, hall⟩ := h
  have hic : PlanarIntervals.IsIntentCover A U V := by
    refine ⟨(PlanarIntervals.isIntentOf_iff_intentClosure_eq A U).mpr ((PlanarIntervals.boolVecEq_iff _ _).mp hU),
      (PlanarIntervals.isIntentOf_iff_intentClosure_eq A V).mpr ((PlanarIntervals.boolVecEq_iff _ _).mp hV),
      ⟨(PlanarIntervals.boolSubBool_iff U V).mp hsub, fun heq => by
        rw [(PlanarIntervals.boolVecEq_iff U V).mpr heq] at hne_uv; cases hne_uv⟩,
      fun Z hZ ⟨⟨hUZ, hne1⟩, ⟨hZV, hne2⟩⟩ => ?_⟩
    have hz := hall Z (PlanarIntervals.mem_allBoolVecs Z)
    have bZ : PlanarIntervals.boolVecEq (PlanarIntervals.intentClosure A Z) Z = true :=
      (PlanarIntervals.boolVecEq_iff _ _).mpr ((PlanarIntervals.isIntentOf_iff_intentClosure_eq A Z).mp hZ)
    have bUZ : PlanarIntervals.boolSubBool U Z = true := (PlanarIntervals.boolSubBool_iff U Z).mpr hUZ
    have bZV : PlanarIntervals.boolSubBool Z V = true := (PlanarIntervals.boolSubBool_iff Z V).mpr hZV
    have bn1 : PlanarIntervals.boolVecEq U Z = false :=
      Bool.eq_false_iff.mpr (fun h1 => hne1 ((PlanarIntervals.boolVecEq_iff U Z).mp h1))
    have bn2 : PlanarIntervals.boolVecEq Z V = false :=
      Bool.eq_false_iff.mpr (fun h2 => hne2 ((PlanarIntervals.boolVecEq_iff Z V).mp h2))
    rw [bZ, bUZ, bn1, bZV, bn2] at hz
    cases hz
  refine ⟨hic, fun u v hu hv => ?_⟩
  have huv_ne : u ≠ v := fun heq => hic.2.2.1.2 (hu ▸ hv ▸ congrArg (PlanarIntervals.intentAt A) heq)
  have hdir : PlanarIntervals.posetDirCover (PlanarIntervals.intentPosetLe A) u v = true := by
    apply (PlanarIntervals.posetDirCover_intentPoset_iff A u v).mpr
    rw [hu, hv]
    exact hic
  refine ⟨huv_ne, ?_⟩
  dsimp only [PlanarIntervals.posetCover]
  rw [Bool.or_eq_true]
  exact Or.inl hdir

private theorem not_eq_and_not_comp {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    {u v : PlanarIntervals.IntentIdx A} {X Y : Fin nC → Bool}
    (hu : PlanarIntervals.intentAt A u = X) (hv : PlanarIntervals.intentAt A v = Y)
    (hinc : (PlanarIntervals.boolVecEq X Y || PlanarIntervals.boolSubBool X Y ||
      PlanarIntervals.boolSubBool Y X) = false) :
    u ≠ v ∧ PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A) u v = false := by
  have hneq_b : PlanarIntervals.boolVecEq X Y = false := by
    cases h : PlanarIntervals.boolVecEq X Y <;> simp_all
  have hXY : PlanarIntervals.boolSubBool X Y = false := by
    cases h : PlanarIntervals.boolSubBool X Y <;> simp_all
  have hYX : PlanarIntervals.boolSubBool Y X = false := by
    cases h : PlanarIntervals.boolSubBool Y X <;> simp_all
  have huv_ne : u ≠ v := fun heq => by
    have hXY_eq : X = Y := hu.symm.trans ((congrArg (PlanarIntervals.intentAt A) heq).trans hv)
    rw [(PlanarIntervals.boolVecEq_iff X Y).mpr hXY_eq] at hneq_b
    cases hneq_b
  refine ⟨huv_ne, Bool.eq_false_iff.mpr (fun hcomp => ?_)⟩
  dsimp [PlanarIntervals.posetComp] at hcomp
  rcases Bool.or_eq_true_iff.mp hcomp with hlt1 | hlt2
  · have hle := ((PlanarIntervals.posetLt_iff _ u v).mp hlt1).1
    have hsub := (PlanarIntervals.boolSubBool_iff X Y).mpr
      (hu ▸ hv ▸ (PlanarIntervals.intentPosetLe_iff A u v).mp hle)
    rw [hsub] at hXY; cases hXY
  · have hle := ((PlanarIntervals.posetLt_iff _ v u).mp hlt2).1
    have hsub := (PlanarIntervals.boolSubBool_iff Y X).mpr
      (hv ▸ hu ▸ (PlanarIntervals.intentPosetLe_iff A v u).mp hle)
    rw [hsub] at hYX; cases hYX

private def c3A0 : Fin 4 → Bool := fun j => j.val == 0 || j.val == 1
private def c3B0 : Fin 4 → Bool := fun j => j.val == 0 || j.val == 1 || j.val == 2
private def c3A1 : Fin 4 → Bool := fun j => j.val == 0 || j.val == 2
private def c3B1 : Fin 4 → Bool := fun j => j.val == 0 || j.val == 2 || j.val == 3
private def c3A2 : Fin 4 → Bool := fun j => j.val == 0 || j.val == 3
private def c3B2 : Fin 4 → Bool := fun j => j.val == 0 || j.val == 1 || j.val == 3

/-- **Theorem 2b (Exact 3-Leaf Dichotomy Boundary — Claw Obstruction)**:
    On the 3-leaf claw `starTree 3 = K_{1,3}`, the row-tree-convex matrix
    `starCrownMatrix 3` (`3 × 4`) does NOT admit chain bags (`¬ MatrixChainBags (starCrownMatrix 3)`),
    because its cover graph contains the chordless 6-cycle
    `{0,1} — {0,1,2} — {0,2} — {0,2,3} — {0,3} — {0,1,3} — {0,1}` whose 9 non-consecutive
    pairs are all incomparable in `L(starCrownMatrix 3)`. -/
theorem starCrownMatrix_three_not_chainBags :
    ¬ NPCompleteness.MatrixChainBags (starCrownMatrix 3) := by
  intro hcb_np
  have hcb_pi : PlanarIntervals.MatrixChainBags (starCrownMatrix 3) :=
    (npMatrixChainBags_iff_piMatrixChainBags (starCrownMatrix 3)).mp hcb_np
  have hpos : PlanarIntervals.PosetChainBags (PlanarIntervals.intentPosetLe (starCrownMatrix 3)) :=
    (PlanarIntervals.matrixChainBags_iff_intentPosetChainBags (starCrownMatrix 3)).mp hcb_pi
  have hcs : PlanarIntervals.HasChordalSandwich
      (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe (starCrownMatrix 3)))
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe (starCrownMatrix 3))) :=
    PlanarIntervals.hasPEOSandwich_imp_hasChordalSandwich
      ((PlanarIntervals.posetChainBags_iff_peo _).mp hpos)
  obtain ⟨D, _, hDsym, hch, hsubD, hsupD⟩ := hcs
  have hc01 := isIntentCover_of_bool (A := starCrownMatrix 3) (U := c3A0) (V := c3B0) (by decide)
  have hc21 := isIntentCover_of_bool (A := starCrownMatrix 3) (U := c3A1) (V := c3B0) (by decide)
  have hc23 := isIntentCover_of_bool (A := starCrownMatrix 3) (U := c3A1) (V := c3B1) (by decide)
  have hc43 := isIntentCover_of_bool (A := starCrownMatrix 3) (U := c3A2) (V := c3B1) (by decide)
  have hc45 := isIntentCover_of_bool (A := starCrownMatrix 3) (U := c3A2) (V := c3B2) (by decide)
  have hc05 := isIntentCover_of_bool (A := starCrownMatrix 3) (U := c3A0) (V := c3B2) (by decide)
  obtain ⟨u0, hu0⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf _ hc01.1.1
  obtain ⟨u1, hu1⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf _ hc01.1.2.1
  obtain ⟨u2, hu2⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf _ hc23.1.1
  obtain ⟨u3, hu3⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf _ hc23.1.2.1
  obtain ⟨u4, hu4⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf _ hc45.1.1
  obtain ⟨u5, hu5⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf _ hc45.1.2.1
  have he01 := hc01.2 u0 u1 hu0 hu1
  have he21 := hc21.2 u2 u1 hu2 hu1
  have he23 := hc23.2 u2 u3 hu2 hu3
  have he43 := hc43.2 u4 u3 hu4 hu3
  have he45 := hc45.2 u4 u5 hu4 hu5
  have he05 := hc05.2 u0 u5 hu0 hu5
  have hd01 : D u0 u1 = true := hsubD u0 u1 he01.1 he01.2
  have hd12 : D u1 u2 = true := (hDsym u1 u2).trans (hsubD u2 u1 he21.1 he21.2)
  have hd23 : D u2 u3 = true := hsubD u2 u3 he23.1 he23.2
  have hd34 : D u3 u4 = true := (hDsym u3 u4).trans (hsubD u4 u3 he43.1 he43.2)
  have hd45 : D u4 u5 = true := hsubD u4 u5 he45.1 he45.2
  have hd50 : D u5 u0 = true := (hDsym u5 u0).trans (hsubD u0 u5 he05.1 he05.2)
  have hi02 := not_eq_and_not_comp (u := u0) (v := u2) hu0 hu2 (by decide)
  have hi03 := not_eq_and_not_comp (u := u0) (v := u3) hu0 hu3 (by decide)
  have hi04 := not_eq_and_not_comp (u := u0) (v := u4) hu0 hu4 (by decide)
  have hi13 := not_eq_and_not_comp (u := u1) (v := u3) hu1 hu3 (by decide)
  have hi14 := not_eq_and_not_comp (u := u1) (v := u4) hu1 hu4 (by decide)
  have hi15 := not_eq_and_not_comp (u := u1) (v := u5) hu1 hu5 (by decide)
  have hi24 := not_eq_and_not_comp (u := u2) (v := u4) hu2 hu4 (by decide)
  have hi25 := not_eq_and_not_comp (u := u2) (v := u5) hu2 hu5 (by decide)
  have hi35 := not_eq_and_not_comp (u := u3) (v := u5) hu3 hu5 (by decide)
  let cyc : List (PlanarIntervals.IntentIdx (starCrownMatrix 3)) := [u0, u1, u2, u3, u4, u5]
  have hnd : cyc.Nodup := by
    dsimp [cyc]
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons,
        List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.not_mem_nil, List.Pairwise.nil⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h)
      · exact he01.1 h
      · exact hi02.1 h
      · exact hi03.1 h
      · exact hi04.1 h
      · exact he05.1 h
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h)
      · exact he21.1 h.symm
      · exact hi13.1 h
      · exact hi14.1 h
      · exact hi15.1 h
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact he23.1 h
      · exact hi24.1 h
      · exact hi25.1 h
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact he43.1 h.symm
      · exact hi35.1 h
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact he45.1
  have hsc : PlanarIntervals.SimpleCycle (fun x y => D x y = true) cyc := by
    refine ⟨by simp [cyc], hnd, fun i hi => ?_⟩
    have hi6 : i < 6 := hi
    match i with
    | 0 => exact hd01
    | 1 => exact hd12
    | 2 => exact hd23
    | 3 => exact hd34
    | 4 => exact hd45
    | 5 => exact hd50
    | n + 6 => omega
  obtain ⟨i, j, hi, hj, hnc, hchord⟩ := hch cyc hsc
  have hi6 : i < 6 := hi
  have hj6 : j < 6 := hj
  dsimp [PlanarIntervals.NonConsec, cyc] at hnc
  rcases hnc with ⟨hij_lt, hij_ne1, hij_wrap⟩
  match i, j with
  | 0, 0 | 0, 1 => omega
  | 0, 2 => have hc := hsupD u0 u2 hi02.1 hchord; rw [hi02.2] at hc; cases hc
  | 0, 3 => have hc := hsupD u0 u3 hi03.1 hchord; rw [hi03.2] at hc; cases hc
  | 0, 4 => have hc := hsupD u0 u4 hi04.1 hchord; rw [hi04.2] at hc; cases hc
  | 0, 5 => exact hij_wrap ⟨rfl, rfl⟩
  | 1, 0 | 1, 1 | 1, 2 => omega
  | 1, 3 => have hc := hsupD u1 u3 hi13.1 hchord; rw [hi13.2] at hc; cases hc
  | 1, 4 => have hc := hsupD u1 u4 hi14.1 hchord; rw [hi14.2] at hc; cases hc
  | 1, 5 => have hc := hsupD u1 u5 hi15.1 hchord; rw [hi15.2] at hc; cases hc
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 => omega
  | 2, 4 => have hc := hsupD u2 u4 hi24.1 hchord; rw [hi24.2] at hc; cases hc
  | 2, 5 => have hc := hsupD u2 u5 hi25.1 hchord; rw [hi25.2] at hc; cases hc
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 => omega
  | 3, 5 => have hc := hsupD u3 u5 hi35.1 hchord; rw [hi35.2] at hc; cases hc
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 => omega
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => omega
  | _ + 6, _ => omega
  | _, _ + 6 => omega

end StarCrownSharpness

/-! ## Section 4: Tree-Convex, Subcubic Comb, and Bitree-Convex NP-Completeness

Neither bounding host-tree diameter (`≤ 2`, stars) nor bounding host-tree maximum degree (`≤ 3`,
subcubic caterpillars/combs of pathwidth `1`), even simultaneously with bitree-convexity,
`Γ`-freeness (total balancedness), and chordal bipartiteness, makes `MatrixChainBags` tractable:

1. **Universal All-Ones Spine Extension (`spineLiftMatrix`)**:
   Embedding original columns onto pendant teeth while setting spine columns to `true` in every row
   induces an exact order isomorphism on concept-intent lattices (`spineLift_chainBags_iff`) and
   preserves `Γ`-freeness by placing spine columns after all tooth columns (`spineLift_isGammaFree`).
2. **Diameter-2 Star Bitree-Convex NP-Completeness (`sat3_iff_biStarLift_chainBags`)**:
   `biStarLift` reduces any Exact-3-CNF formula `F` to a `Γ`-free, chordal-bipartite matrix that is
   bitree-convex on a pair of diameter-`≤ 2` star trees `(starTree _, starTree _)`.
3. **Subcubic Comb / Caterpillar Bitree-Convex NP-Completeness (`sat3_iff_biCombLift_chainBags`)**:
   `biCombLift` reduces any Exact-3-CNF formula `F` to a `Γ`-free, chordal-bipartite matrix that is
   bitree-convex on a pair of subcubic comb trees `(combTree _, combTree _)` with `∀ v, treeDeg ≤ 3`. -/

section TreeConvexNPCompleteness

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem le_listMax_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ listMax l
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp [listMax]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left x (listMax ys)
    · exact Nat.le_trans (le_listMax_of_mem hmem) (Nat.le_max_right y (listMax ys))

private theorem allTrue_isTreeConvexSet {n : Nat} (t : NPCompleteness.FinRootedTree n) :
    IsTreeConvexSet t (fun _ => true) := by
  by_cases hn : n = 0
  · exact Or.inl (fun v => Fin.elim0 (hn ▸ v))
  · exact Or.inr ⟨t.root, ⟨rfl, fun _ => NPCompleteness.anc_root t _, fun _ _ _ => rfl⟩⟩

/-- Swap row and column keys under matrix transposition (`IsGammaFree` symmetry). -/
theorem isGammaFree_transpose {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    {rKey : Fin nR → Nat} {cKey : Fin nC → Nat}
    (hgf : NPCompleteness.IsGammaFree A rKey cKey) :
    NPCompleteness.IsGammaFree (PlanarIntervals.transposeMatrix A) cKey rKey := by
  obtain ⟨hrInj, hcInj, hnoGamma⟩ := hgf
  exact ⟨hcInj, hrInj, fun c₁ c₂ r₁ r₂ hck hrk h11 h12 h21 =>
    hnoGamma r₁ r₂ c₁ c₂ hrk hck h11 h21 h12⟩

/-- Lift a Boolean vector `V : Fin nC → Bool` along tooth coordinates, padding spine coordinates with `true`. -/
def spineLiftVec {nC mC : Nat} (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (V : Fin nC → Bool) : Fin mC → Bool :=
  fun j => if hj : isTooth j = true then V (unTooth j hj) else true

/-- Lift a binary matrix `M` row-by-row via `spineLiftVec`. -/
def spineLiftMatrix {nR nC mC : Nat} (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (M : Fin nR → Fin nC → Bool) : Fin nR → Fin mC → Bool :=
  fun i => spineLiftVec isTooth unTooth (M i)

/-- Column key extending `cKey` by placing all non-tooth (spine) columns strictly after tooth columns. -/
def spineLiftColKey {nC mC : Nat} (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (cKey : Fin nC → Nat) (j : Fin mC) : Nat :=
  let B := listMax ((PlanarIntervals.finList nC).map cKey) + 1
  if hj : isTooth j = true then cKey (unTooth j hj) else B + j.val

private theorem spineLift_isGammaFree {nR nC mC : Nat}
    (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (emb : Fin nC → Fin mC)
    (hemb_un : ∀ (j : Fin mC) (hj : isTooth j = true), emb (unTooth j hj) = j)
    {M : Fin nR → Fin nC → Bool} {rKey : Fin nR → Nat} {cKey : Fin nC → Nat}
    (hgf : NPCompleteness.IsGammaFree M rKey cKey) :
    NPCompleteness.IsGammaFree (spineLiftMatrix isTooth unTooth M)
      rKey (spineLiftColKey isTooth unTooth cKey) := by
  obtain ⟨hrInj, hcInj, hnoGamma⟩ := hgf
  let B := listMax ((PlanarIntervals.finList nC).map cKey) + 1
  have hltB : ∀ k : Fin nC, cKey k < B := by
    intro k
    have hmem : cKey k ∈ (PlanarIntervals.finList nC).map cKey :=
      List.mem_map.mpr ⟨k, PlanarIntervals.mem_finList k, rfl⟩
    have hle := le_listMax_of_mem hmem
    dsimp [B]; omega
  refine ⟨hrInj, ?_, ?_⟩
  · intro j₁ j₂ heq
    dsimp only [spineLiftColKey] at heq
    by_cases hj₁ : isTooth j₁ = true
    · rw [dif_pos hj₁] at heq
      by_cases hj₂ : isTooth j₂ = true
      · rw [dif_pos hj₂] at heq
        have hu := hcInj _ _ heq
        calc j₁ = emb (unTooth j₁ hj₁) := (hemb_un j₁ hj₁).symm
          _ = emb (unTooth j₂ hj₂) := congrArg emb hu
          _ = j₂ := hemb_un j₂ hj₂
      · exfalso
        rw [dif_neg hj₂] at heq
        have hlt := hltB (unTooth j₁ hj₁)
        dsimp [B] at hlt
        omega
    · rw [dif_neg hj₁] at heq
      by_cases hj₂ : isTooth j₂ = true
      · exfalso
        rw [dif_pos hj₂] at heq
        have hlt := hltB (unTooth j₂ hj₂)
        dsimp [B] at hlt
        omega
      · rw [dif_neg hj₂] at heq
        exact Fin.ext (by omega)
  · intro r₁ r₂ c₁ c₂ hrk hck h11 h12 h21
    by_cases hc₂ : isTooth c₂ = true
    · have hc₁ : isTooth c₁ = true := by
        apply Classical.byContradiction
        intro hnot₁
        dsimp only [spineLiftColKey] at hck
        rw [dif_neg hnot₁, dif_pos hc₂] at hck
        have hlt := hltB (unTooth c₂ hc₂)
        dsimp [B] at hlt
        omega
      dsimp only [spineLiftColKey] at hck
      rw [dif_pos hc₁, dif_pos hc₂] at hck
      dsimp only [spineLiftMatrix, spineLiftVec] at h11 h12 h21 ⊢
      rw [dif_pos hc₁] at h11 h21
      rw [dif_pos hc₂] at h12 ⊢
      exact hnoGamma r₁ r₂ (unTooth c₁ hc₁) (unTooth c₂ hc₂) hrk hck h11 h12 h21
    · dsimp only [spineLiftMatrix, spineLiftVec]
      exact dif_neg hc₂

private theorem foldRowAnd_spineLiftVec {nC mC : Nat}
    (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (S : List (Fin nC → Bool)) :
    PlanarIntervals.foldRowAnd (fun _ => true) (S.map (spineLiftVec isTooth unTooth)) =
      spineLiftVec isTooth unTooth (PlanarIntervals.foldRowAnd (fun _ => true) S) := by
  funext j
  suffices hiff :
      PlanarIntervals.foldRowAnd (fun _ => true) (S.map (spineLiftVec isTooth unTooth)) j = true ↔
      spineLiftVec isTooth unTooth (PlanarIntervals.foldRowAnd (fun _ => true) S) j = true from
    Bool.eq_iff_iff.mpr hiff
  rw [PlanarIntervals.foldRowAnd_eq_true_iff]
  by_cases hj : isTooth j = true
  · dsimp only [spineLiftVec]
    rw [dif_pos hj, PlanarIntervals.foldRowAnd_eq_true_iff]
    constructor
    · intro ⟨_, hall⟩
      refine ⟨rfl, fun r hr => ?_⟩
      have hmem : spineLiftVec isTooth unTooth r ∈ S.map (spineLiftVec isTooth unTooth) :=
        List.mem_map.mpr ⟨r, hr, rfl⟩
      have htr := hall _ hmem
      dsimp only [spineLiftVec] at htr
      rwa [dif_pos hj] at htr
    · intro ⟨_, hall⟩
      refine ⟨rfl, fun r' hr' => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      dsimp only [spineLiftVec]
      rw [dif_pos hj]
      exact hall r hr
  · dsimp only [spineLiftVec]
    rw [dif_neg hj]
    refine ⟨fun _ => rfl, fun _ => ⟨rfl, fun r' hr' => ?_⟩⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr'
    dsimp only [spineLiftVec]
    exact dif_neg hj

private theorem spineLift_chainBags_iff {nR nC mC : Nat}
    (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (emb : Fin nC → Fin mC)
    (hemb_tooth : ∀ k : Fin nC, isTooth (emb k) = true)
    (hun_emb : ∀ k : Fin nC, unTooth (emb k) (hemb_tooth k) = k)
    (M : Fin nR → Fin nC → Bool) :
    NPCompleteness.MatrixChainBags (spineLiftMatrix isTooth unTooth M) ↔
      NPCompleteness.MatrixChainBags M := by
  let liftV := spineLiftVec isTooth unTooth
  let projV : (Fin mC → Bool) → (Fin nC → Bool) := fun U k => U (emb k)
  let L := spineLiftMatrix isTooth unTooth M
  have hproj_lift : ∀ V : Fin nC → Bool, projV (liftV V) = V := by
    intro V
    funext k
    dsimp [projV, liftV, spineLiftVec]
    simp [hemb_tooth k, hun_emb k]
  have hlift_inj : ∀ V₁ V₂ : Fin nC → Bool, liftV V₁ = liftV V₂ → V₁ = V₂ := by
    intro V₁ V₂ h
    rw [← hproj_lift V₁, ← hproj_lift V₂, h]
  have hsub_iff : ∀ V₁ V₂ : Fin nC → Bool,
      NPCompleteness.BoolSub (liftV V₁) (liftV V₂) ↔ NPCompleteness.BoolSub V₁ V₂ := by
    intro V₁ V₂
    constructor
    · intro hsub k hk
      have h1 : liftV V₁ (emb k) = true := by
        dsimp [liftV, spineLiftVec]
        simp [hemb_tooth k, hun_emb k, hk]
      have h2 := hsub (emb k) h1
      dsimp [liftV, spineLiftVec] at h2
      simpa [hemb_tooth k, hun_emb k] using h2
    · intro hsub j hj
      dsimp only [liftV, spineLiftVec] at hj ⊢
      by_cases htj : isTooth j = true
      · rw [dif_pos htj] at hj ⊢
        exact hsub _ hj
      · exact dif_neg htj
  have hstrict_iff : ∀ V₁ V₂ : Fin nC → Bool,
      NPCompleteness.BoolStrictSub (liftV V₁) (liftV V₂) ↔ NPCompleteness.BoolStrictSub V₁ V₂ := by
    intro V₁ V₂
    dsimp [NPCompleteness.BoolStrictSub]
    exact ⟨fun ⟨hs, hne⟩ => ⟨(hsub_iff V₁ V₂).mp hs, fun heq => hne (congrArg liftV heq)⟩,
      fun ⟨hs, hne⟩ => ⟨(hsub_iff V₁ V₂).mpr hs, fun heq => hne (hlift_inj V₁ V₂ heq)⟩⟩
  have hint_iff : ∀ U : Fin mC → Bool,
      NPCompleteness.IsIntentOf L U ↔ ∃ V, NPCompleteness.IsIntentOf M V ∧ U = liftV V := by
    intro U
    rw [npIsIntentOf_iff_piIsIntentOf]
    constructor
    · rintro ⟨S', hS'rows, rfl⟩
      have hpull : ∀ r' ∈ S', ∃ r ∈ (PlanarIntervals.finList nR).map M, r' = liftV r := by
        intro r' hr'
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hS'rows r' hr')
        exact ⟨M i, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
      let S : List (Fin nC → Bool) := S'.map projV
      have hS_sub : S ⊆ (PlanarIntervals.finList nR).map M := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        obtain ⟨r0, hr0, rfl⟩ := hpull r' hr'
        rwa [hproj_lift r0]
      have hmap_eq : S.map liftV = S' := by
        dsimp [S]
        rw [List.map_map]
        have hid : ∀ r' ∈ S', (liftV ∘ projV) r' = r' := by
          intro r' hr'
          obtain ⟨r0, _, rfl⟩ := hpull r' hr'
          dsimp [Function.comp]
          rw [hproj_lift r0]
        clear hS'rows hpull hS_sub
        induction S' with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, hid x List.mem_cons_self,
              ih (fun y hy => hid y (List.mem_cons_of_mem x hy))]
      refine ⟨PlanarIntervals.foldRowAnd (fun _ => true) S, ?_, ?_⟩
      · rw [npIsIntentOf_iff_piIsIntentOf]
        exact ⟨S, hS_sub, rfl⟩
      · dsimp only [liftV]
        rw [← foldRowAnd_spineLiftVec isTooth unTooth S]
        exact congrArg (PlanarIntervals.foldRowAnd (fun _ => true)) hmap_eq.symm
    · rintro ⟨V, hV, rfl⟩
      rw [npIsIntentOf_iff_piIsIntentOf] at hV
      obtain ⟨S, hSrows, rfl⟩ := hV
      refine ⟨S.map liftV, ?_, foldRowAnd_spineLiftVec isTooth unTooth S⟩
      intro r' hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hSrows r hr)
      exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hcov_iff : ∀ V₁ V₂ : Fin nC → Bool,
      NPCompleteness.IsIntentCover L (liftV V₁) (liftV V₂) ↔ NPCompleteness.IsIntentCover M V₁ V₂ := by
    intro V₁ V₂
    dsimp [NPCompleteness.IsIntentCover]
    constructor
    · rintro ⟨h1, h2, hst, hno⟩
      obtain ⟨W₁, hW₁, heq₁⟩ := (hint_iff _).mp h1
      obtain ⟨W₂, hW₂, heq₂⟩ := (hint_iff _).mp h2
      have h1' : V₁ = W₁ := hlift_inj V₁ W₁ heq₁
      have h2' : V₂ = W₂ := hlift_inj V₂ W₂ heq₂
      refine ⟨h1' ▸ hW₁, h2' ▸ hW₂, (hstrict_iff V₁ V₂).mp hst, fun Z hZ ⟨hz1, hz2⟩ => ?_⟩
      have hZL : NPCompleteness.IsIntentOf L (liftV Z) := (hint_iff _).mpr ⟨Z, hZ, rfl⟩
      exact hno (liftV Z) hZL ⟨(hstrict_iff V₁ Z).mpr hz1, (hstrict_iff Z V₂).mpr hz2⟩
    · rintro ⟨h1, h2, hst, hno⟩
      refine ⟨(hint_iff _).mpr ⟨V₁, h1, rfl⟩, (hint_iff _).mpr ⟨V₂, h2, rfl⟩,
        (hstrict_iff V₁ V₂).mpr hst, fun U hU ⟨hu1, hu2⟩ => ?_⟩
      obtain ⟨Z, hZ, rfl⟩ := (hint_iff U).mp hU
      exact hno Z hZ ⟨(hstrict_iff V₁ Z).mp hu1, (hstrict_iff Z V₂).mp hu2⟩
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩
    refine ⟨m, t, fun b V => bag b (liftV V), fun V => rootOf (liftV V), ?_, ?_, ?_⟩
    · intro V hV
      exact hroot (liftV V) ((hint_iff _).mpr ⟨V, hV, rfl⟩)
    · intro V₁ V₂ hV₁₂
      exact hcov (liftV V₁) (liftV V₂) ((hcov_iff V₁ V₂).mpr hV₁₂)
    · intro b V₁ V₂ hV₁ hV₂ hb₁ hb₂
      rcases hchain b (liftV V₁) (liftV V₂)
          ((hint_iff _).mpr ⟨V₁, hV₁, rfl⟩) ((hint_iff _).mpr ⟨V₂, hV₂, rfl⟩) hb₁ hb₂ with hle | hge
      · exact Or.inl ((hsub_iff V₁ V₂).mp hle)
      · exact Or.inr ((hsub_iff V₂ V₁).mp hge)
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩
    refine ⟨m, t, fun b U => bag b (projV U), fun U => rootOf (projV U), ?_, ?_, ?_⟩
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := (hint_iff U).mp hU
      simpa only [hproj_lift V] using hroot V hV
    · intro U₁ U₂ hU₁₂
      obtain ⟨V₁, _, rfl⟩ := (hint_iff U₁).mp hU₁₂.1
      obtain ⟨V₂, _, rfl⟩ := (hint_iff U₂).mp hU₁₂.2.1
      have hV₁₂ : NPCompleteness.IsIntentCover M V₁ V₂ := (hcov_iff V₁ V₂).mp hU₁₂
      obtain ⟨b, hb₁, hb₂⟩ := hcov V₁ V₂ hV₁₂
      refine ⟨b, ?_, ?_⟩
      · simpa only [hproj_lift V₁] using hb₁
      · simpa only [hproj_lift V₂] using hb₂
    · intro b U₁ U₂ hU₁ hU₂ hb₁ hb₂
      obtain ⟨V₁, hV₁, rfl⟩ := (hint_iff U₁).mp hU₁
      obtain ⟨V₂, hV₂, rfl⟩ := (hint_iff U₂).mp hU₂
      dsimp only at hb₁ hb₂
      rw [hproj_lift V₁] at hb₁
      rw [hproj_lift V₂] at hb₂
      rcases hchain b V₁ V₂ hV₁ hV₂ hb₁ hb₂ with hle | hge
      · exact Or.inl ((hsub_iff V₁ V₂).mpr hle)
      · exact Or.inr ((hsub_iff V₂ V₁).mpr hge)

private theorem rowSpineLift_preserves_rowTreeConvex {nR mR mC : Nat}
    (isTooth : Fin mR → Bool)
    (unTooth : (i : Fin mR) → isTooth i = true → Fin nR)
    {A : Fin nR → Fin mC → Bool} {tCol : NPCompleteness.FinRootedTree mC}
    (hconv : IsRowTreeConvex A tCol) :
    IsRowTreeConvex
      (PlanarIntervals.transposeMatrix
        (spineLiftMatrix isTooth unTooth (PlanarIntervals.transposeMatrix A)))
      tCol := by
  intro i
  by_cases hi : isTooth i = true
  · have hrow : (PlanarIntervals.transposeMatrix
        (spineLiftMatrix isTooth unTooth (PlanarIntervals.transposeMatrix A))) i =
        A (unTooth i hi) := by
      funext j
      dsimp only [PlanarIntervals.transposeMatrix, spineLiftMatrix, spineLiftVec]
      exact dif_pos hi
    rw [hrow]
    exact hconv (unTooth i hi)
  · have hrow : (PlanarIntervals.transposeMatrix
        (spineLiftMatrix isTooth unTooth (PlanarIntervals.transposeMatrix A))) i =
        (fun _ => true) := by
      funext j
      dsimp only [PlanarIntervals.transposeMatrix, spineLiftMatrix, spineLiftVec]
      exact dif_neg hi
    rw [hrow]
    exact allTrue_isTreeConvexSet tCol

/-! ### 4A. Star-Lift & Bitree-Star Universality (`starTree`, Diameter `≤ 2`) -/

def isStarTooth {nC : Nat} (j : Fin (nC + 1)) : Bool :=
  decide (j.val ≠ 0)

def unStarTooth {nC : Nat} (j : Fin (nC + 1)) (hj : isStarTooth j = true) : Fin nC :=
  ⟨j.val - 1, by have := of_decide_eq_true hj; omega⟩

def starEmb {nC : Nat} (k : Fin nC) : Fin (nC + 1) :=
  ⟨k.val + 1, by omega⟩

/-- Prepend an all-`true` hub column `0` to `M`, making it row-tree-convex on `starTree nC`. -/
def starLift {nR nC : Nat} (M : Fin nR → Fin nC → Bool) : Fin nR → Fin (nC + 1) → Bool :=
  spineLiftMatrix isStarTooth unStarTooth M

/-- Two-sided star lift making any matrix bitree-convex on `(starTree nC, starTree nR)`. -/
def biStarLift {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    Fin (nR + 1) → Fin (nC + 1) → Bool :=
  PlanarIntervals.transposeMatrix
    (starLift (PlanarIntervals.transposeMatrix (starLift M)))

theorem starLift_rowTreeConvex {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    IsRowTreeConvex (starLift M) (starTree nC) := by
  intro i
  right
  refine ⟨(starTree nC).root, ⟨?_, fun _ => NPCompleteness.anc_root (starTree nC) _, ?_⟩⟩
  · have hr : ¬ isStarTooth ((starTree nC).root) = true := by simp [isStarTooth, starTree]
    dsimp only [starLift, spineLiftMatrix, spineLiftVec]
    exact dif_neg hr
  · intro x y hx _ hanc_yx
    by_cases hy0 : y.val = 0
    · have hy : ¬ isStarTooth y = true := by simp [isStarTooth, hy0]
      dsimp only [starLift, spineLiftMatrix, spineLiftVec]
      exact dif_neg hy
    · have hdy : (starTree nC).depth y = 1 := by simp [starTree, hy0]
      have hdx : (starTree nC).depth x ≤ 1 := by dsimp [starTree]; split <;> omega
      rcases hanc_yx with ⟨_, hit⟩
      have h0 : (starTree nC).depth x - (starTree nC).depth y = 0 := by omega
      rw [h0] at hit
      dsimp [NPCompleteness.iterParent] at hit
      rwa [← hit]

theorem biStarLift_bitreeConvex {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    IsBitreeConvex (biStarLift M) (starTree nC) (starTree nR) :=
  ⟨rowSpineLift_preserves_rowTreeConvex isStarTooth unStarTooth (starLift_rowTreeConvex M),
   starLift_rowTreeConvex (PlanarIntervals.transposeMatrix (starLift M))⟩

theorem starLift_isGammaFree {nR nC : Nat} {M : Fin nR → Fin nC → Bool}
    {rKey : Fin nR → Nat} {cKey : Fin nC → Nat}
    (hgf : NPCompleteness.IsGammaFree M rKey cKey) :
    NPCompleteness.IsGammaFree (starLift M) rKey
      (spineLiftColKey isStarTooth unStarTooth cKey) := by
  refine spineLift_isGammaFree isStarTooth unStarTooth starEmb (fun j hj => ?_) hgf
  have hj0 : j.val ≠ 0 := of_decide_eq_true hj
  exact Fin.ext (by dsimp [starEmb, unStarTooth]; omega)

theorem biStarLift_isGammaFree {nR nC : Nat} {M : Fin nR → Fin nC → Bool}
    {rKey : Fin nR → Nat} {cKey : Fin nC → Nat}
    (hgf : NPCompleteness.IsGammaFree M rKey cKey) :
    NPCompleteness.IsGammaFree (biStarLift M)
      (spineLiftColKey isStarTooth unStarTooth rKey)
      (spineLiftColKey isStarTooth unStarTooth cKey) :=
  isGammaFree_transpose (starLift_isGammaFree (isGammaFree_transpose (starLift_isGammaFree hgf)))

theorem starLift_chainBags_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    NPCompleteness.MatrixChainBags (starLift M) ↔ NPCompleteness.MatrixChainBags M := by
  refine spineLift_chainBags_iff isStarTooth unStarTooth starEmb
    (fun k => decide_eq_true (by dsimp [starEmb]; omega))
    (fun k => Fin.ext (by dsimp [unStarTooth, starEmb])) M

theorem biStarLift_chainBags_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    NPCompleteness.MatrixChainBags (biStarLift M) ↔ NPCompleteness.MatrixChainBags M := by
  dsimp [biStarLift]
  rw [npMatrixChainBags_iff_piMatrixChainBags, PlanarIntervals.matrixChainBags_transpose_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags, starLift_chainBags_iff,
      npMatrixChainBags_iff_piMatrixChainBags, PlanarIntervals.matrixChainBags_transpose_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags, starLift_chainBags_iff]

private abbrev sqMatrixDim {N : Nat} (_ : Fin N → Fin N → Bool) : Nat := N

/-- Matrix dimension of `NPCompleteness.sat3ToMatrix F`. -/
abbrev sat3MatrixDim {n : Nat} (F : List (NPCompleteness.Clause3 n)) : Nat :=
  sqMatrixDim (NPCompleteness.sat3ToMatrix F)

/-- Exact-3-CNF reduction matrix lifted to a diameter-2 star bitree-convex `Γ`-free matrix. -/
def sat3StarMatrix {n : Nat} (F : List (NPCompleteness.Clause3 n)) :
    Fin (sat3MatrixDim F + 1) → Fin (sat3MatrixDim F + 1) → Bool :=
  biStarLift (NPCompleteness.sat3ToMatrix F)

/-- **Theorem 3a (Diameter-2 Star Bitree-Convex NP-Completeness)**:
    Every Exact-3-CNF formula `F` reduces to `sat3StarMatrix F`, which is simultaneously:
    (1) bitree-convex on diameter-`≤ 2` star host trees `(starTree _, starTree _)`,
    (2) `Γ`-free (totally balanced) and chordal bipartite, and
    (3) chain-bag decomposable iff `F` is satisfiable (`Sat3 F ↔ MatrixChainBags (sat3StarMatrix F)`). -/
theorem sat3_iff_biStarLift_chainBags {n : Nat} (F : List (NPCompleteness.Clause3 n)) :
    IsBitreeConvex (sat3StarMatrix F)
      (starTree (sat3MatrixDim F))
      (starTree (sat3MatrixDim F)) ∧
    (∃ rKey cKey, NPCompleteness.IsGammaFree (sat3StarMatrix F) rKey cKey) ∧
    NPCompleteness.ChordalBipartite (sat3StarMatrix F) ∧
    (NPCompleteness.Sat3 F ↔ NPCompleteness.MatrixChainBags (sat3StarMatrix F)) := by
  obtain ⟨hgf, _, hsat⟩ := NPCompleteness.sat3_iff_matrixChainBags F
  have hgf' := biStarLift_isGammaFree hgf
  exact ⟨biStarLift_bitreeConvex _,
    ⟨_, _, hgf'⟩,
    NPCompleteness.chordalBipartite_of_gammaFree hgf',
    hsat.trans (biStarLift_chainBags_iff _).symm⟩

/-! ### 4B. Subcubic Comb / Caterpillar Bitree-Convex Universality (`treeDeg ≤ 3`) -/

/-- Subcubic comb (caterpillar) rooted tree on `Fin (2 * nC + 1)`:
    even vertices `0, 2, …, 2 * nC` form the spine path (`parent (2k) = 2k - 2`) and
    odd vertices `1, 3, …, 2 * nC - 1` are pendant tooth leaves (`parent (2k + 1) = 2k`). -/
def combTree (nC : Nat) : NPCompleteness.FinRootedTree (2 * nC + 1) where
  root := ⟨0, Nat.zero_lt_succ (2 * nC)⟩
  parent := fun v => ⟨(v.val - 1) / 2 * 2, by omega⟩
  depth := fun v => (v.val + 1) / 2
  depth_root := by dsimp
  parent_root := Fin.ext (by dsimp)
  depth_parent := fun x hx => by
    have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
    dsimp
    omega

/-- **Subcubic Bound**: Every vertex of `combTree nC` has undirected degree at most `3`. -/
theorem combTree_subcubic (nC : Nat) (v : Fin (2 * nC + 1)) :
    treeDeg (combTree nC) v ≤ 3 := by
  let nbrs := (PlanarIntervals.finList (2 * nC + 1)).filter (fun w => treeAdj (combTree nC) v w)
  let vals := nbrs.map Fin.val
  have hnd_nbrs : nbrs.Nodup := (PlanarIntervals.nodup_finList (2 * nC + 1)).filter _
  have hnd_vals : vals.Nodup := nodup_map_of_inj (fun a b h => Fin.ext h) hnd_nbrs
  let cand : List Nat := [(v.val - 1) / 2 * 2, v.val + 1, v.val + 2]
  have hsub : vals ⊆ cand := by
    intro x hx
    obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp hx
    have hadj := of_decide_eq_true (List.mem_filter.mp hw_mem).2
    rcases hadj with ⟨hne, hpv | hpw⟩
    · have hpv' : (v.val - 1) / 2 * 2 = w.val := by
        simpa [combTree] using congrArg Fin.val hpv
      dsimp [cand]
      simp [hpv']
    · have hpw' : (w.val - 1) / 2 * 2 = v.val := by
        simpa [combTree] using congrArg Fin.val hpw
      have hw0 : w.val ≠ 0 := by
        intro h0
        have hv0 : v.val = 0 := by omega
        exact hne (Fin.ext (hv0.trans h0.symm))
      have hcases : w.val = v.val + 1 ∨ w.val = v.val + 2 := by omega
      dsimp [cand]
      rcases hcases with h1 | h2
      · simp [h1]
      · simp [h2]
  have hle := NPCompleteness.nodup_length_le_of_subset hnd_vals hsub
  have hlen : vals.length = treeDeg (combTree nC) v := by
    dsimp [vals, nbrs, treeDeg]
    simp
  have hcand : cand.length = 3 := rfl
  omega

def isCombTooth {nC : Nat} (j : Fin (2 * nC + 1)) : Bool :=
  decide (j.val % 2 = 1)

def unCombTooth {nC : Nat} (j : Fin (2 * nC + 1)) (hj : isCombTooth j = true) : Fin nC :=
  ⟨j.val / 2, by have := of_decide_eq_true hj; omega⟩

def combEmb {nC : Nat} (k : Fin nC) : Fin (2 * nC + 1) :=
  ⟨2 * k.val + 1, by omega⟩

/-- Lift `M` to `combTree nC`: spine columns (`2k`) are `true`, tooth columns (`2k + 1`) copy `M · k`. -/
def combLift {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    Fin nR → Fin (2 * nC + 1) → Bool :=
  spineLiftMatrix isCombTooth unCombTooth M

/-- Two-sided comb lift making any matrix bitree-convex on subcubic combs `(combTree nC, combTree nR)`. -/
def biCombLift {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    Fin (2 * nR + 1) → Fin (2 * nC + 1) → Bool :=
  PlanarIntervals.transposeMatrix
    (combLift (PlanarIntervals.transposeMatrix (combLift M)))

private theorem combTree_iterParent_even_of_pos (nC : Nat) :
    ∀ (m : Nat) (z : Fin (2 * nC + 1)), 1 ≤ m →
      (NPCompleteness.iterParent (combTree nC) m z).val % 2 = 0
  | 0, _, hm => by omega
  | 1, z, _ => by
    dsimp [NPCompleteness.iterParent, combTree]
    omega
  | m + 2, z, _ => by
    dsimp [NPCompleteness.iterParent]
    exact combTree_iterParent_even_of_pos nC (m + 1) ((combTree nC).parent z) (by omega)

theorem combLift_rowTreeConvex {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    IsRowTreeConvex (combLift M) (combTree nC) := by
  intro i
  right
  refine ⟨(combTree nC).root, ⟨?_, fun _ => NPCompleteness.anc_root (combTree nC) _, ?_⟩⟩
  · have hr : ¬ isCombTooth ((combTree nC).root) = true := by simp [isCombTooth, combTree]
    dsimp only [combLift, spineLiftMatrix, spineLiftVec]
    exact dif_neg hr
  · intro x y hx _ hanc_yx
    by_cases hy : isCombTooth y = true
    · rcases hanc_yx with ⟨_, hit⟩
      by_cases hm : 1 ≤ (combTree nC).depth x - (combTree nC).depth y
      · exfalso
        have hev := combTree_iterParent_even_of_pos nC
          ((combTree nC).depth x - (combTree nC).depth y) x hm
        rw [hit] at hev
        have hodd : y.val % 2 = 1 := of_decide_eq_true hy
        omega
      · have h0 : (combTree nC).depth x - (combTree nC).depth y = 0 := by omega
        rw [h0] at hit
        dsimp [NPCompleteness.iterParent] at hit
        rwa [← hit]
    · dsimp only [combLift, spineLiftMatrix, spineLiftVec]
      exact dif_neg hy

theorem biCombLift_bitreeConvex {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    IsBitreeConvex (biCombLift M) (combTree nC) (combTree nR) :=
  ⟨rowSpineLift_preserves_rowTreeConvex isCombTooth unCombTooth (combLift_rowTreeConvex M),
   combLift_rowTreeConvex (PlanarIntervals.transposeMatrix (combLift M))⟩

theorem combLift_isGammaFree {nR nC : Nat} {M : Fin nR → Fin nC → Bool}
    {rKey : Fin nR → Nat} {cKey : Fin nC → Nat}
    (hgf : NPCompleteness.IsGammaFree M rKey cKey) :
    NPCompleteness.IsGammaFree (combLift M) rKey
      (spineLiftColKey isCombTooth unCombTooth cKey) := by
  refine spineLift_isGammaFree isCombTooth unCombTooth combEmb (fun j hj => ?_) hgf
  have hodd : j.val % 2 = 1 := of_decide_eq_true hj
  exact Fin.ext (by dsimp [combEmb, unCombTooth]; omega)

theorem biCombLift_isGammaFree {nR nC : Nat} {M : Fin nR → Fin nC → Bool}
    {rKey : Fin nR → Nat} {cKey : Fin nC → Nat}
    (hgf : NPCompleteness.IsGammaFree M rKey cKey) :
    NPCompleteness.IsGammaFree (biCombLift M)
      (spineLiftColKey isCombTooth unCombTooth rKey)
      (spineLiftColKey isCombTooth unCombTooth cKey) :=
  isGammaFree_transpose (combLift_isGammaFree (isGammaFree_transpose (combLift_isGammaFree hgf)))

theorem combLift_chainBags_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    NPCompleteness.MatrixChainBags (combLift M) ↔ NPCompleteness.MatrixChainBags M := by
  refine spineLift_chainBags_iff isCombTooth unCombTooth combEmb
    (fun k => decide_eq_true (by dsimp [combEmb]; omega))
    (fun k => Fin.ext (by dsimp [unCombTooth, combEmb]; omega)) M

theorem biCombLift_chainBags_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    NPCompleteness.MatrixChainBags (biCombLift M) ↔ NPCompleteness.MatrixChainBags M := by
  dsimp [biCombLift]
  rw [npMatrixChainBags_iff_piMatrixChainBags, PlanarIntervals.matrixChainBags_transpose_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags, combLift_chainBags_iff,
      npMatrixChainBags_iff_piMatrixChainBags, PlanarIntervals.matrixChainBags_transpose_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags, combLift_chainBags_iff]

/-- Exact-3-CNF reduction matrix lifted to a subcubic comb bitree-convex `Γ`-free matrix. -/
def sat3CombMatrix {n : Nat} (F : List (NPCompleteness.Clause3 n)) :
    Fin (2 * sat3MatrixDim F + 1) →
      Fin (2 * sat3MatrixDim F + 1) → Bool :=
  biCombLift (NPCompleteness.sat3ToMatrix F)

/-- **Theorem 3b (Subcubic Comb / Caterpillar Bitree-Convex NP-Completeness)**:
    Every Exact-3-CNF formula `F` reduces to `sat3CombMatrix F`, which is simultaneously:
    (1) bitree-convex on subcubic comb host trees `(combTree _, combTree _)` with `∀ v, treeDeg ≤ 3`,
    (2) `Γ`-free (totally balanced) and chordal bipartite, and
    (3) chain-bag decomposable iff `F` is satisfiable (`Sat3 F ↔ MatrixChainBags (sat3CombMatrix F)`). -/
theorem sat3_iff_biCombLift_chainBags {n : Nat} (F : List (NPCompleteness.Clause3 n)) :
    IsBitreeConvex (sat3CombMatrix F)
      (combTree (sat3MatrixDim F))
      (combTree (sat3MatrixDim F)) ∧
    (∀ v, treeDeg (combTree (sat3MatrixDim F)) v ≤ 3) ∧
    (∃ rKey cKey, NPCompleteness.IsGammaFree (sat3CombMatrix F) rKey cKey) ∧
    NPCompleteness.ChordalBipartite (sat3CombMatrix F) ∧
    (NPCompleteness.Sat3 F ↔ NPCompleteness.MatrixChainBags (sat3CombMatrix F)) := by
  obtain ⟨hgf, _, hsat⟩ := NPCompleteness.sat3_iff_matrixChainBags F
  have hgf' := biCombLift_isGammaFree hgf
  exact ⟨biCombLift_bitreeConvex _,
    combTree_subcubic _,
    ⟨_, _, hgf'⟩,
    NPCompleteness.chordalBipartite_of_gammaFree hgf',
    hsat.trans (biCombLift_chainBags_iff _).symm⟩

end TreeConvexNPCompleteness

/-! ## Section 5: `k`-Chain Column Partitions, Bipartite-Hole Bounds, and Exact 4-Leaf Obstruction Rigidity

We close the Step 6 boundary analysis along two complementary axes:
1. **`k`-Chain Column Partitions (`IsKChainColMatrix`)**:
   If the columns of `A` partition into `k` chains under column dominance (`ColDom`), then `A` has
   **no induced bipartite hole of half-length `m > k`** (`kChain_no_bipartiteHole_gt`), which is
   **sharp for every `k ≥ 3`** (`cycleHoleMatrix_isKChainCol`, `cycleHoleMatrix_hasHole`).
   In particular:
   - Every `2`-chain column matrix is unconditionally chordal bipartite (`twoChain_chordalBipartite`).
   - A `3`-chain column matrix is chordal bipartite iff it has no induced `6`-hole (`C₆`)
     (`threeChain_chordalBipartite_iff_no_sixHole`).
2. **Exact 4-Leaf Double-Star Realization & Universal Host-Tree Rigidity of `gammaFreeWitness6`**:
   The minimal `6 × 6` `Γ`-free non-chain-bag obstruction `PlanarIntervals.gammaFreeWitness6` is
   simultaneously bitree-convex on explicit **subcubic (`treeDeg ≤ 3`), 4-leaf double-star host trees**
   `(w6ColTree, w6RowTree)` (`gammaFreeWitness6_fourLeaf_bitree_obstruction`), AND universally rigid:
   **every** row host tree `t : FinRootedTree 6` with `IsRowTreeConvex gammaFreeWitness6 t` satisfies
   `leafCount t = 4` (`witness6_rowHostTree_leafCount_eq_four`), and **every** column host tree `t`
   with `IsColTreeConvex gammaFreeWitness6 t` satisfies `leafCount t = 4`
   (`witness6_colHostTree_leafCount_eq_four`). -/

section KChainAndObstructionBounds

/-! ### 5A. `k`-Chain Column Partitions & Sharp Bipartite-Hole Bounds -/

/-- Column dominance: every `true` row of column `c₁` is also `true` in column `c₂`. -/
def ColDom {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (c₁ c₂ : Fin nC) : Prop :=
  ∀ i : Fin nR, A i c₁ = true → A i c₂ = true

/-- Matrix `A` has a `k`-chain column partition when its columns can be colored with `Fin k`
    so that any two monochromatic columns are comparable under `ColDom`. -/
def IsKChainColMatrix {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (k : Nat) : Prop :=
  ∃ chainId : Fin nC → Fin k,
    ∀ c₁ c₂ : Fin nC, chainId c₁ = chainId c₂ → ColDom A c₁ c₂ ∨ ColDom A c₂ c₁

/-- Along any induced `2m`-hole (`m ≥ 3`), no two distinct hole columns can belong to the same
    dominance chain. -/
theorem kChain_hole_chainId_inj {nR nC k m : Nat}
    {A : Fin nR → Fin nC → Bool} {r : Nat → Fin nR} {c : Nat → Fin nC}
    {chainId : Fin nC → Fin k}
    (hm : 3 ≤ m)
    (hhole : NPCompleteness.BipartiteHole A m r c)
    (hchain : ∀ c₁ c₂ : Fin nC, chainId c₁ = chainId c₂ → ColDom A c₁ c₂ ∨ ColDom A c₂ c₁) :
    ∀ j₁ j₂ : Nat, j₁ < j₂ → j₂ < m → chainId (c j₁) ≠ chainId (c j₂) := by
  intro j₁ j₂ hlt hj₂ heq
  have hj₁ : j₁ < m := by omega
  have hn₁ : NPCompleteness.cycNext m j₁ < m := by
    dsimp [NPCompleteness.cycNext]; split <;> omega
  have hn₂ : NPCompleteness.cycNext m j₂ < m := by
    dsimp [NPCompleteness.cycNext]; split <;> omega
  have h1a : A (r j₁) (c j₁) = true := (hhole.2 j₁ j₁ hj₁ hj₁).mpr (Or.inl rfl)
  have h1b : A (r (NPCompleteness.cycNext m j₁)) (c j₁) = true :=
    (hhole.2 _ j₁ hn₁ hj₁).mpr (Or.inr rfl)
  have h2a : A (r j₂) (c j₂) = true := (hhole.2 j₂ j₂ hj₂ hj₂).mpr (Or.inl rfl)
  have h2b : A (r (NPCompleteness.cycNext m j₂)) (c j₂) = true :=
    (hhole.2 _ j₂ hn₂ hj₂).mpr (Or.inr rfl)
  rcases hchain (c j₁) (c j₂) heq with hdom | hdom
  · have hm1 := (hhole.2 j₁ j₂ hj₁ hj₂).mp (hdom _ h1a)
    have hm2 := (hhole.2 _ j₂ hn₁ hj₂).mp (hdom _ h1b)
    dsimp only [NPCompleteness.cycNext] at hm1 hm2
    by_cases hc₁ : j₁ + 1 = m <;> by_cases hc₂ : j₂ + 1 = m <;>
      simp only [hc₁, hc₂, ↓reduceIte] at hm1 hm2 <;> omega
  · have hm1 := (hhole.2 j₂ j₁ hj₂ hj₁).mp (hdom _ h2a)
    have hm2 := (hhole.2 _ j₁ hn₂ hj₁).mp (hdom _ h2b)
    dsimp only [NPCompleteness.cycNext] at hm1 hm2
    by_cases hc₁ : j₁ + 1 = m <;> by_cases hc₂ : j₂ + 1 = m <;>
      simp only [hc₁, hc₂, ↓reduceIte] at hm1 hm2 <;> omega

/-- **Theorem 4a (`k`-Chain Bipartite-Hole Upper Bound)**:
    Every `k`-chain column matrix has zero induced `2m`-holes for all `m ≥ 3` with `m > k`. -/
theorem kChain_no_bipartiteHole_gt {nR nC k m : Nat}
    {A : Fin nR → Fin nC → Bool} {r : Nat → Fin nR} {c : Nat → Fin nC}
    (hk : IsKChainColMatrix A k) (hm : 3 ≤ m) (hgt : k < m) :
    ¬ NPCompleteness.BipartiteHole A m r c := by
  intro hhole
  obtain ⟨chainId, hchain⟩ := hk
  let L : List (Fin k) := (PlanarIntervals.finList m).map (fun t => chainId (c t.val))
  have hnd : L.Nodup := by
    refine nodup_map_of_inj (fun a b hab => ?_) (PlanarIntervals.nodup_finList m)
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hlt
    · exact absurd hab (kChain_hole_chainId_inj hm hhole hchain a.val b.val hlt b.isLt)
    · exact Fin.ext heq
    · exact absurd hab.symm (kChain_hole_chainId_inj hm hhole hchain b.val a.val hlt a.isLt)
  have hsub : L ⊆ PlanarIntervals.finList k := fun x _ => PlanarIntervals.mem_finList x
  have hle := NPCompleteness.nodup_length_le_of_subset hnd hsub
  have hlenL : L.length = m := by simp [L, PlanarIntervals.length_finList]
  rw [hlenL, PlanarIntervals.length_finList] at hle
  omega

/-- **Theorem 4b (2-Chain Chordal-Bipartite Theorem)**:
    Every `2`-chain column matrix is unconditionally chordal bipartite. -/
theorem twoChain_chordalBipartite {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (h2 : IsKChainColMatrix A 2) :
    NPCompleteness.ChordalBipartite A :=
  fun _ _ _ hm => kChain_no_bipartiteHole_gt h2 hm (by omega)

/-- **Theorem 4c (3-Chain `C₆`-Reduction for Chordal Bipartiteness)**:
    A `3`-chain column matrix is chordal bipartite iff it contains no induced `6`-hole (`m = 3`). -/
theorem threeChain_chordalBipartite_iff_no_sixHole {nR nC : Nat}
    {A : Fin nR → Fin nC → Bool} (h3 : IsKChainColMatrix A 3) :
    NPCompleteness.ChordalBipartite A ↔
      ∀ (r : Nat → Fin nR) (c : Nat → Fin nC), ¬ NPCompleteness.BipartiteHole A 3 r c := by
  constructor
  · exact fun hcb r c => hcb 3 r c (by decide)
  · intro hno3 m r c hm
    by_cases hm3 : m = 3
    · subst hm3; exact hno3 r c
    · exact kChain_no_bipartiteHole_gt h3 hm (by omega)

/-- Canonical `k × k` cyclic `2k`-hole matrix achieving half-length `m = k`. -/
def cycleHoleMatrix (k : Nat) : Fin k → Fin k → Bool :=
  fun i j => decide (i.val = j.val ∨ i.val = NPCompleteness.cycNext k j.val)

/-- `cycleHoleMatrix k` trivially admits a `k`-chain column partition (`1` column per chain). -/
theorem cycleHoleMatrix_isKChainCol (k : Nat) :
    IsKChainColMatrix (cycleHoleMatrix k) k :=
  ⟨id, fun _ _ h => by subst h; exact Or.inl (fun _ hi => hi)⟩

/-- **Sharpness of Theorem 4a**: For every `k ≥ 3`, `cycleHoleMatrix k` is a `k`-chain column
    matrix containing an induced `2k`-hole (`BipartiteHole _ k`). -/
theorem cycleHoleMatrix_hasHole {k : Nat} (hk : 3 ≤ k) :
    ∃ (r c : Nat → Fin k), NPCompleteness.BipartiteHole (cycleHoleMatrix k) k r c := by
  have hk0 : 0 < k := by omega
  let idx : Nat → Fin k := fun t => ⟨t % k, Nat.mod_lt t hk0⟩
  refine ⟨idx, idx, ?_, ?_⟩
  · intro i j hij hjk
    have hi : i % k = i := Nat.mod_eq_of_lt (by omega)
    have hj : j % k = j := Nat.mod_eq_of_lt hjk
    have hne : idx i ≠ idx j := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [idx] at hv
      omega
    exact ⟨hne, hne⟩
  · intro i j hik hjk
    have hi : i % k = i := Nat.mod_eq_of_lt hik
    have hj : j % k = j := Nat.mod_eq_of_lt hjk
    dsimp [cycleHoleMatrix, idx]
    rw [decide_eq_true_eq, hi, hj]

/-! ### 5B. Exact 4-Leaf Double-Star Realization & Universal Rigidity of `gammaFreeWitness6` -/

/-- Triangle inequality for the undirected shortest-path metric `treeDist`. -/
theorem treeDist_triangle {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y z : Fin n) :
    treeDist t x z ≤ treeDist t x y + treeDist t y z := by
  have hax := NPCompleteness.lcaDepth_le_left t x y
  have hay := NPCompleteness.lcaDepth_le_right t x y
  have hby := NPCompleteness.lcaDepth_le_left t y z
  have hbz := NPCompleteness.lcaDepth_le_right t y z
  have hcx := NPCompleteness.lcaDepth_le_left t x z
  have hcz := NPCompleteness.lcaDepth_le_right t x z
  have hultra := NPCompleteness.lcaDepth_ultrametric t x y z
  unfold treeDist
  by_cases hcmp : NPCompleteness.lcaDepth t x y ≤ NPCompleteness.lcaDepth t y z
  · rw [Nat.min_eq_left hcmp] at hultra; omega
  · have hcmp' : NPCompleteness.lcaDepth t y z ≤ NPCompleteness.lcaDepth t x y := by omega
    rw [Nat.min_eq_right hcmp'] at hultra; omega

theorem treeDist_pos_of_ne {n : Nat} (t : NPCompleteness.FinRootedTree n) {x y : Fin n}
    (hne : x ≠ y) : 1 ≤ treeDist t x y := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨c, hcd, hcx, hcy⟩ := NPCompleteness.lcaDepth_spec t x y
  have hx := hcx.1
  have hy := hcy.1
  have hd0 : t.depth x + t.depth y - 2 * t.depth c = 0 := by
    unfold treeDist at hnot
    omega
  have hdx : t.depth x - t.depth c = 0 := by omega
  have hdy : t.depth y - t.depth c = 0 := by omega
  have hxc : x = c := by
    have hit := hcx.2
    rw [hdx] at hit
    exact hit
  have hyc : y = c := by
    have hit := hcy.2
    rw [hdy] at hit
    exact hit
  exact hne (hxc.trans hyc.symm)

private theorem treeAdj_parent_depth {n : Nat} (t : NPCompleteness.FinRootedTree n) {x y : Fin n}
    (hadj : treeAdj t x y = true) :
    (t.parent x = y ∧ t.depth x = t.depth y + 1) ∨
      (t.parent y = x ∧ t.depth y = t.depth x + 1) := by
  obtain ⟨hne, hp | hp⟩ := of_decide_eq_true hadj
  · left
    have hxr : x ≠ t.root := fun hr => by
      subst hr
      exact hne (t.parent_root.symm.trans hp)
    have hdp := t.depth_parent x hxr
    rw [hp] at hdp
    exact ⟨hp, by omega⟩
  · right
    have hyr : y ≠ t.root := fun hr => by
      subst hr
      exact hne (hp.symm.trans t.parent_root)
    have hdp := t.depth_parent y hyr
    rw [hp] at hdp
    exact ⟨hp, by omega⟩

theorem treeDist_eq_one_of_treeAdj {n : Nat} (t : NPCompleteness.FinRootedTree n) {x y : Fin n}
    (hadj : treeAdj t x y = true) : treeDist t x y = 1 := by
  rcases treeAdj_parent_depth t hadj with ⟨hp, hd⟩ | ⟨hp, hd⟩
  · have hayx : NPCompleteness.anc t y x :=
      ⟨by omega, by simp [NPCompleteness.iterParent, show t.depth x - t.depth y = 1 by omega, hp]⟩
    have hl1 := NPCompleteness.depth_le_lcaDepth_of_anc t hayx (NPCompleteness.anc_refl t y)
    have hl2 := NPCompleteness.lcaDepth_le_right t x y
    unfold treeDist
    omega
  · have haxy : NPCompleteness.anc t x y :=
      ⟨by omega, by simp [NPCompleteness.iterParent, show t.depth y - t.depth x = 1 by omega, hp]⟩
    have hl1 := NPCompleteness.depth_le_lcaDepth_of_anc t (NPCompleteness.anc_refl t x) haxy
    have hl2 := NPCompleteness.lcaDepth_le_left t x y
    unfold treeDist
    omega

theorem treeAdj_of_treeDist_eq_one {n : Nat} (t : NPCompleteness.FinRootedTree n) {x y : Fin n}
    (hd : treeDist t x y = 1) : treeAdj t x y = true := by
  have hne : x ≠ y := fun h => by subst h; rw [treeDist_self] at hd; omega
  obtain ⟨c, hcd, hcx, hcy⟩ := NPCompleteness.lcaDepth_spec t x y
  have hx := hcx.1
  have hy := hcy.1
  have hsum : (t.depth x - t.depth c) + (t.depth y - t.depth c) = 1 := by
    unfold treeDist at hd
    omega
  by_cases hxc0 : t.depth x - t.depth c = 0
  · have hyc1 : t.depth y - t.depth c = 1 := by omega
    have hxc : x = c := by have hit := hcx.2; rw [hxc0] at hit; exact hit
    have hpyc : t.parent y = c := by
      have hit := hcy.2; rw [hyc1] at hit; simpa [NPCompleteness.iterParent] using hit
    exact decide_eq_true ⟨hne, Or.inr (hpyc.trans hxc.symm)⟩
  · have hxc1 : t.depth x - t.depth c = 1 := by omega
    have hyc0 : t.depth y - t.depth c = 0 := by omega
    have hyc : y = c := by have hit := hcy.2; rw [hyc0] at hit; exact hit
    have hpxc : t.parent x = c := by
      have hit := hcx.2; rw [hxc1] at hit; simpa [NPCompleteness.iterParent] using hit
    exact decide_eq_true ⟨hne, Or.inl (hpxc.trans hyc.symm)⟩

private theorem no_triangle_treeAdj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {a b c : Fin n}
    (h1 : treeAdj t a b = true) (h2 : treeAdj t b c = true) (h3 : treeAdj t c a = true) :
    False := by
  rcases treeAdj_parent_depth t h1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases treeAdj_parent_depth t h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases treeAdj_parent_depth t h3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem no_fourCycle_treeAdj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {x u v y : Fin n}
    (h1 : treeAdj t x u = true) (h2 : treeAdj t u v = true)
    (h3 : treeAdj t v y = true) (h4 : treeAdj t y x = true)
    (hxv : x ≠ v) (huy : u ≠ y) : False := by
  rcases treeAdj_parent_depth t h1 with ⟨hp1, hd1⟩ | ⟨hp1, hd1⟩
  · have hp4' : t.parent y = x ∧ t.depth y = t.depth x + 1 := by
      rcases treeAdj_parent_depth t h4 with h | ⟨hp4, _⟩
      · exact h
      · exact absurd (hp1.symm.trans hp4) huy
    have hp3' : t.parent v = y ∧ t.depth v = t.depth y + 1 := by
      rcases treeAdj_parent_depth t h3 with h | ⟨hp3, _⟩
      · exact h
      · exact absurd (hp3.symm.trans hp4'.1) hxv.symm
    rcases treeAdj_parent_depth t h2 with ⟨_, hd2⟩ | ⟨hp2, _⟩
    · have := hp3'.2; have := hp4'.2; omega
    · exact huy (hp2.symm.trans hp3'.1)
  · have hp2' : t.parent v = u ∧ t.depth v = t.depth u + 1 := by
      rcases treeAdj_parent_depth t h2 with ⟨hp2, _⟩ | h
      · exact absurd (hp1.symm.trans hp2) hxv
      · exact h
    have hp3' : t.parent y = v ∧ t.depth y = t.depth v + 1 := by
      rcases treeAdj_parent_depth t h3 with ⟨hp3, _⟩ | h
      · exact absurd (hp2'.1.symm.trans hp3) huy
      · exact h
    rcases treeAdj_parent_depth t h4 with ⟨hp4, _⟩ | ⟨_, hd4⟩
    · exact hxv (hp4.symm.trans hp3'.1)
    · have := hp2'.2; have := hp3'.2; omega

private theorem geodesic_of_two_adj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {x u y : Fin n}
    (h1 : treeAdj t x u = true) (h2 : treeAdj t u y = true) (hxy : x ≠ y) :
    treeDist t x u + treeDist t u y = treeDist t x y := by
  have d1 := treeDist_eq_one_of_treeAdj t h1
  have d2 := treeDist_eq_one_of_treeAdj t h2
  have htri := treeDist_triangle t x u y
  have hpos := treeDist_pos_of_ne t hxy
  have hlx := NPCompleteness.lcaDepth_le_left t x y
  have hly := NPCompleteness.lcaDepth_le_right t x y
  have hpar : (treeDist t x y) % 2 = 0 := by
    unfold treeDist
    rcases treeAdj_parent_depth t h1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases treeAdj_parent_depth t h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rw [d1, d2] at htri ⊢
  omega

private theorem geodesic_of_three_adj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {x u v y : Fin n}
    (h1 : treeAdj t x u = true) (h2 : treeAdj t u v = true) (h3 : treeAdj t v y = true)
    (hxv : x ≠ v) (huy : u ≠ y) :
    treeDist t x u + treeDist t u y = treeDist t x y := by
  have d1 := treeDist_eq_one_of_treeAdj t h1
  have duy : treeDist t u y = 2 := by
    have hg := geodesic_of_two_adj t h2 h3 huy
    rw [treeDist_eq_one_of_treeAdj t h2, treeDist_eq_one_of_treeAdj t h3] at hg
    omega
  have htri := treeDist_triangle t x u y
  have hlx := NPCompleteness.lcaDepth_le_left t x y
  have hly := NPCompleteness.lcaDepth_le_right t x y
  have hpar : (treeDist t x y) % 2 = 1 := by
    unfold treeDist
    rcases treeAdj_parent_depth t h1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases treeAdj_parent_depth t h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases treeAdj_parent_depth t h3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hne1 : treeDist t x y ≠ 1 := fun hd1 =>
    no_fourCycle_treeAdj t h1 h2 h3
      (by rw [treeAdj_symm]; exact treeAdj_of_treeDist_eq_one t hd1) hxv huy
  rw [d1, duy] at htri ⊢
  omega

/-- Any 2-element tree-convex set `{x, y}` (`x ≠ y`) must be an edge of the host tree. -/
theorem twoElem_convex_treeAdj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {S : Fin n → Bool} {x y : Fin n}
    (hconv : IsTreeConvexSet t S) (hne : x ≠ y) (hx : S x = true) (hy : S y = true)
    (honly : ∀ z : Fin n, S z = true → z = x ∨ z = y) :
    treeAdj t x y = true := by
  apply Classical.byContradiction
  intro hnot
  have hd_ne1 : treeDist t x y ≠ 1 := fun hd1 => hnot (treeAdj_of_treeDist_eq_one t hd1)
  have hd_pos := treeDist_pos_of_ne t hne
  rcases hconv with hemp | ⟨r, hroot⟩
  · rw [hemp x] at hx; cases hx
  · rcases honly r hroot.mem with hrx | hry
    · subst hrx
      have hxy : NPCompleteness.anc t r y := hroot.above hy
      have hl1 := NPCompleteness.depth_le_lcaDepth_of_anc t (NPCompleteness.anc_refl t r) hxy
      have hl2 := NPCompleteness.lcaDepth_le_left t r y
      have hdy_ge : t.depth r + 2 ≤ t.depth y := by unfold treeDist at hd_ne1 hd_pos; omega
      have hyr : y ≠ t.root := fun hr => by subst hr; rw [t.depth_root] at hdy_ge; omega
      have hdp := t.depth_parent y hyr
      have hpy_anc : NPCompleteness.anc t (t.parent y) y :=
        ⟨by omega, by simp [NPCompleteness.iterParent, show t.depth y - t.depth (t.parent y) = 1 by omega]⟩
      have hxp_anc : NPCompleteness.anc t r (t.parent y) :=
        NPCompleteness.anc_along t hxy hpy_anc (by omega)
      have hSpy : S (t.parent y) = true := hroot.path hy hxp_anc hpy_anc
      rcases honly (t.parent y) hSpy with heq | heq <;> (rw [heq] at hdp; omega)
    · subst hry
      have hyx : NPCompleteness.anc t r x := hroot.above hx
      have hl1 := NPCompleteness.depth_le_lcaDepth_of_anc t hyx (NPCompleteness.anc_refl t r)
      have hl2 := NPCompleteness.lcaDepth_le_right t x r
      have hdx_ge : t.depth r + 2 ≤ t.depth x := by unfold treeDist at hd_ne1 hd_pos; omega
      have hxr : x ≠ t.root := fun hr => by subst hr; rw [t.depth_root] at hdx_ge; omega
      have hdp := t.depth_parent x hxr
      have hpx_anc : NPCompleteness.anc t (t.parent x) x :=
        ⟨by omega, by simp [NPCompleteness.iterParent, show t.depth x - t.depth (t.parent x) = 1 by omega]⟩
      have hyp_anc : NPCompleteness.anc t r (t.parent x) :=
        NPCompleteness.anc_along t hyx hpx_anc (by omega)
      have hSpx : S (t.parent x) = true := hroot.path hx hyp_anc hpx_anc
      rcases honly (t.parent x) hSpx with heq | heq <;> (rw [heq] at hdp; omega)

private theorem isTreeLeaf_of_unique_adj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {u h : Fin n} (huniq : ∀ w : Fin n, treeAdj t u w = true ↔ w = h) :
    isTreeLeaf t u := by
  let nbrs := (PlanarIntervals.finList n).filter (fun w => treeAdj t u w)
  have hsub1 : ([h] : List (Fin n)) ⊆ nbrs := by
    intro w hw
    rcases List.mem_cons.mp hw with hw_eq | hnil
    · rw [hw_eq]
      exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList h, (huniq h).mpr rfl⟩
    · nomatch hnil
  have hsub2 : nbrs ⊆ ([h] : List (Fin n)) := by
    intro w hw
    exact List.mem_cons.mpr (Or.inl ((huniq w).mp (List.mem_filter.mp hw).2))
  have hnd1 : ([h] : List (Fin n)).Nodup := by
    rw [List.nodup_cons]
    exact ⟨List.not_mem_nil, List.Pairwise.nil⟩
  have hnd2 : nbrs.Nodup := (PlanarIntervals.nodup_finList n).filter _
  have hle1 := NPCompleteness.nodup_length_le_of_subset hnd1 hsub1
  have hle2 := NPCompleteness.nodup_length_le_of_subset hnd2 hsub2
  dsimp [isTreeLeaf, treeDeg, nbrs] at hle1 hle2 ⊢
  simp at hle1 hle2
  omega

private theorem not_isTreeLeaf_of_two_adj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {u w₁ w₂ : Fin n} (hne : w₁ ≠ w₂)
    (h1 : treeAdj t u w₁ = true) (h2 : treeAdj t u w₂ = true) :
    ¬ isTreeLeaf t u := by
  intro hleaf
  let nbrs := (PlanarIntervals.finList n).filter (fun w => treeAdj t u w)
  have hsub : ([w₁, w₂] : List (Fin n)) ⊆ nbrs := by
    intro z hz
    rcases List.mem_cons.mp hz with hz1 | hz'
    · rw [hz1]; exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList w₁, h1⟩
    · rcases List.mem_cons.mp hz' with hz2 | hnil
      · rw [hz2]; exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList w₂, h2⟩
      · nomatch hnil
  have hnd : ([w₁, w₂] : List (Fin n)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ⟨List.not_mem_nil, List.Pairwise.nil⟩⟩
    rcases List.mem_cons.mp hm with heq | hnil
    · exact hne heq
    · nomatch hnil
  have hge2 := NPCompleteness.nodup_length_le_of_subset hnd hsub
  dsimp [isTreeLeaf, treeDeg, nbrs] at hleaf hge2
  simp at hge2
  omega

private theorem doubleStar_leaf_of_omitted (t : NPCompleteness.FinRootedTree 6)
    {u v x y h₁ h₂ : Fin 6} {S : Fin 6 → Bool}
    (hcover : ∀ w : Fin 6, w = u ∨ w = v ∨ w = x ∨ w = y ∨ w = h₁ ∨ w = h₂)
    (hh₁₂ : h₁ ≠ h₂) (hh₁y : h₁ ≠ y) (hh₁v : h₁ ≠ v) (huh₂ : u ≠ h₂)
    (eu : treeAdj t u h₁ = true) (ex : treeAdj t x h₁ = true) (ev : treeAdj t v h₂ = true)
    (hS : IsTreeConvexSet t S)
    (hSh₁ : S h₁ = true) (hSh₂ : S h₂ = true) (hSy : S y = true) (hSu : S u = false) :
    isTreeLeaf t u := by
  have hpath := (isTreeConvexSet_iff_pathConvex t S).mp hS
  have heh₁u : treeAdj t h₁ u = true := by rwa [treeAdj_symm]
  refine isTreeLeaf_of_unique_adj t (fun w => ⟨fun hadj => ?_, fun heq => heq ▸ eu⟩)
  rcases hcover w with hw | hw | hw | hw | hw | hw <;> subst hw
  · rw [treeAdj_irrefl] at hadj; cases hadj
  · exfalso
    have hg := geodesic_of_three_adj t heh₁u hadj ev hh₁v huh₂
    have htru := hpath h₁ h₂ u hSh₁ hSh₂ hg
    rw [hSu] at htru; cases htru
  · exact absurd heh₁u (fun h => no_triangle_treeAdj t hadj ex h)
  · exfalso
    have hg := geodesic_of_two_adj t heh₁u hadj hh₁y
    have htru := hpath h₁ w u hSh₁ hSy hg
    rw [hSu] at htru; cases htru
  · rfl
  · exfalso
    have hg := geodesic_of_two_adj t heh₁u hadj hh₁₂
    have htru := hpath h₁ w u hSh₁ hSh₂ hg
    rw [hSu] at htru; cases htru

private theorem fin6_leaves_0125_imp_leafCount_four (t : NPCompleteness.FinRootedTree 6)
    (hl0 : isTreeLeaf t ⟨0, by decide⟩)
    (hl1 : isTreeLeaf t ⟨1, by decide⟩)
    (hl2 : isTreeLeaf t ⟨2, by decide⟩)
    (hl5 : isTreeLeaf t ⟨5, by decide⟩)
    (hn3 : ¬ isTreeLeaf t ⟨3, by decide⟩)
    (hn4 : ¬ isTreeLeaf t ⟨4, by decide⟩) :
    leafCount t = 4 := by
  let L4 : List (Fin 6) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]
  let leaves := (PlanarIntervals.finList 6).filter (fun v => decide (isTreeLeaf t v))
  have hnd1 : L4.Nodup := by decide
  have hnd2 : leaves.Nodup := (PlanarIntervals.nodup_finList 6).filter _
  have hsub1 : L4 ⊆ leaves := by
    intro v hv
    rcases List.mem_cons.mp hv with hv0 | hv1
    · rw [hv0]; exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList _, decide_eq_true hl0⟩
    · rcases List.mem_cons.mp hv1 with hv1' | hv2
      · rw [hv1']; exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList _, decide_eq_true hl1⟩
      · rcases List.mem_cons.mp hv2 with hv2' | hv3
        · rw [hv2']; exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList _, decide_eq_true hl2⟩
        · rcases List.mem_cons.mp hv3 with hv5 | hnil
          · rw [hv5]; exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList _, decide_eq_true hl5⟩
          · nomatch hnil
  have hsub2 : leaves ⊆ L4 := by
    intro v hv
    have hlv : isTreeLeaf t v := of_decide_eq_true (List.mem_filter.mp hv).2
    match v with
    | ⟨0, _⟩ => simp [L4]
    | ⟨1, _⟩ => simp [L4]
    | ⟨2, _⟩ => simp [L4]
    | ⟨3, _⟩ => exact absurd hlv hn3
    | ⟨4, _⟩ => exact absurd hlv hn4
    | ⟨5, _⟩ => simp [L4]
  have hle1 := NPCompleteness.nodup_length_le_of_subset hnd1 hsub1
  have hle2 := NPCompleteness.nodup_length_le_of_subset hnd2 hsub2
  have hlen4 : L4.length = 4 := rfl
  dsimp [leafCount, leaves] at hle1 hle2 ⊢
  omega

/-- **Theorem 5a (Universal Row Host-Tree 4-Leaf Rigidity of `gammaFreeWitness6`)**:
    Every rooted tree `t : FinRootedTree 6` on which `PlanarIntervals.gammaFreeWitness6` is
    row-tree-convex has **exact leaf count `4`** (`leafCount t = 4`), with leaves `{0, 1, 2, 5}`
    and internal hubs `{3, 4}`. -/
theorem witness6_rowHostTree_leafCount_eq_four
    (t : NPCompleteness.FinRootedTree 6)
    (hconv : IsRowTreeConvex PlanarIntervals.gammaFreeWitness6 t) :
    leafCount t = 4 := by
  let v0 : Fin 6 := ⟨0, by decide⟩
  let v1 : Fin 6 := ⟨1, by decide⟩
  let v2 : Fin 6 := ⟨2, by decide⟩
  let v3 : Fin 6 := ⟨3, by decide⟩
  let v4 : Fin 6 := ⟨4, by decide⟩
  let v5 : Fin 6 := ⟨5, by decide⟩
  have e03 : treeAdj t v0 v3 = true :=
    twoElem_convex_treeAdj t (hconv v0) (by decide) rfl rfl (by decide)
  have e13 : treeAdj t v1 v3 = true :=
    twoElem_convex_treeAdj t (hconv v1) (by decide) rfl rfl (by decide)
  have e24 : treeAdj t v2 v4 = true :=
    twoElem_convex_treeAdj t (hconv v2) (by decide) rfl rfl (by decide)
  have e54 : treeAdj t v5 v4 = true :=
    twoElem_convex_treeAdj t (hconv v5) (by decide) rfl rfl (by decide)
  have hl0 : isTreeLeaf t v0 :=
    doubleStar_leaf_of_omitted t
      (u := v0) (v := v2) (x := v1) (y := v5) (h₁ := v3) (h₂ := v4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e03 e13 e24 (hconv v4) rfl rfl rfl rfl
  have hl2 : isTreeLeaf t v2 :=
    doubleStar_leaf_of_omitted t
      (u := v2) (v := v0) (x := v5) (y := v1) (h₁ := v4) (h₂ := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e24 e54 e03 (hconv v4) rfl rfl rfl rfl
  have hl1 : isTreeLeaf t v1 :=
    doubleStar_leaf_of_omitted t
      (u := v1) (v := v5) (x := v0) (y := v2) (h₁ := v3) (h₂ := v4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e13 e03 e54 (hconv v3) rfl rfl rfl rfl
  have hl5 : isTreeLeaf t v5 :=
    doubleStar_leaf_of_omitted t
      (u := v5) (v := v1) (x := v2) (y := v0) (h₁ := v4) (h₂ := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e54 e24 e13 (hconv v3) rfl rfl rfl rfl
  have hn3 : ¬ isTreeLeaf t v3 :=
    not_isTreeLeaf_of_two_adj t (w₁ := v0) (w₂ := v1) (by decide)
      (by rwa [treeAdj_symm]) (by rwa [treeAdj_symm])
  have hn4 : ¬ isTreeLeaf t v4 :=
    not_isTreeLeaf_of_two_adj t (w₁ := v2) (w₂ := v5) (by decide)
      (by rwa [treeAdj_symm]) (by rwa [treeAdj_symm])
  exact fin6_leaves_0125_imp_leafCount_four t hl0 hl1 hl2 hl5 hn3 hn4

/-- **Theorem 5b (Universal Column Host-Tree 4-Leaf Rigidity of `gammaFreeWitness6`)**:
    Every rooted tree `t : FinRootedTree 6` on which `PlanarIntervals.gammaFreeWitness6` is
    column-tree-convex has **exact leaf count `4`** (`leafCount t = 4`). -/
theorem witness6_colHostTree_leafCount_eq_four
    (t : NPCompleteness.FinRootedTree 6)
    (hconv : IsColTreeConvex PlanarIntervals.gammaFreeWitness6 t) :
    leafCount t = 4 := by
  let v0 : Fin 6 := ⟨0, by decide⟩
  let v1 : Fin 6 := ⟨1, by decide⟩
  let v2 : Fin 6 := ⟨2, by decide⟩
  let v3 : Fin 6 := ⟨3, by decide⟩
  let v4 : Fin 6 := ⟨4, by decide⟩
  let v5 : Fin 6 := ⟨5, by decide⟩
  have e03 : treeAdj t v0 v3 = true :=
    twoElem_convex_treeAdj t (hconv v0) (by decide) rfl rfl (by decide)
  have e23 : treeAdj t v2 v3 = true :=
    twoElem_convex_treeAdj t (hconv v2) (by decide) rfl rfl (by decide)
  have e14 : treeAdj t v1 v4 = true :=
    twoElem_convex_treeAdj t (hconv v1) (by decide) rfl rfl (by decide)
  have e54 : treeAdj t v5 v4 = true :=
    twoElem_convex_treeAdj t (hconv v5) (by decide) rfl rfl (by decide)
  have hl0 : isTreeLeaf t v0 :=
    doubleStar_leaf_of_omitted t
      (u := v0) (v := v1) (x := v2) (y := v5) (h₁ := v3) (h₂ := v4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e03 e23 e14 (hconv v4) rfl rfl rfl rfl
  have hl1 : isTreeLeaf t v1 :=
    doubleStar_leaf_of_omitted t
      (u := v1) (v := v0) (x := v5) (y := v2) (h₁ := v4) (h₂ := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e14 e54 e03 (hconv v4) rfl rfl rfl rfl
  have hl2 : isTreeLeaf t v2 :=
    doubleStar_leaf_of_omitted t
      (u := v2) (v := v5) (x := v0) (y := v1) (h₁ := v3) (h₂ := v4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e23 e03 e54 (hconv v3) rfl rfl rfl rfl
  have hl5 : isTreeLeaf t v5 :=
    doubleStar_leaf_of_omitted t
      (u := v5) (v := v2) (x := v1) (y := v0) (h₁ := v4) (h₂ := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      e54 e14 e23 (hconv v3) rfl rfl rfl rfl
  have hn3 : ¬ isTreeLeaf t v3 :=
    not_isTreeLeaf_of_two_adj t (w₁ := v0) (w₂ := v2) (by decide)
      (by rwa [treeAdj_symm]) (by rwa [treeAdj_symm])
  have hn4 : ¬ isTreeLeaf t v4 :=
    not_isTreeLeaf_of_two_adj t (w₁ := v1) (w₂ := v5) (by decide)
      (by rwa [treeAdj_symm]) (by rwa [treeAdj_symm])
  exact fin6_leaves_0125_imp_leafCount_four t hl0 hl1 hl2 hl5 hn3 hn4

private def w6ColParent : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩

private def w6ColDepth : Fin 6 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2

/-- Explicit subcubic 4-leaf double-star column host tree (`{0,1} — 3 — 4 — {2,5}`) for `W₆`. -/
def w6ColTree : NPCompleteness.FinRootedTree 6 where
  root := ⟨3, by decide⟩
  parent := w6ColParent
  depth := w6ColDepth
  depth_root := rfl
  parent_root := rfl
  depth_parent := fun x hx => by
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => exact absurd rfl hx
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl

private def w6RowParent : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩

private def w6RowDepth : Fin 6 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2

/-- Explicit subcubic 4-leaf double-star row host tree (`{0,2} — 3 — 4 — {1,5}`) for `W₆`. -/
def w6RowTree : NPCompleteness.FinRootedTree 6 where
  root := ⟨3, by decide⟩
  parent := w6RowParent
  depth := w6RowDepth
  depth_root := rfl
  parent_root := rfl
  depth_parent := fun x hx => by
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => exact absurd rfl hx
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl

private def isRowPathConvexBool {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (t : NPCompleteness.FinRootedTree nC) : Bool :=
  (PlanarIntervals.finList nR).all fun i =>
    (PlanarIntervals.finList nC).all fun x =>
      (PlanarIntervals.finList nC).all fun y =>
        (PlanarIntervals.finList nC).all fun z =>
          !(A i x) || !(A i y) ||
            !(decide (treeDist t x z + treeDist t z y = treeDist t x y)) || A i z

private theorem isRowTreeConvex_of_bool {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    {t : NPCompleteness.FinRootedTree nC}
    (hb : isRowPathConvexBool A t = true) :
    IsRowTreeConvex A t := by
  intro i
  rw [isTreeConvexSet_iff_pathConvex]
  intro x y z hx hy hpath
  have hi := List.all_eq_true.mp hb i (PlanarIntervals.mem_finList i)
  have hx' := List.all_eq_true.mp hi x (PlanarIntervals.mem_finList x)
  have hy' := List.all_eq_true.mp hx' y (PlanarIntervals.mem_finList y)
  have hz' := List.all_eq_true.mp hy' z (PlanarIntervals.mem_finList z)
  have hp : decide (treeDist t x z + treeDist t z y = treeDist t x y) = true :=
    decide_eq_true hpath
  simpa [hx, hy, hp] using hz'

/-- **Theorem 5c (4-Leaf Subcubic Bitree-Convex `Γ`-Free Obstruction Theorem)**:
    `PlanarIntervals.gammaFreeWitness6` is simultaneously:
    (1) bitree-convex on explicit subcubic (`treeDeg ≤ 3`), 4-leaf double-star trees `(w6ColTree, w6RowTree)`,
    (2) `Γ`-free (totally balanced) and chordal bipartite,
    (3) NOT chain-bag decomposable (`¬ MatrixChainBags gammaFreeWitness6`), and
    (4) universally 4-leaf rigid on **all** row host trees and **all** column host trees. -/
theorem gammaFreeWitness6_fourLeaf_bitree_obstruction :
    IsBitreeConvex PlanarIntervals.gammaFreeWitness6 w6ColTree w6RowTree ∧
    leafCount w6ColTree = 4 ∧
    leafCount w6RowTree = 4 ∧
    (∀ v : Fin 6, treeDeg w6ColTree v ≤ 3 ∧ treeDeg w6RowTree v ≤ 3) ∧
    NPCompleteness.IsGammaFree PlanarIntervals.gammaFreeWitness6 Fin.val Fin.val ∧
    NPCompleteness.ChordalBipartite PlanarIntervals.gammaFreeWitness6 ∧
    ¬ NPCompleteness.MatrixChainBags PlanarIntervals.gammaFreeWitness6 ∧
    (∀ t : NPCompleteness.FinRootedTree 6,
      IsRowTreeConvex PlanarIntervals.gammaFreeWitness6 t → leafCount t = 4) ∧
    (∀ t : NPCompleteness.FinRootedTree 6,
      IsColTreeConvex PlanarIntervals.gammaFreeWitness6 t → leafCount t = 4) := by
  have hrow : IsRowTreeConvex PlanarIntervals.gammaFreeWitness6 w6ColTree :=
    isRowTreeConvex_of_bool (by decide)
  have hcol : IsColTreeConvex PlanarIntervals.gammaFreeWitness6 w6RowTree :=
    isRowTreeConvex_of_bool (A := PlanarIntervals.transposeMatrix PlanarIntervals.gammaFreeWitness6)
      (by decide)
  have hnot_cb : ¬ NPCompleteness.MatrixChainBags PlanarIntervals.gammaFreeWitness6 := by
    rw [npMatrixChainBags_iff_piMatrixChainBags]
    exact PlanarIntervals.gammaFreeWitness6_not_chainBags
  refine ⟨⟨hrow, hcol⟩,
    witness6_rowHostTree_leafCount_eq_four w6ColTree hrow,
    witness6_colHostTree_leafCount_eq_four w6RowTree hcol,
    by decide,
    PlanarIntervals.gammaFreeWitness6_isGammaFree,
    NPCompleteness.chordalBipartite_of_gammaFree PlanarIntervals.gammaFreeWitness6_isGammaFree,
    hnot_cb,
    witness6_rowHostTree_leafCount_eq_four,
    witness6_colHostTree_leafCount_eq_four⟩

end KChainAndObstructionBounds

/-! ## Kernel Dependency Verification -/

#print axioms isTreeConvexSet_iff_pathConvex
#print axioms rowTreeConvex_intent_dim_le_leaves
#print axioms colTreeConvex_intent_dim_le_leaves
#print axioms twoLeaf_rowTreeConvex_hasChainBags
#print axioms twoLeaf_colTreeConvex_hasChainBags
#print axioms leafCount_starTree
#print axioms starCrownMatrix_rowTreeConvex
#print axioms starCrownMatrix_hasDimLe
#print axioms starCrownMatrix_not_hasDimLe_of_lt
#print axioms starCrownMatrix_three_not_chainBags
#print axioms sat3_iff_biStarLift_chainBags
#print axioms combTree_subcubic
#print axioms sat3_iff_biCombLift_chainBags
#print axioms kChain_no_bipartiteHole_gt
#print axioms twoChain_chordalBipartite
#print axioms threeChain_chordalBipartite_iff_no_sixHole
#print axioms cycleHoleMatrix_hasHole
#print axioms witness6_rowHostTree_leafCount_eq_four
#print axioms witness6_colHostTree_leafCount_eq_four
#print axioms gammaFreeWitness6_fourLeaf_bitree_obstruction

end ChainBags.TreeConvex


