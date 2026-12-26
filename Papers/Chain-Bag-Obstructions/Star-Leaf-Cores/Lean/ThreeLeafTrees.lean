/-
Copyright (c) 2026 Math Research Contributors. All rights reserved.
 Formalization of Step 7: Complete 3-Leaf Tree-Convex Chain-Bag Dichotomy &
 Universal Leaf-Count Bipartite-Hole Bound.
 Self-contained in Lean 4.19.0 core (`Std` only, importing `TreeConvex`);
 zero `sorry`, zero `native_decide`.
-/
import TreeConvex

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace ChainBags.ThreeLeafTrees

open ChainBags.TreeConvex

/-! ## Section 1: Universal Leaf-Count Bipartite-Hole Bound & Tightness

For any `(0,1)`-matrix `A : Fin nR → Fin nC → Bool` that is row-tree-convex on a host tree `t`
(with NO restriction on `nR` or `nC`), every induced bipartite hole `C_{2m}` (`m ≥ 3`) in `A`
satisfies `m ≤ leafCount t`:
- Each hole column `c k` (`k < m`) is avoided by the consecutive `(m - 2)`-row arc
  `r ((k + 2) % m), …, r ((k + m - 1) % m)` whose union `V_k` is connected (`IsTreeConvexSet t V_k`)
  and contains every other hole column `c j` (`j ≠ k`).
- By `boolSub_iff_leaf_setDistBound`, some leaf `l_k` of `t` satisfies
  `treeDist t l_k (c k) < treeDist t l_k (c j)` for all `j ≠ k`, making `k ↦ l_k` injective into
  the leaves of `t`.

By transpose duality, the identical `m ≤ leafCount t` bound holds for column-tree-convex matrices.
Consequently:
1. Every `≤ 2`-leaf row- or column-tree-convex matrix is unconditionally chordal bipartite.
2. On any `≤ 3`-leaf host tree, `ChordalBipartite A` reduces unconditionally to `C_6`-freeness
   (`¬ ∃ r c, BipartiteHole A 3 r c`).
3. For every `ℓ ≥ 3`, `starHoleMatrix ℓ` on `starTree ℓ` (`leafCount = ℓ`) contains an induced
   `C_{2ℓ}`, proving that `m ≤ leafCount t` is sharp for all `ℓ ≥ 3`. -/

section LeafHoleBound

/-- Every `BipartiteHole A m r c` with `3 ≤ m` forces at least `3` columns (`3 ≤ nC`). -/
theorem bipartiteHole_three_le_cols {nR nC m : Nat}
    {A : Fin nR → Fin nC → Bool} {r : Nat → Fin nR} {c : Nat → Fin nC}
    (hm : 3 ≤ m) (hHole : NPCompleteness.BipartiteHole A m r c) : 3 ≤ nC := by
  have h01 : c 0 ≠ c 1 := (hHole.1 0 1 (by omega) (by omega)).2
  have h02 : c 0 ≠ c 2 := (hHole.1 0 2 (by omega) (by omega)).2
  have h12 : c 1 ≠ c 2 := (hHole.1 1 2 (by omega) (by omega)).2
  have hlt0 := (c 0).isLt
  have hlt1 := (c 1).isLt
  have hlt2 := (c 2).isLt
  have hv01 : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have hv02 : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
  have hv12 : (c 1).val ≠ (c 2).val := fun h => h12 (Fin.ext h)
  omega

/-- Bitwise boolean disjunction (`union`) of two subsets of `Fin n`. -/
def rowOr {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun j => u j || v j

/-- Bitwise union (`rowOr`) of two intersecting tree-convex sets is tree-convex. -/
theorem isTreeConvexSet_rowOr_of_inter {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {S₁ S₂ : Fin n → Bool}
    (h₁ : IsTreeConvexSet t S₁) (h₂ : IsTreeConvexSet t S₂)
    (hinter : ∃ x₀ : Fin n, S₁ x₀ = true ∧ S₂ x₀ = true) :
    IsTreeConvexSet t (rowOr S₁ S₂) := by
  obtain ⟨x₀, hx₁, hx₂⟩ := hinter
  rcases h₁ with hemp1 | ⟨a₁, hr₁⟩
  · rw [hemp1 x₀] at hx₁; cases hx₁
  rcases h₂ with hemp2 | ⟨a₂, hr₂⟩
  · rw [hemp2 x₀] at hx₂; cases hx₂
  by_cases hle : t.depth a₁ ≤ t.depth a₂
  · obtain ⟨ha12, hS1_a2⟩ := NPCompleteness.enter hr₁ hr₂ ⟨x₀, hx₁, hx₂⟩ hle
    refine Or.inr ⟨a₁, ⟨?_, ?_, ?_⟩⟩
    · dsimp only [rowOr]
      exact Bool.or_eq_true_iff.mpr (Or.inl hr₁.mem)
    · intro z hz
      dsimp only [rowOr] at hz
      rcases Bool.or_eq_true_iff.mp hz with hz1 | hz2
      · exact hr₁.above hz1
      · exact NPCompleteness.anc_trans t ha12 (hr₂.above hz2)
    · intro z y hz ha₁y hyz
      dsimp only [rowOr] at hz ⊢
      rcases Bool.or_eq_true_iff.mp hz with hz1 | hz2
      · exact Bool.or_eq_true_iff.mpr (Or.inl (hr₁.path hz1 ha₁y hyz))
      · by_cases hyd : t.depth y ≤ t.depth a₂
        · have hya₂ : NPCompleteness.anc t y a₂ :=
            NPCompleteness.anc_along t hyz (hr₂.above hz2) hyd
          exact Bool.or_eq_true_iff.mpr (Or.inl (hr₁.path hS1_a2 ha₁y hya₂))
        · have ha₂y : NPCompleteness.anc t a₂ y :=
            NPCompleteness.anc_along t (hr₂.above hz2) hyz (by omega)
          exact Bool.or_eq_true_iff.mpr (Or.inr (hr₂.path hz2 ha₂y hyz))
  · have hle' : t.depth a₂ ≤ t.depth a₁ := by omega
    obtain ⟨ha21, hS2_a1⟩ := NPCompleteness.enter hr₂ hr₁ ⟨x₀, hx₂, hx₁⟩ hle'
    refine Or.inr ⟨a₂, ⟨?_, ?_, ?_⟩⟩
    · dsimp only [rowOr]
      exact Bool.or_eq_true_iff.mpr (Or.inr hr₂.mem)
    · intro z hz
      dsimp only [rowOr] at hz
      rcases Bool.or_eq_true_iff.mp hz with hz1 | hz2
      · exact NPCompleteness.anc_trans t ha21 (hr₁.above hz1)
      · exact hr₂.above hz2
    · intro z y hz ha₂y hyz
      dsimp only [rowOr] at hz ⊢
      rcases Bool.or_eq_true_iff.mp hz with hz1 | hz2
      · by_cases hyd : t.depth y ≤ t.depth a₁
        · have hya₁ : NPCompleteness.anc t y a₁ :=
            NPCompleteness.anc_along t hyz (hr₁.above hz1) hyd
          exact Bool.or_eq_true_iff.mpr (Or.inr (hr₂.path hS2_a1 ha₂y hya₁))
        · have ha₁y : NPCompleteness.anc t a₁ y :=
            NPCompleteness.anc_along t (hr₁.above hz1) hyz (by omega)
          exact Bool.or_eq_true_iff.mpr (Or.inl (hr₁.path hz1 ha₁y hyz))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (hr₂.path hz2 ha₂y hyz))

/-- Consecutive `(s + 1)`-row bitwise union along a `BipartiteHole` starting at `(k + 2) % m`. -/
private def holeArcUnion {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (m : Nat) (r : Nat → Fin nR) (k : Nat) : Nat → (Fin nC → Bool)
  | 0 => A (r ((k + 2) % m))
  | s + 1 => rowOr (holeArcUnion A m r k s) (A (r ((k + 2 + (s + 1)) % m)))

private theorem mod_lt_two_mul (a m : Nat) (h : a < m + m) :
    a % m = if a < m then a else a - m := by
  by_cases hlt : a < m
  · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
  · rw [if_neg hlt]
    have hsub : a - m < m := by omega
    have heq : a = (a - m) + m := by omega
    conv => lhs; rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

private theorem cycNext_mod_eq (m x : Nat) (hm : 0 < m) :
    NPCompleteness.cycNext m (x % m) = (x + 1) % m := by
  have hlt : x % m < m := Nat.mod_lt x hm
  have hadd : (x + 1) % m = (x % m + 1 % m) % m := Nat.add_mod x 1 m
  by_cases hm1 : m = 1
  · subst hm1; unfold NPCompleteness.cycNext; simp [Nat.mod_one]
  · have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m, mod_lt_two_mul (x % m + 1) m (by omega)] at hadd
    unfold NPCompleteness.cycNext
    split <;> split at hadd <;> omega

private theorem holeArcUnion_spec {nR nC m : Nat}
    {A : Fin nR → Fin nC → Bool} {t : NPCompleteness.FinRootedTree nC}
    (hconv : IsRowTreeConvex A t)
    {r : Nat → Fin nR} {c : Nat → Fin nC}
    (hm : 3 ≤ m) (hHole : NPCompleteness.BipartiteHole A m r c)
    (k : Nat) (hk : k < m) :
    ∀ s : Nat, s < m - 2 →
      IsTreeConvexSet t (holeArcUnion A m r k s) ∧
      (∀ u : Nat, u ≤ s + 1 → holeArcUnion A m r k s (c ((k + 1 + u) % m)) = true) ∧
      holeArcUnion A m r k s (c k) = false
  | 0, _ => by
    dsimp only [holeArcUnion]
    have hm0 : 0 < m := by omega
    have hi_lt : (k + 2) % m < m := Nat.mod_lt _ hm0
    refine ⟨hconv _, ?_, ?_⟩
    · intro u hu
      have hj1 : (k + 1) % m < m := Nat.mod_lt _ hm0
      have hj2 : (k + 2) % m < m := hi_lt
      rcases Nat.eq_zero_or_pos u with rfl | hupos
      · simp only [Nat.add_zero]
        rw [(hHole.2 _ _ hi_lt hj1).mpr]
        right
        rw [cycNext_mod_eq m (k + 1) hm0]
      · have hu1 : u = 1 := by omega
        subst hu1
        have heq_idx : k + 1 + 1 = k + 2 := by omega
        rw [heq_idx, (hHole.2 _ _ hi_lt hj2).mpr (Or.inl rfl)]
    · apply Bool.eq_false_iff.mpr
      intro htrue
      rcases (hHole.2 _ _ hi_lt hk).mp htrue with heq0 | heq1
      · rw [mod_lt_two_mul (k + 2) m (by omega)] at heq0
        split at heq0 <;> omega
      · have hcn : NPCompleteness.cycNext m k = (k + 1) % m := by
          have h := cycNext_mod_eq m k hm0
          rwa [Nat.mod_eq_of_lt hk] at h
        rw [hcn, mod_lt_two_mul (k + 2) m (by omega), mod_lt_two_mul (k + 1) m (by omega)] at heq1
        split at heq1 <;> split at heq1 <;> omega
  | s + 1, hs => by
    obtain ⟨hconv_s, hmem_s, hfalse_s⟩ := holeArcUnion_spec hconv hm hHole k hk s (by omega)
    have hm0 : 0 < m := by omega
    let idx := (k + 2 + (s + 1)) % m
    have hidx_lt : idx < m := Nat.mod_lt _ hm0
    have hmid_idx : (k + 1 + (s + 1)) % m < m := Nat.mod_lt _ hm0
    have hmid_left : holeArcUnion A m r k s (c ((k + 1 + (s + 1)) % m)) = true :=
      hmem_s (s + 1) (Nat.le_refl _)
    have hmid_right : A (r idx) (c ((k + 1 + (s + 1)) % m)) = true := by
      rw [(hHole.2 idx _ hidx_lt hmid_idx).mpr]
      right
      rw [cycNext_mod_eq m (k + 1 + (s + 1)) hm0]
      dsimp only [idx]
      congr 1; omega
    have hend_right : A (r idx) (c ((k + 1 + (s + 2)) % m)) = true := by
      have heq : (k + 1 + (s + 2)) % m = idx := by dsimp only [idx]; congr 1; omega
      rw [heq]
      exact (hHole.2 idx idx hidx_lt hidx_lt).mpr (Or.inl rfl)
    have hk_false_right : A (r idx) (c k) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      rcases (hHole.2 idx k hidx_lt hk).mp htrue with heq0 | heq1
      · dsimp only [idx] at heq0
        rw [mod_lt_two_mul (k + 2 + (s + 1)) m (by omega)] at heq0
        split at heq0 <;> omega
      · dsimp only [idx] at heq1
        have hcn : NPCompleteness.cycNext m k = (k + 1) % m := by
          have h := cycNext_mod_eq m k hm0
          rwa [Nat.mod_eq_of_lt hk] at h
        rw [hcn, mod_lt_two_mul (k + 2 + (s + 1)) m (by omega),
            mod_lt_two_mul (k + 1) m (by omega)] at heq1
        split at heq1 <;> split at heq1 <;> omega
    dsimp only [holeArcUnion]
    refine ⟨isTreeConvexSet_rowOr_of_inter t hconv_s (hconv _)
      ⟨c ((k + 1 + (s + 1)) % m), hmid_left, hmid_right⟩, ?_, ?_⟩
    · intro u hu
      dsimp only [rowOr]
      by_cases hus : u ≤ s + 1
      · exact Bool.or_eq_true_iff.mpr (Or.inl (hmem_s u hus))
      · have hueq : u = s + 2 := by omega
        subst hueq
        exact Bool.or_eq_true_iff.mpr (Or.inr hend_right)
    · dsimp only [rowOr]
      rw [hfalse_s, hk_false_right]; rfl

private theorem nodup_map_of_inj_on_list {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: as, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_on_list f hnd.2
      (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have hab := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
    exact hnd.1 (hab ▸ hb)

/-- **Theorem 1a (Universal Leaf-Count Bipartite-Hole Bound, Row-Tree-Convex Form)**:
    If `A : Fin nR → Fin nC → Bool` is row-tree-convex on `t`, then `A` contains NO induced
    bipartite hole `C_{2m}` of half-length `m > leafCount t` (`3 ≤ m`). -/
theorem rowTreeConvex_no_bipartiteHole_gt_leafCount {nR nC m : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC)
    (hconv : IsRowTreeConvex A t) (hm : 3 ≤ m) (hgt : leafCount t < m)
    (r : Nat → Fin nR) (c : Nat → Fin nC) :
    ¬ NPCompleteness.BipartiteHole A m r c := by
  intro hHole
  have hnC : 2 ≤ nC := Nat.le_trans (by decide : 2 ≤ 3) (bipartiteHole_three_le_cols hm hHole)
  -- For each k < m, extract a leaf l_k strictly closer to c k than to every c j (j ≠ k):
  have hex_leaf : ∀ k : Fin m, ∃ l : Fin nC, isTreeLeaf t l ∧
      ∀ j : Fin m, j ≠ k → treeDist t l (c k.val) < treeDist t l (c j.val) := by
    intro ⟨k, hk⟩
    let V := holeArcUnion A m r k (m - 3)
    obtain ⟨hV_conv, hV_mem, hV_false⟩ := holeArcUnion_spec hconv hm hHole k hk (m - 3) (by omega)
    have hV_conv' : IsTreeConvexSet t V := hV_conv
    let U : Fin nC → Bool := fun x => decide (x = c k)
    have hnot_sub : ¬ PlanarIntervals.BoolSub U V := by
      intro hsub
      have hck : V (c k) = true := hsub (c k) (decide_eq_true rfl)
      dsimp only [V] at hck
      rw [hV_false] at hck; cases hck
    rw [boolSub_iff_leaf_setDistBound t hnC hV_conv'] at hnot_sub
    -- Find a leaf violating setDistBound t l V ≤ setDistBound t l U:
    have hex_viol : ∃ l : Fin nC, isTreeLeaf t l ∧ setDistBound t l U < setDistBound t l V := by
      apply Classical.byContradiction
      intro hno
      apply hnot_sub
      intro l hl
      apply Classical.byContradiction
      intro hlt
      exact hno ⟨l, hl, by omega⟩
    obtain ⟨l, hl_leaf, hlt_dist⟩ := hex_viol
    -- Since U = {c k}, treeDist t l (c k) ≤ setDistBound t l U:
    have hU_ge : treeDist t l (c k) ≤ setDistBound t l U := by
      unfold setDistBound
      let ptsU := (PlanarIntervals.finList nC).filter (fun v => U v)
      have hck_mem : c k ∈ ptsU :=
        List.mem_filter.mpr ⟨PlanarIntervals.mem_finList (c k), decide_eq_true rfl⟩
      have hneU : ptsU ≠ [] := fun hemp => by rw [hemp] at hck_mem; cases hck_mem
      rw [if_neg hneU]
      have hmin_ge : ∀ (ls : List (Fin nC)), ls ≠ [] → (∀ v ∈ ls, v = c k) →
          treeDist t l (c k) ≤ minNatList (fun v => treeDist t l v) ls := by
        intro ls hne hall
        induction ls with
        | nil => exact absurd rfl hne
        | cons a as ih =>
          have ha : a = c k := hall a List.mem_cons_self
          cases as with
          | nil => dsimp only [minNatList]; rw [ha]; exact Nat.le_refl _
          | cons b bs =>
            dsimp only [minNatList]
            rw [ha]
            exact Nat.le_min.mpr ⟨Nat.le_refl _,
              ih (by simp) (fun v hv => hall v (List.mem_cons_of_mem _ hv))⟩
      exact hmin_ge ptsU hneU (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2)
    refine ⟨l, hl_leaf, ?_⟩
    intro ⟨j, hj⟩ hne
    have hjk : j ≠ k := fun h => hne (Fin.ext h)
    -- Show V (c j) = true via u = (j + m - k - 1) % m:
    have hV_cj : V (c j) = true := by
      let u : Nat := if k < j then j - k - 1 else j + m - k - 1
      have hu_le : u ≤ m - 3 + 1 := by dsimp only [u]; split <;> omega
      have hmod_eq : (k + 1 + u) % m = j := by
        dsimp only [u]
        by_cases hkj : k < j
        · rw [if_pos hkj]
          have hsum : k + 1 + (j - k - 1) = j := by omega
          rw [hsum, Nat.mod_eq_of_lt hj]
        · rw [if_neg hkj]
          have hsum : k + 1 + (j + m - k - 1) = j + 1 * m := by omega
          rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have hmem := hV_mem u hu_le
      rw [hmod_eq] at hmem
      exact hmem
    -- Since V (c j) = true, setDistBound t l V ≤ treeDist t l (c j):
    have hV_le_cj : setDistBound t l V ≤ treeDist t l (c j) := by
      unfold setDistBound
      let ptsV := (PlanarIntervals.finList nC).filter (fun v => V v)
      have hcj_mem : c j ∈ ptsV :=
        List.mem_filter.mpr ⟨PlanarIntervals.mem_finList (c j), hV_cj⟩
      have hneV : ptsV ≠ [] := fun hemp => by rw [hemp] at hcj_mem; cases hcj_mem
      rw [if_neg hneV]
      have hmin_le : ∀ (ls : List (Fin nC)), c j ∈ ls →
          minNatList (fun v => treeDist t l v) ls ≤ treeDist t l (c j) := by
        intro ls hmem
        induction ls with
        | nil => nomatch hmem
        | cons a as ih =>
          cases as with
          | nil =>
            rcases List.mem_cons.mp hmem with rfl | hnil
            · exact Nat.le_refl _
            · nomatch hnil
          | cons b bs =>
            dsimp only [minNatList]
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact Nat.min_le_left _ _
            · exact Nat.le_trans (Nat.min_le_right _ _) (ih hrest)
      exact hmin_le ptsV hcj_mem
    exact Nat.lt_of_le_of_lt hU_ge (Nat.lt_of_lt_of_le hlt_dist hV_le_cj)
  -- Choose witness leaf `witLeaf k` for each `k : Fin m` via Classical.choose:
  let witLeaf (k : Fin m) : Fin nC := Classical.choose (hex_leaf k)
  have hwit_spec : ∀ k : Fin m, isTreeLeaf t (witLeaf k) ∧
      ∀ j : Fin m, j ≠ k → treeDist t (witLeaf k) (c k.val) < treeDist t (witLeaf k) (c j.val) :=
    fun k => Classical.choose_spec (hex_leaf k)
  have hwit_inj : ∀ k₁ k₂ : Fin m, witLeaf k₁ = witLeaf k₂ → k₁ = k₂ := by
    intro k₁ k₂ heq
    apply Classical.byContradiction
    intro hne
    have h1 := (hwit_spec k₁).2 k₂ (Ne.symm hne)
    have h2 := (hwit_spec k₂).2 k₁ hne
    rw [heq] at h1
    omega
  let chosenLeaves : List (Fin nC) := (PlanarIntervals.finList m).map witLeaf
  have hnd : chosenLeaves.Nodup :=
    nodup_map_of_inj_on_list witLeaf (PlanarIntervals.nodup_finList m)
      (fun x _ y _ => hwit_inj x y)
  have hsub : ∀ v ∈ chosenLeaves,
      v ∈ (PlanarIntervals.finList nC).filter (fun w => decide (isTreeLeaf t w)) := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList _, decide_eq_true (hwit_spec k).1⟩
  have hlen_le := NPCompleteness.nodup_length_le_of_subset hnd hsub
  have hlen_eq : chosenLeaves.length = m := by
    dsimp only [chosenLeaves]
    rw [List.length_map, PlanarIntervals.length_finList]
  unfold leafCount at hgt
  omega

/-- Transpose preserves `BipartiteHole` of the same half-length `m` (`1 ≤ m`). -/
theorem bipartiteHole_transpose {nR nC m : Nat}
    {A : Fin nR → Fin nC → Bool} {r : Nat → Fin nR} {c : Nat → Fin nC}
    (_hm : 1 ≤ m) (hHole : NPCompleteness.BipartiteHole A m r c) :
    ∃ (r' : Nat → Fin nC) (c' : Nat → Fin nR),
      NPCompleteness.BipartiteHole (PlanarIntervals.transposeMatrix A) m r' c' := by
  refine ⟨fun i => c (m - 1 - i), fun j => r (m - 1 - j), ?_, ?_⟩
  · intro i j hij hjm
    have hsub_lt : m - 1 - j < m - 1 - i := by omega
    have hsub_m : m - 1 - i < m := by omega
    obtain ⟨hr_ne, hc_ne⟩ := hHole.1 (m - 1 - j) (m - 1 - i) hsub_lt hsub_m
    exact ⟨hc_ne.symm, hr_ne.symm⟩
  · intro i j him hjm
    dsimp only [PlanarIntervals.transposeMatrix]
    rw [hHole.2 (m - 1 - j) (m - 1 - i) (by omega) (by omega)]
    unfold NPCompleteness.cycNext
    constructor
    · rintro (heq | hnx)
      · exact Or.inl (by omega)
      · split at hnx <;> split <;> omega
    · rintro (heq | hnx)
      · exact Or.inl (by omega)
      · split at hnx <;> split <;> omega

/-- `ChordalBipartite` is invariant under `transposeMatrix`. -/
theorem chordalBipartite_transpose_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    NPCompleteness.ChordalBipartite (PlanarIntervals.transposeMatrix A) ↔
      NPCompleteness.ChordalBipartite A := by
  constructor
  · intro hCB k r c hk hHole
    obtain ⟨r', c', hHole'⟩ := bipartiteHole_transpose (by omega) hHole
    exact hCB k r' c' hk hHole'
  · intro hCB k r c hk hHole
    obtain ⟨r', c', hHole'⟩ := bipartiteHole_transpose (by omega) hHole
    exact hCB k r' c' hk hHole'

/-- **Theorem 1b (Universal Leaf-Count Bipartite-Hole Bound, Column-Tree-Convex Form)**:
    If `A : Fin nR → Fin nC → Bool` is column-tree-convex on `t`, then `A` contains NO induced
    bipartite hole `C_{2m}` of half-length `m > leafCount t` (`3 ≤ m`). -/
theorem colTreeConvex_no_bipartiteHole_gt_leafCount {nR nC m : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nR)
    (hconv : IsColTreeConvex A t) (hm : 3 ≤ m) (hgt : leafCount t < m)
    (r : Nat → Fin nR) (c : Nat → Fin nC) :
    ¬ NPCompleteness.BipartiteHole A m r c := by
  intro hHole
  obtain ⟨r', c', hHole'⟩ := bipartiteHole_transpose (by omega) hHole
  exact rowTreeConvex_no_bipartiteHole_gt_leafCount
    (PlanarIntervals.transposeMatrix A) t hconv hm hgt r' c' hHole'

/-- **Corollary 1c**: Every row-tree-convex matrix on a host tree with `leafCount t ≤ 2` is
    unconditionally chordal bipartite (`ChordalBipartite A`). -/
theorem twoLeaf_rowTreeConvex_chordalBipartite {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC)
    (hconv : IsRowTreeConvex A t) (hleaves : leafCount t ≤ 2) :
    NPCompleteness.ChordalBipartite A := by
  intro m r c hm
  exact rowTreeConvex_no_bipartiteHole_gt_leafCount A t hconv hm (by omega) r c

/-- **Corollary 1d**: Every column-tree-convex matrix on a host tree with `leafCount t ≤ 2` is
    unconditionally chordal bipartite (`ChordalBipartite A`). -/
theorem twoLeaf_colTreeConvex_chordalBipartite {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nR)
    (hconv : IsColTreeConvex A t) (hleaves : leafCount t ≤ 2) :
    NPCompleteness.ChordalBipartite A := by
  intro m r c hm
  exact colTreeConvex_no_bipartiteHole_gt_leafCount A t hconv hm (by omega) r c

/-- **Corollary 1e**: On any `≤ 3`-leaf row host tree, `ChordalBipartite A` holds iff `A` has no
    induced `6`-hole (`BipartiteHole A 3`). -/
theorem threeLeaf_rowTreeConvex_chordalBipartite_iff_no_sixHole {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC)
    (hconv : IsRowTreeConvex A t) (hleaves : leafCount t ≤ 3) :
    NPCompleteness.ChordalBipartite A ↔ ¬ ∃ r c, NPCompleteness.BipartiteHole A 3 r c := by
  constructor
  · rintro hCB ⟨r, c, h3⟩
    exact hCB 3 r c (Nat.le_refl 3) h3
  · intro hno3 m r c hm hHole
    by_cases hm3 : m = 3
    · subst hm3; exact hno3 ⟨r, c, hHole⟩
    · exact rowTreeConvex_no_bipartiteHole_gt_leafCount A t hconv hm (by omega) r c hHole

/-- **Corollary 1f**: On any `≤ 3`-leaf column host tree, `ChordalBipartite A` holds iff `A` has no
    induced `6`-hole (`BipartiteHole A 3`). -/
theorem threeLeaf_colTreeConvex_chordalBipartite_iff_no_sixHole {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nR)
    (hconv : IsColTreeConvex A t) (hleaves : leafCount t ≤ 3) :
    NPCompleteness.ChordalBipartite A ↔ ¬ ∃ r c, NPCompleteness.BipartiteHole A 3 r c := by
  constructor
  · rintro hCB ⟨r, c, h3⟩
    exact hCB 3 r c (Nat.le_refl 3) h3
  · intro hno3 m r c hm hHole
    by_cases hm3 : m = 3
    · subst hm3; exact hno3 ⟨r, c, hHole⟩
    · exact colTreeConvex_no_bipartiteHole_gt_leafCount A t hconv hm (by omega) r c hHole

/-- Explicit `ℓ × (ℓ + 1)` matrix realizing an induced `2ℓ`-hole (`BipartiteHole _ ℓ`) on the
    `ℓ`-leaf star `starTree ℓ`: row `i` consists of the hub `0` together with the two consecutive
    leaves `i + 1` and `(cycNext ℓ i) + 1`. -/
def starHoleMatrix (ℓ : Nat) : Fin ℓ → Fin (ℓ + 1) → Bool :=
  fun i j =>
    decide (j.val = 0 ∨ i.val = j.val - 1 ∨ i.val = NPCompleteness.cycNext ℓ (j.val - 1))

/-- Every row of `starHoleMatrix ℓ` is a connected subtree of `starTree ℓ` rooted at hub `0`. -/
theorem starHoleMatrix_rowTreeConvex (ℓ : Nat) :
    IsRowTreeConvex (starHoleMatrix ℓ) (starTree ℓ) := by
  intro i
  refine Or.inr ⟨⟨0, Nat.zero_lt_succ ℓ⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold starHoleMatrix; exact decide_eq_true (Or.inl rfl)
  · intro x _; exact NPCompleteness.anc_root (starTree ℓ) x
  · intro x y hx _ hyx
    by_cases hy0 : y.val = 0
    · unfold starHoleMatrix; exact decide_eq_true (Or.inl hy0)
    · have hdy : (starTree ℓ).depth y = 1 := by dsimp [starTree]; rw [if_neg hy0]
      have hdx : (starTree ℓ).depth x ≤ 1 := by dsimp [starTree]; split <;> omega
      have hxy_eq : x = y := by
        have hdiff : (starTree ℓ).depth x - (starTree ℓ).depth y = 0 := by omega
        have h2 := hyx.2
        rw [hdiff] at h2
        exact h2
      exact hxy_eq ▸ hx

/-- **Theorem 1g (Sharpness of the `leafCount` Bipartite-Hole Bound for All `ℓ ≥ 3`)**:
    For every `ℓ ≥ 3`, `starHoleMatrix ℓ` is row-tree-convex on `starTree ℓ` (`leafCount = ℓ`)
    and contains an induced `2ℓ`-hole (`BipartiteHole (starHoleMatrix ℓ) ℓ`). -/
theorem starHoleMatrix_hasHole (ℓ : Nat) (hℓ : 3 ≤ ℓ) :
    ∃ (r : Nat → Fin ℓ) (c : Nat → Fin (ℓ + 1)),
      NPCompleteness.BipartiteHole (starHoleMatrix ℓ) ℓ r c := by
  have hℓ0 : 0 < ℓ := by omega
  refine ⟨fun i => ⟨i % ℓ, Nat.mod_lt i hℓ0⟩,
          fun j => ⟨(j % ℓ) + 1, Nat.succ_lt_succ (Nat.mod_lt j hℓ0)⟩, ?_, ?_⟩
  · intro i j hij hjℓ
    have hi_eq : i % ℓ = i := Nat.mod_eq_of_lt (Nat.lt_trans hij hjℓ)
    have hj_eq : j % ℓ = j := Nat.mod_eq_of_lt hjℓ
    exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
           fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  · intro i j hiℓ hjℓ
    unfold starHoleMatrix
    simp only [Nat.mod_eq_of_lt hiℓ, Nat.mod_eq_of_lt hjℓ, Nat.add_sub_cancel, decide_eq_true_eq]
    constructor
    · rintro (h0 | h1 | h2)
      · omega
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)

end LeafHoleBound

/-! ## Section 2: Metric Geometry of 3-Leaf Trees (Subdivided Claws)

Every finite tree `t : FinRootedTree n` with `leafCount t = 3` admits a canonical subdivided-claw
decomposition (`ThreeLeafDecomp t`) into a central median vertex `hub` and three distinct leaves
`leaf : Fin 3 → Fin n` such that:
1. `hub` lies on the geodesic between every pair of distinct leaves (`hub_between`),
2. Every vertex `x : Fin n` lies on at least one geodesic arm `[leaf k, hub]` (`arm_cover`),
3. Distinct arms intersect solely at `hub` (`onArm_inter`), and any geodesic between vertices on
   distinct arms passes through `hub` (`cross_arm_dist`),
4. Along each arm `[leaf k, hub]`, distance `treeDist t x hub` induces a strict linear order onto
   `{0, …, treeDist t (leaf k) hub}` (`same_arm_between`, `onArm_dist_inj`, `exists_onArm_at_dist`).

We also construct the parameterized subdivided-claw family `subdividedClawTree a b c` (`a, b, c ≥ 1`)
and verify `leafCount (subdividedClawTree a b c ha hb hc) = 3`. -/

section ThreeLeafGeometry

/-- `treeDist t x y = 0` iff `x = y`. -/
theorem treeDist_eq_zero_iff {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y : Fin n) :
    treeDist t x y = 0 ↔ x = y := by
  constructor
  · intro h0
    unfold treeDist at h0
    have hlx := NPCompleteness.lcaDepth_le_left t x y
    have hly := NPCompleteness.lcaDepth_le_right t x y
    obtain ⟨c, hcd, hcx, hcy⟩ := NPCompleteness.lcaDepth_spec t x y
    have hdx : t.depth c = t.depth x := by omega
    have hdy : t.depth c = t.depth y := by omega
    have hcx_eq : c = x :=
      NPCompleteness.anc_antisymm t hcx
        (NPCompleteness.anc_along t (NPCompleteness.anc_refl t x) hcx (by omega))
    have hcy_eq : c = y :=
      NPCompleteness.anc_antisymm t hcy
        (NPCompleteness.anc_along t (NPCompleteness.anc_refl t y) hcy (by omega))
    exact hcx_eq.symm.trans hcy_eq
  · rintro rfl
    exact treeDist_self t x

/-- Metric triangle inequality for `treeDist`. -/
theorem treeDist_triangle {n : Nat} (t : NPCompleteness.FinRootedTree n) (x y z : Fin n) :
    treeDist t x z ≤ treeDist t x y + treeDist t y z := by
  have hlxy := NPCompleteness.lcaDepth_le_right t x y
  have hlyz := NPCompleteness.lcaDepth_le_left t y z
  have hlxz := NPCompleteness.lcaDepth_le_left t x z
  have hultra := NPCompleteness.lcaDepth_ultrametric t x y z
  unfold treeDist
  by_cases hcmp : NPCompleteness.lcaDepth t x y ≤ NPCompleteness.lcaDepth t y z
  · rw [Nat.min_eq_left hcmp] at hultra; omega
  · have hcmp' : NPCompleteness.lcaDepth t y z ≤ NPCompleteness.lcaDepth t x y := by omega
    rw [Nat.min_eq_right hcmp'] at hultra; omega

private theorem lcaDepth_four_point_aux {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (a b c d : Fin n) (hle : NPCompleteness.lcaDepth t a b ≤ NPCompleteness.lcaDepth t c d) :
    NPCompleteness.lcaDepth t a c + NPCompleteness.lcaDepth t b d ≤
      NPCompleteness.lcaDepth t a b + NPCompleteness.lcaDepth t c d ∨
    NPCompleteness.lcaDepth t a d + NPCompleteness.lcaDepth t b c ≤
      NPCompleteness.lcaDepth t a b + NPCompleteness.lcaDepth t c d := by
  have u_acb := NPCompleteness.lcaDepth_ultrametric t a c b
  rw [NPCompleteness.lcaDepth_symm t c b] at u_acb
  have u_dbc := NPCompleteness.lcaDepth_ultrametric t d b c
  rw [NPCompleteness.lcaDepth_symm t d b, NPCompleteness.lcaDepth_symm t d c] at u_dbc
  have u_adb := NPCompleteness.lcaDepth_ultrametric t a d b
  rw [NPCompleteness.lcaDepth_symm t d b] at u_adb
  have u_dac := NPCompleteness.lcaDepth_ultrametric t d a c
  rw [NPCompleteness.lcaDepth_symm t d a, NPCompleteness.lcaDepth_symm t d c] at u_dac
  have u_bda := NPCompleteness.lcaDepth_ultrametric t b d a
  rw [NPCompleteness.lcaDepth_symm t d a, NPCompleteness.lcaDepth_symm t b a] at u_bda
  simp only [Nat.min_def] at u_acb u_dbc u_adb u_dac u_bda
  by_cases h1 : NPCompleteness.lcaDepth t a c ≤ NPCompleteness.lcaDepth t b c
  · rw [if_pos h1] at u_acb
    by_cases h2 : NPCompleteness.lcaDepth t b d ≤ NPCompleteness.lcaDepth t c d
    · exact Or.inl (by omega)
    · have hbc : NPCompleteness.lcaDepth t b c ≤ NPCompleteness.lcaDepth t c d := by
        split at u_dbc <;> omega
      have had : NPCompleteness.lcaDepth t a d ≤ NPCompleteness.lcaDepth t a b := by
        split at u_adb <;> omega
      exact Or.inr (by omega)
  · rw [if_neg h1] at u_acb
    by_cases h2 : NPCompleteness.lcaDepth t a d ≤ NPCompleteness.lcaDepth t c d
    · exact Or.inr (by omega)
    · have hac : NPCompleteness.lcaDepth t a c ≤ NPCompleteness.lcaDepth t c d := by
        split at u_dac <;> omega
      have hbd : NPCompleteness.lcaDepth t b d ≤ NPCompleteness.lcaDepth t a b := by
        split at u_bda <;> omega
      exact Or.inl (by omega)

/-- Four-point tree hypermetric inequality for `treeDist`. -/
theorem treeDist_four_point {n : Nat} (t : NPCompleteness.FinRootedTree n) (a b c d : Fin n) :
    treeDist t a b + treeDist t c d ≤
      Nat.max (treeDist t a c + treeDist t b d) (treeDist t a d + treeDist t b c) := by
  have hlab_a := NPCompleteness.lcaDepth_le_left t a b
  have hlab_b := NPCompleteness.lcaDepth_le_right t a b
  have hlcd_c := NPCompleteness.lcaDepth_le_left t c d
  have hlcd_d := NPCompleteness.lcaDepth_le_right t c d
  have hlac_a := NPCompleteness.lcaDepth_le_left t a c
  have hlac_c := NPCompleteness.lcaDepth_le_right t a c
  have hlbd_b := NPCompleteness.lcaDepth_le_left t b d
  have hlbd_d := NPCompleteness.lcaDepth_le_right t b d
  have hlad_a := NPCompleteness.lcaDepth_le_left t a d
  have hlad_d := NPCompleteness.lcaDepth_le_right t a d
  have hlbc_b := NPCompleteness.lcaDepth_le_left t b c
  have hlbc_c := NPCompleteness.lcaDepth_le_right t b c
  have hfour :
      NPCompleteness.lcaDepth t a c + NPCompleteness.lcaDepth t b d ≤
        NPCompleteness.lcaDepth t a b + NPCompleteness.lcaDepth t c d ∨
      NPCompleteness.lcaDepth t a d + NPCompleteness.lcaDepth t b c ≤
        NPCompleteness.lcaDepth t a b + NPCompleteness.lcaDepth t c d := by
    by_cases hle : NPCompleteness.lcaDepth t a b ≤ NPCompleteness.lcaDepth t c d
    · exact lcaDepth_four_point_aux t a b c d hle
    · have hle' : NPCompleteness.lcaDepth t c d ≤ NPCompleteness.lcaDepth t a b := by omega
      rcases lcaDepth_four_point_aux t c d a b hle' with h | h
      · rw [NPCompleteness.lcaDepth_symm t c a, NPCompleteness.lcaDepth_symm t d b] at h
        exact Or.inl (by omega)
      · rw [NPCompleteness.lcaDepth_symm t c b, NPCompleteness.lcaDepth_symm t d a] at h
        exact Or.inr (by omega)
  rcases hfour with h | h
  · refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    unfold treeDist; omega
  · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    unfold treeDist; omega

/-- Subpath linearity along any tree geodesic `[a, b]`: if `x, y ∈ [a, b]` with
    `dist(a, x) ≤ dist(a, y)`, then `x ∈ [a, y]` and `y ∈ [x, b]`. -/
theorem geodesic_subpath {n : Nat} (t : NPCompleteness.FinRootedTree n) {a b x y : Fin n}
    (hx : treeDist t a x + treeDist t x b = treeDist t a b)
    (hy : treeDist t a y + treeDist t y b = treeDist t a b)
    (hle : treeDist t a x ≤ treeDist t a y) :
    treeDist t a x + treeDist t x y = treeDist t a y ∧
    treeDist t x y + treeDist t y b = treeDist t x b := by
  have h4 := treeDist_four_point t a b x y
  rw [treeDist_symm t b y, treeDist_symm t b x] at h4
  have htri1 := treeDist_triangle t a x y
  have htri2 := treeDist_triangle t x y b
  simp only [Nat.max_def] at h4
  split at h4 <;> omega

/-- Distance from an endpoint uniquely identifies vertices along a geodesic `[a, b]`. -/
theorem geodesic_dist_inj {n : Nat} (t : NPCompleteness.FinRootedTree n) {a b x y : Fin n}
    (hx : treeDist t a x + treeDist t x b = treeDist t a b)
    (hy : treeDist t a y + treeDist t y b = treeDist t a b)
    (heq : treeDist t x b = treeDist t y b) :
    x = y := by
  have hax_eq : treeDist t a x = treeDist t a y := by omega
  have hsub := (geodesic_subpath t hx hy (Nat.le_of_eq hax_eq)).1
  exact (treeDist_eq_zero_iff t x y).mp (by omega)

/-- Every geodesic interval `[a, b]` in `t` is a tree-convex set (`IsTreeConvexSet`). -/
theorem isTreeConvexSet_geodesic {n : Nat} (t : NPCompleteness.FinRootedTree n) (a b : Fin n) :
    IsTreeConvexSet t (fun z => decide (treeDist t a z + treeDist t z b = treeDist t a b)) := by
  rw [isTreeConvexSet_iff_pathConvex]
  intro x y z hx hy hxyz
  have hx' := of_decide_eq_true hx
  have hy' := of_decide_eq_true hy
  refine decide_eq_true ?_
  have htri_azb := treeDist_triangle t a z b
  by_cases hle : treeDist t a x ≤ treeDist t a y
  · obtain ⟨h1, _⟩ := geodesic_subpath t hx' hy' hle
    have htri_axz := treeDist_triangle t a x z
    have htri_zyb := treeDist_triangle t z y b
    omega
  · have hle' : treeDist t a y ≤ treeDist t a x := by omega
    obtain ⟨h1, _⟩ := geodesic_subpath t hy' hx' hle'
    rw [treeDist_symm t x z, treeDist_symm t z y, treeDist_symm t x y] at hxyz
    have htri_ayz := treeDist_triangle t a y z
    have htri_zxb := treeDist_triangle t z x b
    omega

/-- Intermediate value property along a tree geodesic `[a, b]`: for every `d ≤ dist(a, b)`,
    there exists a vertex `z` on `[a, b]` with `dist(z, b) = d`. -/
theorem exists_geodesic_at_dist {n : Nat} (t : NPCompleteness.FinRootedTree n) (a b : Fin n)
    {d : Nat} (hd : d ≤ treeDist t a b) :
    ∃ z : Fin n, treeDist t a z + treeDist t z b = treeDist t a b ∧ treeDist t z b = d := by
  obtain ⟨c, hcd, hca, hcb⟩ := NPCompleteness.lcaDepth_spec t a b
  have hlca_a := NPCompleteness.lcaDepth_le_left t a b
  have hlca_b := NPCompleteness.lcaDepth_le_right t a b
  have hab_eq : treeDist t a b = (t.depth a - t.depth c) + (t.depth b - t.depth c) := by
    unfold treeDist; omega
  by_cases hdb : d ≤ t.depth b - t.depth c
  · let z : Fin n := NPCompleteness.iterParent t d b
    have hdz : t.depth z = t.depth b - d := by
      dsimp only [z]
      have := NPCompleteness.depth_iterParent t d b
      omega
    have hdiff_zb : t.depth b - t.depth z = d := by omega
    have hzb : NPCompleteness.anc t z b := ⟨by omega, by rw [hdiff_zb]⟩
    have hcz : NPCompleteness.anc t c z := NPCompleteness.anc_along t hcb hzb (by omega)
    have hon : treeDist t a z + treeDist t z b = treeDist t a b :=
      (treeDist_add_eq_iff t a b z).mpr ⟨c, hcd, hca, hcb, hcz, Or.inr hzb⟩
    have hdist_zb : treeDist t z b = d := by
      have hlzb : NPCompleteness.lcaDepth t z b = t.depth z :=
        Nat.le_antisymm (NPCompleteness.lcaDepth_le_left t z b)
          (NPCompleteness.depth_le_lcaDepth_of_anc t (NPCompleteness.anc_refl t z) hzb)
      unfold treeDist; omega
    exact ⟨z, hon, hdist_zb⟩
  · let k : Nat := treeDist t a b - d
    let z : Fin n := NPCompleteness.iterParent t k a
    have hka : k ≤ t.depth a - t.depth c := by omega
    have hdz : t.depth z = t.depth a - k := by
      dsimp only [z]
      have := NPCompleteness.depth_iterParent t k a
      omega
    have hdiff_za : t.depth a - t.depth z = k := by omega
    have hza : NPCompleteness.anc t z a := ⟨by omega, by rw [hdiff_za]⟩
    have hcz : NPCompleteness.anc t c z := NPCompleteness.anc_along t hca hza (by omega)
    have hon : treeDist t a z + treeDist t z b = treeDist t a b :=
      (treeDist_add_eq_iff t a b z).mpr ⟨c, hcd, hca, hcb, hcz, Or.inl hza⟩
    have hdist_az : treeDist t a z = k := by
      have hlaz : NPCompleteness.lcaDepth t a z = t.depth z :=
        Nat.le_antisymm (NPCompleteness.lcaDepth_le_right t a z)
          (NPCompleteness.depth_le_lcaDepth_of_anc t hza (NPCompleteness.anc_refl t z))
      unfold treeDist; omega
    exact ⟨z, hon, by omega⟩

/-- Subdivided-claw decomposition of a 3-leaf tree `t`: a central median `hub` and 3 distinct
    leaves `leaf 0, leaf 1, leaf 2` whose geodesics to `hub` cover `t` and pairwise meet at `hub`. -/
structure ThreeLeafDecomp {n : Nat} (t : NPCompleteness.FinRootedTree n) where
  hub : Fin n
  leaf : Fin 3 → Fin n
  leaf_inj : ∀ i j : Fin 3, leaf i = leaf j → i = j
  is_leaf : ∀ i : Fin 3, isTreeLeaf t (leaf i)
  hub_between : ∀ i j : Fin 3, i ≠ j →
    treeDist t (leaf i) hub + treeDist t hub (leaf j) = treeDist t (leaf i) (leaf j)
  arm_cover : ∀ x : Fin n, ∃ k : Fin 3,
    treeDist t (leaf k) x + treeDist t x hub = treeDist t (leaf k) hub

/-- Predicate that vertex `x` lies on the `k`-th arm `[D.leaf k, D.hub]` of `D`. -/
def onArm {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) (x : Fin n) : Prop :=
  treeDist t (D.leaf k) x + treeDist t x D.hub = treeDist t (D.leaf k) D.hub

instance {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) (x : Fin n) : Decidable (onArm D k x) :=
  inferInstanceAs (Decidable (_ = _))

theorem onArm_hub {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) : onArm D k D.hub := by
  unfold onArm; rw [treeDist_self]; omega

theorem onArm_leaf {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) : onArm D k (D.leaf k) := by
  unfold onArm; rw [treeDist_self]; omega

/-- Any geodesic between `x` on arm `k` and `y` on arm `l` (`k ≠ l`) passes through `D.hub`. -/
theorem cross_arm_dist {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    {k l : Fin 3} (hkl : k ≠ l) {x y : Fin n}
    (hx : onArm D k x) (hy : onArm D l y) :
    treeDist t x D.hub + treeDist t D.hub y = treeDist t x y := by
  have hhb := D.hub_between k l hkl
  unfold onArm at hx hy
  rw [treeDist_symm t (D.leaf l) y, treeDist_symm t y D.hub, treeDist_symm t (D.leaf l) D.hub] at hy
  have htri1 := treeDist_triangle t x D.hub y
  have htri2 := treeDist_triangle t (D.leaf k) x y
  have htri3 := treeDist_triangle t (D.leaf k) y (D.leaf l)
  omega

/-- Distinct arms of `D` intersect exclusively at `D.hub`. -/
theorem onArm_inter {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    {k l : Fin 3} (hkl : k ≠ l) {x : Fin n}
    (hxk : onArm D k x) (hxl : onArm D l x) : x = D.hub := by
  have h := cross_arm_dist D hkl hxk hxl
  rw [treeDist_self, treeDist_symm t D.hub x] at h
  exact (treeDist_eq_zero_iff t x D.hub).mp (by omega)

/-- On a fixed arm `k`, if `dist(x, hub) ≤ dist(y, hub)`, then `x` lies between `y` and `hub`
    and `y` lies between `leaf k` and `x`. -/
theorem same_arm_between {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    {k : Fin 3} {x y : Fin n} (hx : onArm D k x) (hy : onArm D k y)
    (hle : treeDist t x D.hub ≤ treeDist t y D.hub) :
    treeDist t y x + treeDist t x D.hub = treeDist t y D.hub ∧
    treeDist t (D.leaf k) y + treeDist t y x = treeDist t (D.leaf k) x := by
  unfold onArm at hx hy
  obtain ⟨h1, h2⟩ := geodesic_subpath t hy hx (by omega)
  exact ⟨h2, h1⟩

/-- Along arm `k`, distance to `D.hub` uniquely determines the vertex. -/
theorem onArm_dist_inj {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    {k : Fin 3} {x y : Fin n} (hx : onArm D k x) (hy : onArm D k y)
    (heq : treeDist t x D.hub = treeDist t y D.hub) : x = y :=
  geodesic_dist_inj t hx hy heq

/-- Along arm `k`, every distance `d ≤ dist(leaf k, hub)` is realized by a vertex on arm `k`. -/
theorem exists_onArm_at_dist {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) {d : Nat} (hd : d ≤ treeDist t (D.leaf k) D.hub) :
    ∃ z : Fin n, onArm D k z ∧ treeDist t z D.hub = d :=
  exists_geodesic_at_dist t (D.leaf k) D.hub hd

private theorem nodup_filter_list {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    dsimp only [List.filter]
    cases p a
    · exact nodup_filter_list p hnd.2
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_list p hnd.2⟩

private theorem nodup_filter_finList {n : Nat} (p : Fin n → Bool) :
    ((PlanarIntervals.finList n).filter p).Nodup :=
  nodup_filter_list p (PlanarIntervals.nodup_finList n)

private theorem minNatList_le_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → minNatList f xs ≤ f x
  | [], _, hx => nomatch hx
  | [a], x, hx => by
    rcases List.mem_cons.mp hx with rfl | hnil
    · exact Nat.le_refl _
    · nomatch hnil
  | a :: b :: bs, x, hx => by
    dsimp only [minNatList]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (minNatList_le_mem f (b :: bs) x hrest)

private theorem mem_iff_exists_getElem {α : Type} (x : α) :
    ∀ (l : List α), x ∈ l ↔ ∃ (i : Nat) (hi : i < l.length), l[i]'hi = x
  | [] => by
    constructor
    · intro h; cases h
    · rintro ⟨_, hi, _⟩; simp at hi
  | a :: as => by
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨i, hi, heq⟩ := (mem_iff_exists_getElem x as).mp hrest
        exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact List.mem_cons_self
      | succ i' => exact List.mem_cons_of_mem _ ((mem_iff_exists_getElem _ as).mpr ⟨i', Nat.lt_of_succ_lt_succ hi, rfl⟩)

/-- Median existence for any triple of vertices `(v₀, v₁, v₂)` in a rooted tree `t`. -/
private theorem exists_tree_median {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (v₀ v₁ v₂ : Fin n) :
    ∃ h : Fin n,
      treeDist t v₀ h + treeDist t h v₁ = treeDist t v₀ v₁ ∧
      treeDist t v₀ h + treeDist t h v₂ = treeDist t v₀ v₂ ∧
      treeDist t v₁ h + treeDist t h v₂ = treeDist t v₁ v₂ := by
  have pair_step : ∀ a b c : Fin n,
      NPCompleteness.lcaDepth t a c ≤ NPCompleteness.lcaDepth t a b →
      NPCompleteness.lcaDepth t b c ≤ NPCompleteness.lcaDepth t a b →
      ∃ h : Fin n,
        treeDist t a h + treeDist t h b = treeDist t a b ∧
        treeDist t a h + treeDist t h c = treeDist t a c ∧
        treeDist t b h + treeDist t h c = treeDist t b c := by
    intro a b c hac hbc
    obtain ⟨h, hhd, hha, hhb⟩ := NPCompleteness.lcaDepth_spec t a b
    obtain ⟨u₁, hu₁d, hu₁a, hu₁c⟩ := NPCompleteness.lcaDepth_spec t a c
    obtain ⟨u₂, hu₂d, hu₂b, hu₂c⟩ := NPCompleteness.lcaDepth_spec t b c
    have hu₁h : NPCompleteness.anc t u₁ h := NPCompleteness.anc_along t hu₁a hha (by omega)
    have hu₂h : NPCompleteness.anc t u₂ h := NPCompleteness.anc_along t hu₂b hhb (by omega)
    exact ⟨h,
      (treeDist_add_eq_iff t a b h).mpr ⟨h, hhd, hha, hhb, NPCompleteness.anc_refl t h, Or.inl hha⟩,
      (treeDist_add_eq_iff t a c h).mpr ⟨u₁, hu₁d, hu₁a, hu₁c, hu₁h, Or.inl hha⟩,
      (treeDist_add_eq_iff t b c h).mpr ⟨u₂, hu₂d, hu₂b, hu₂c, hu₂h, Or.inl hhb⟩⟩
  let d01 := NPCompleteness.lcaDepth t v₀ v₁
  let d02 := NPCompleteness.lcaDepth t v₀ v₂
  let d12 := NPCompleteness.lcaDepth t v₁ v₂
  by_cases h1 : d02 ≤ d01
  · by_cases h2 : d12 ≤ d01
    · exact pair_step v₀ v₁ v₂ h1 h2
    · have ha : d01 ≤ d12 := by omega
      have hb : d02 ≤ d12 := by omega
      obtain ⟨h, p1, p2, p3⟩ := pair_step v₁ v₂ v₀
        (by rw [NPCompleteness.lcaDepth_symm t v₁ v₀]; exact ha)
        (by rw [NPCompleteness.lcaDepth_symm t v₂ v₀]; exact hb)
      rw [treeDist_symm t v₁ h, treeDist_symm t h v₀, treeDist_symm t v₁ v₀] at p2
      rw [treeDist_symm t v₂ h, treeDist_symm t h v₀, treeDist_symm t v₂ v₀] at p3
      exact ⟨h, by omega, by omega, p1⟩
  · by_cases h3 : d12 ≤ d02
    · have ha : d01 ≤ d02 := by omega
      obtain ⟨h, p1, p2, p3⟩ := pair_step v₀ v₂ v₁ ha
        (by rw [NPCompleteness.lcaDepth_symm t v₂ v₁]; exact h3)
      rw [treeDist_symm t v₂ h, treeDist_symm t h v₁, treeDist_symm t v₂ v₁] at p3
      exact ⟨h, p2, p1, by omega⟩
    · have ha : d01 ≤ d12 := by omega
      have hb : d02 ≤ d12 := by omega
      obtain ⟨h, p1, p2, p3⟩ := pair_step v₁ v₂ v₀
        (by rw [NPCompleteness.lcaDepth_symm t v₁ v₀]; exact ha)
        (by rw [NPCompleteness.lcaDepth_symm t v₂ v₀]; exact hb)
      rw [treeDist_symm t v₁ h, treeDist_symm t h v₀, treeDist_symm t v₁ v₀] at p2
      rw [treeDist_symm t v₂ h, treeDist_symm t h v₀, treeDist_symm t v₂ v₀] at p3
      exact ⟨h, by omega, by omega, p1⟩

/-- **Canonical 3-Leaf (Subdivided-Claw) Decomposition Theorem (`exists_threeLeafDecomp`)**:
    Every finite rooted tree `t : FinRootedTree n` with `leafCount t = 3` admits a
    `ThreeLeafDecomp t`. -/
theorem exists_threeLeafDecomp {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (hleaves : leafCount t = 3) : Nonempty (ThreeLeafDecomp t) := by
  have hn : 2 ≤ n := by
    unfold leafCount at hleaves
    have hle := List.length_filter_le (fun v => decide (isTreeLeaf t v)) (PlanarIntervals.finList n)
    rw [hleaves, PlanarIntervals.length_finList] at hle
    omega
  let lvs := (PlanarIntervals.finList n).filter (fun v => decide (isTreeLeaf t v))
  have hlvs_len : lvs.length = 3 := hleaves
  have hlvs_nd : lvs.Nodup := nodup_filter_finList _
  let leafFn (k : Fin 3) : Fin n := lvs[k.val]'(by rw [hlvs_len]; exact k.isLt)
  have hleaf_inj : ∀ i j : Fin 3, leafFn i = leafFn j → i = j := by
    intro i j heq
    apply Classical.byContradiction
    intro hij
    have hval_ne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    exact PlanarIntervals.getElem_ne_of_nodup hlvs_nd
      (by rw [hlvs_len]; exact i.isLt) (by rw [hlvs_len]; exact j.isLt) hval_ne heq
  have his_leaf : ∀ k : Fin 3, isTreeLeaf t (leafFn k) := by
    intro k
    have hm : leafFn k ∈ lvs := List.getElem_mem (by rw [hlvs_len]; exact k.isLt)
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hall_leaf : ∀ l : Fin n, isTreeLeaf t l → ∃ k : Fin 3, leafFn k = l := by
    intro l hl
    have hm : l ∈ lvs := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList l, decide_eq_true hl⟩
    obtain ⟨i, hi, heq⟩ := (mem_iff_exists_getElem l lvs).mp hm
    exact ⟨⟨i, by rw [← hlvs_len]; exact hi⟩, heq⟩
  obtain ⟨hub, h01, h02, h12⟩ :=
    exists_tree_median t (leafFn ⟨0, by decide⟩) (leafFn ⟨1, by decide⟩) (leafFn ⟨2, by decide⟩)
  have hhub_between : ∀ i j : Fin 3, i ≠ j →
      treeDist t (leafFn i) hub + treeDist t hub (leafFn j) = treeDist t (leafFn i) (leafFn j) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, hi, j, hj with
    | 0, _, 0, _ => exact absurd rfl hij
    | 0, _, 1, _ => exact h01
    | 0, _, 2, _ => exact h02
    | 1, hi1, 0, hj0 =>
      rw [treeDist_symm t (leafFn ⟨1, hi1⟩) hub, treeDist_symm t hub (leafFn ⟨0, hj0⟩),
          treeDist_symm t (leafFn ⟨1, hi1⟩) (leafFn ⟨0, hj0⟩)]
      omega
    | 1, _, 1, _ => exact absurd rfl hij
    | 1, _, 2, _ => exact h12
    | 2, hi2, 0, hj0 =>
      rw [treeDist_symm t (leafFn ⟨2, hi2⟩) hub, treeDist_symm t hub (leafFn ⟨0, hj0⟩),
          treeDist_symm t (leafFn ⟨2, hi2⟩) (leafFn ⟨0, hj0⟩)]
      omega
    | 2, hi2, 1, hj1 =>
      rw [treeDist_symm t (leafFn ⟨2, hi2⟩) hub, treeDist_symm t hub (leafFn ⟨1, hj1⟩),
          treeDist_symm t (leafFn ⟨2, hi2⟩) (leafFn ⟨1, hj1⟩)]
      omega
    | 2, _, 2, _ => exact absurd rfl hij
  let armB (k : Fin 3) (x : Fin n) : Bool :=
    decide (treeDist t (leafFn k) x + treeDist t x hub = treeDist t (leafFn k) hub)
  have harm_conv : ∀ k : Fin 3, IsTreeConvexSet t (armB k) :=
    fun k => isTreeConvexSet_geodesic t (leafFn k) hub
  have harm_hub : ∀ k : Fin 3, armB k hub = true := by
    intro k; dsimp only [armB]; rw [treeDist_self]; exact decide_eq_true (by omega)
  let V01 (x : Fin n) : Bool := armB ⟨0, by decide⟩ x || armB ⟨1, by decide⟩ x
  have hV01_conv : IsTreeConvexSet t V01 :=
    isTreeConvexSet_rowOr_of_inter t (harm_conv ⟨0, by decide⟩) (harm_conv ⟨1, by decide⟩)
      ⟨hub, harm_hub ⟨0, by decide⟩, harm_hub ⟨1, by decide⟩⟩
  let V012 (x : Fin n) : Bool := V01 x || armB ⟨2, by decide⟩ x
  have hV012_conv : IsTreeConvexSet t V012 :=
    isTreeConvexSet_rowOr_of_inter t hV01_conv (harm_conv ⟨2, by decide⟩)
      ⟨hub, Bool.or_eq_true_iff.mpr (Or.inl (harm_hub ⟨0, by decide⟩)), harm_hub ⟨2, by decide⟩⟩
  have hleaf_in_V : ∀ k : Fin 3, V012 (leafFn k) = true := by
    intro ⟨k, hk⟩
    have hself : armB ⟨k, hk⟩ (leafFn ⟨k, hk⟩) = true := by
      dsimp only [armB]; rw [treeDist_self]; exact decide_eq_true (by omega)
    match k, hk with
    | 0, _ => exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl hself)))
    | 1, _ => exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr hself)))
    | 2, _ => exact Bool.or_eq_true_iff.mpr (Or.inr hself)
  have hall_in_V : PlanarIntervals.BoolSub (fun _ : Fin n => true) V012 := by
    rw [boolSub_iff_leaf_setDistBound t hn hV012_conv]
    intro l hl
    obtain ⟨k, rfl⟩ := hall_leaf l hl
    have h0 : setDistBound t (leafFn k) V012 = 0 := by
      unfold setDistBound
      let pts := (PlanarIntervals.finList n).filter (fun v => V012 v)
      have hm : leafFn k ∈ pts :=
        List.mem_filter.mpr ⟨PlanarIntervals.mem_finList _, hleaf_in_V k⟩
      have hne : pts ≠ [] := fun h => by rw [h] at hm; cases hm
      change (if pts = [] then 2 * n + 1 else minNatList (fun v => treeDist t (leafFn k) v) pts) = 0
      rw [if_neg hne]
      have hle : minNatList (fun v => treeDist t (leafFn k) v) pts ≤
          treeDist t (leafFn k) (leafFn k) :=
        minNatList_le_mem (fun v => treeDist t (leafFn k) v) pts (leafFn k) hm
      rw [treeDist_self] at hle
      omega
    rw [h0]
    exact Nat.zero_le _
  refine ⟨⟨hub, leafFn, hleaf_inj, his_leaf, hhub_between, ?_⟩⟩
  intro x
  have hxV := hall_in_V x rfl
  rcases Bool.or_eq_true_iff.mp hxV with h01x | h2x
  · rcases Bool.or_eq_true_iff.mp h01x with h0x | h1x
    · exact ⟨⟨0, by decide⟩, of_decide_eq_true h0x⟩
    · exact ⟨⟨1, by decide⟩, of_decide_eq_true h1x⟩
  · exact ⟨⟨2, by decide⟩, of_decide_eq_true h2x⟩

/-- Explicit subdivided claw `S(a, b, c)` on `1 + a + b + c` vertices (`a, b, c ≥ 1`):
    vertex `0` is the central degree-`3` hub (and root), followed by three subdivided arms of
    lengths `a`, `b`, and `c` on `[1..a]`, `[a+1..a+b]`, and `[a+b+1..a+b+c]`. -/
def subdividedClawTree (a b c : Nat) : NPCompleteness.FinRootedTree (1 + a + b + c) where
  root := ⟨0, by omega⟩
  parent v :=
    if v.val = 0 then ⟨0, by omega⟩
    else if v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1 then ⟨0, by omega⟩
    else ⟨v.val - 1, by omega⟩
  depth v :=
    if v.val = 0 then 0
    else if v.val ≤ a then v.val
    else if v.val ≤ a + b then v.val - a
    else v.val - (a + b)
  depth_root := rfl
  parent_root := rfl
  depth_parent := by
    intro ⟨v, hv⟩ hne
    have hv_pos : v ≠ 0 := fun h => hne (Fin.ext h)
    dsimp only
    by_cases h1 : v = 1 ∨ v = a + 1 ∨ v = a + b + 1
    · rw [if_neg hv_pos, if_pos h1]
      dsimp only
      rcases h1 with rfl | rfl | rfl <;> repeat' (first | omega | split)
    · rw [if_neg hv_pos, if_neg h1]
      dsimp only
      repeat' (first | omega | split)

/-- Every subdivided claw `S(a, b, c)` with `a, b, c ≥ 1` has `leafCount = 3`
    (its leaves are `a`, `a + b`, and `a + b + c`). -/
theorem subdividedClawTree_leafCount (a b c : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    leafCount (subdividedClawTree a b c) = 3 := by
  let t := subdividedClawTree a b c
  let l₀ : Fin (1 + a + b + c) := ⟨a, by omega⟩
  let l₁ : Fin (1 + a + b + c) := ⟨a + b, by omega⟩
  let l₂ : Fin (1 + a + b + c) := ⟨a + b + c, by omega⟩
  have his_iff : ∀ v : Fin (1 + a + b + c), isTreeLeaf t v ↔ v = l₀ ∨ v = l₁ ∨ v = l₂ := by
    intro v
    constructor
    · intro hleaf
      apply Classical.byContradiction
      intro hnot
      have hdeg_ge_two : 2 ≤ treeDeg t v := by
        by_cases hv0 : v.val = 0
        · let w₀ : Fin (1 + a + b + c) := ⟨1, by omega⟩
          let w₁ : Fin (1 + a + b + c) := ⟨a + 1, by omega⟩
          have hnd : ([w₀, w₁] : List (Fin (1 + a + b + c))).Nodup := by
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, List.not_mem_nil, List.Pairwise.nil⟩
            rcases List.mem_cons.mp hm with heq | hnil
            · have := congrArg Fin.val heq; dsimp only [w₀, w₁] at this; omega
            · nomatch hnil
          have hsub : ∀ x ∈ ([w₀, w₁] : List (Fin (1 + a + b + c))),
              x ∈ (PlanarIntervals.finList (1 + a + b + c)).filter (fun w => treeAdj t v w) := by
            intro x hx
            rw [List.mem_filter]
            refine ⟨PlanarIntervals.mem_finList x, ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · unfold treeAdj
              refine decide_eq_true ⟨fun h => by have := congrArg Fin.val h; dsimp [w₀] at this; omega, Or.inr ?_⟩
              dsimp only [t, subdividedClawTree, w₀]
              rw [if_neg (by omega), if_pos (Or.inl rfl)]
              exact Fin.ext hv0.symm
            · rcases List.mem_cons.mp hx' with rfl | hnil
              · unfold treeAdj
                refine decide_eq_true ⟨fun h => by have := congrArg Fin.val h; dsimp [w₁] at this; omega, Or.inr ?_⟩
                dsimp only [t, subdividedClawTree, w₁]
                rw [if_neg (by omega), if_pos (Or.inr (Or.inl rfl))]
                exact Fin.ext hv0.symm
              · nomatch hnil
          exact NPCompleteness.nodup_length_le_of_subset hnd hsub
        · -- `v` is an internal arm vertex (`v.val ∉ {0, a, a+b, a+b+c}`), so both `t.parent v`
          -- and `v + 1` are distinct neighbors of `v`:
          have hv_not_end : v.val ≠ a ∧ v.val ≠ a + b ∧ v.val ≠ a + b + c :=
            ⟨fun h => hnot (Or.inl (Fin.ext h)),
             fun h => hnot (Or.inr (Or.inl (Fin.ext h))),
             fun h => hnot (Or.inr (Or.inr (Fin.ext h)))⟩
          let u_up : Fin (1 + a + b + c) := t.parent v
          let u_dn : Fin (1 + a + b + c) := ⟨v.val + 1, by have := v.isLt; omega⟩
          have hup_lt : (t.parent v).val < v.val := by
            dsimp only [t, subdividedClawTree]
            rw [if_neg hv0]
            by_cases hcnd : v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1
            · rw [if_pos hcnd]; dsimp only; omega
            · rw [if_neg hcnd]; dsimp only; omega
          have hnd : ([u_up, u_dn] : List (Fin (1 + a + b + c))).Nodup := by
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, List.not_mem_nil, List.Pairwise.nil⟩
            rcases List.mem_cons.mp hm with heq | hnil
            · have := congrArg Fin.val heq; dsimp only [u_up, u_dn] at this; omega
            · nomatch hnil
          have hsub : ∀ x ∈ ([u_up, u_dn] : List (Fin (1 + a + b + c))),
              x ∈ (PlanarIntervals.finList (1 + a + b + c)).filter (fun w => treeAdj t v w) := by
            intro x hx
            rw [List.mem_filter]
            refine ⟨PlanarIntervals.mem_finList x, ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · unfold treeAdj
              exact decide_eq_true ⟨fun h => by
                have := congrArg Fin.val h; dsimp only [u_up] at this; omega, Or.inl rfl⟩
            · rcases List.mem_cons.mp hx' with rfl | hnil
              · unfold treeAdj
                refine decide_eq_true ⟨fun h => by have := congrArg Fin.val h; dsimp [u_dn] at this; omega, Or.inr ?_⟩
                dsimp only [t, subdividedClawTree, u_dn]
                rw [if_neg (by omega), if_neg (by omega)]
                exact Fin.ext (Nat.add_sub_cancel v.val 1)
              · nomatch hnil
          exact NPCompleteness.nodup_length_le_of_subset hnd hsub
      unfold isTreeLeaf at hleaf
      omega
    · rintro (rfl | rfl | rfl)
      · refine isTreeLeaf_of_nonroot_no_child t
          (fun h => by have := congrArg Fin.val h; dsimp [l₀, t, subdividedClawTree] at this; omega) ?_
        intro w hw_ne hpw
        have hw_pos : w.val ≠ 0 := fun h => hw_ne (Fin.ext h)
        have hlt := w.isLt
        dsimp only [t, subdividedClawTree] at hpw
        rw [if_neg hw_pos] at hpw
        by_cases hcnd : w.val = 1 ∨ w.val = a + 1 ∨ w.val = a + b + 1
        · rw [if_pos hcnd] at hpw
          have := congrArg Fin.val hpw; dsimp [l₀] at this; omega
        · rw [if_neg hcnd] at hpw
          have := congrArg Fin.val hpw; dsimp [l₀] at this; omega
      · refine isTreeLeaf_of_nonroot_no_child t
          (fun h => by have := congrArg Fin.val h; dsimp [l₁, t, subdividedClawTree] at this; omega) ?_
        intro w hw_ne hpw
        have hw_pos : w.val ≠ 0 := fun h => hw_ne (Fin.ext h)
        have hlt := w.isLt
        dsimp only [t, subdividedClawTree] at hpw
        rw [if_neg hw_pos] at hpw
        by_cases hcnd : w.val = 1 ∨ w.val = a + 1 ∨ w.val = a + b + 1
        · rw [if_pos hcnd] at hpw
          have := congrArg Fin.val hpw; dsimp [l₁] at this; omega
        · rw [if_neg hcnd] at hpw
          have := congrArg Fin.val hpw; dsimp [l₁] at this; omega
      · refine isTreeLeaf_of_nonroot_no_child t
          (fun h => by have := congrArg Fin.val h; dsimp [l₂, t, subdividedClawTree] at this; omega) ?_
        intro w hw_ne hpw
        have hw_pos : w.val ≠ 0 := fun h => hw_ne (Fin.ext h)
        have hlt := w.isLt
        dsimp only [t, subdividedClawTree] at hpw
        rw [if_neg hw_pos] at hpw
        by_cases hcnd : w.val = 1 ∨ w.val = a + 1 ∨ w.val = a + b + 1
        · rw [if_pos hcnd] at hpw
          have := congrArg Fin.val hpw; dsimp [l₂] at this; omega
        · rw [if_neg hcnd] at hpw
          have := congrArg Fin.val hpw; dsimp [l₂] at this; omega
  unfold leafCount
  let lvs := (PlanarIntervals.finList (1 + a + b + c)).filter (fun v => decide (isTreeLeaf t v))
  have hnd3 : ([l₀, l₁, l₂] : List (Fin (1 + a + b + c))).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.not_mem_nil, List.Pairwise.nil⟩
    · intro hm
      rcases List.mem_cons.mp hm with h | h'
      · have := congrArg Fin.val h; dsimp [l₀, l₁] at this; omega
      · rcases List.mem_cons.mp h' with h | hnil
        · have := congrArg Fin.val h; dsimp [l₀, l₂] at this; omega
        · nomatch hnil
    · intro hm
      rcases List.mem_cons.mp hm with h | hnil
      · have := congrArg Fin.val h; dsimp [l₁, l₂] at this; omega
      · nomatch hnil
  have hle1 : 3 ≤ lvs.length := by
    have hsub : ∀ x ∈ ([l₀, l₁, l₂] : List (Fin (1 + a + b + c))), x ∈ lvs := by
      intro x hx
      rw [List.mem_filter]
      refine ⟨PlanarIntervals.mem_finList x, decide_eq_true ((his_iff x).mpr ?_)⟩
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact Or.inr (Or.inl rfl)
        · rcases List.mem_cons.mp hx2 with rfl | hnil
          · exact Or.inr (Or.inr rfl)
          · nomatch hnil
    exact NPCompleteness.nodup_length_le_of_subset hnd3 hsub
  have hle2 : lvs.length ≤ 3 := by
    have hnd_lvs : lvs.Nodup := nodup_filter_finList _
    have hsub : ∀ x ∈ lvs, x ∈ ([l₀, l₁, l₂] : List (Fin (1 + a + b + c))) := by
      intro x hx
      rcases (his_iff x).mp (of_decide_eq_true (List.mem_filter.mp hx).2) with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact NPCompleteness.nodup_length_le_of_subset hnd_lvs hsub
  exact Nat.le_antisymm hle2 hle1

end ThreeLeafGeometry

/-! ## Section 3: Poset Sandwich Engine — Chain-Envelope PEO Peeling & 3-Crown Signature Obstruction

We develop two reusable, purely order-theoretic sandwich theorems on a fixed finite poset
`(Fin q, le)` (`PlanarIntervals.IsPoset le`):
1. **Subset-Restricted Constructive PEO Peeling (`HasPEOSandwichOn`)**:
   - `hasPEOSandwichOn_snoc_universal`: removes an element universally comparable to all active
     elements by placing it at maximum PEO position.
   - `hasPEOSandwichOn_cons_simplicial`: peels one simplicial element whose active `G₁`-neighbors
     lie in a `G₂`-comparable subset `K`, adding `Clique(K)` to `G₁`.
   - `hasPEOSandwichOn_peel_topDownChain`: peels an entire top-down chain `L` whose external
     `G₁`-neighbors lie above `L` inside an external chain `E`, transferring all fill-in edges
     cleanly into `Clique(E)`.
2. **3-Crown Monotone Signature Obstruction (`threeCrownSignature_not_chordalSandwich`)**:
   Any three elements `w₀, w₁, w₂` with pairwise meets `u₀ = w₁ ∧ w₂`, `u₁ = w₀ ∧ w₂`,
   `u₂ = w₀ ∧ w₁` separated by three monotone Boolean predicates `(f₀, f₁, f₂)` whose values stay
   constant along each open arm `(uᵢ, wⱼ)` (`j ≠ i`) force a chordless simple cycle of length
   `≥ 6` in every sandwich graph `D` (`posetCover le ⊆ D ⊆ posetComp le`), refuting
   `HasChordalSandwich (posetCover le) (posetComp le)`. -/

section PosetSandwichEngine

/-- Subset-restricted Perfect Elimination Ordering on active vertices `{u : S u = true}`. -/
def IsPEOOn {q : Nat} (S : Fin q → Bool) (D : Fin q → Fin q → Bool) (pos : Fin q → Nat) : Prop :=
  (∀ u, D u u = false) ∧
  (∀ u v, D u v = D v u) ∧
  (∀ u v, S u = true → S v = true → pos u = pos v → u = v) ∧
  (∀ v u w, S v = true → S u = true → S w = true →
    D v u = true → D v w = true → pos v < pos u → pos v < pos w → u ≠ w → D u w = true)

/-- Existence of a PEO sandwich `(D, pos)` on the active vertex subset `S : Fin q → Bool`. -/
def HasPEOSandwichOn {q : Nat} (S : Fin q → Bool) (G₁ G₂ : Fin q → Fin q → Bool) : Prop :=
  ∃ (D : Fin q → Fin q → Bool) (pos : Fin q → Nat),
    IsPEOOn S D pos ∧
    (∀ u v, S u = true → S v = true → u ≠ v → G₁ u v = true → D u v = true) ∧
    (∀ u v, S u = true → S v = true → u ≠ v → D u v = true → G₂ u v = true)

/-- On the full vertex mask `fun _ => true`, `HasPEOSandwichOn` coincides with `HasPEOSandwich`. -/
theorem hasPEOSandwich_of_on_all {q : Nat} {G₁ G₂ : Fin q → Fin q → Bool}
    (h : HasPEOSandwichOn (fun _ => true) G₁ G₂) :
    PlanarIntervals.HasPEOSandwich G₁ G₂ := by
  obtain ⟨D, pos, ⟨hirr, hsym, hinj, hsimp⟩, hsub1, hsub2⟩ := h
  exact ⟨D, pos, ⟨hirr, hsym, fun u v => hinj u v rfl rfl,
    fun v u w => hsimp v u w rfl rfl rfl⟩,
    fun u v => hsub1 u v rfl rfl,
    fun u v => hsub2 u v rfl rfl⟩

/-- Clique graph on subset `E : Fin q → Bool`. -/
def subsetClique {q : Nat} (E : Fin q → Bool) (u v : Fin q) : Bool :=
  E u && E v && decide (u ≠ v)

/-- Monotonicity of `HasPEOSandwichOn` in the lower graph `G₁`. -/
theorem hasPEOSandwichOn_mono {q : Nat} {S : Fin q → Bool}
    {G₁ G₁' G₂ : Fin q → Fin q → Bool}
    (himp : ∀ u v, S u = true → S v = true → u ≠ v → G₁ u v = true → G₁' u v = true)
    (h : HasPEOSandwichOn S G₁' G₂) :
    HasPEOSandwichOn S G₁ G₂ := by
  obtain ⟨D, pos, hpeo, h1, h2⟩ := h
  exact ⟨D, pos, hpeo, fun u v hu hv hne hg => h1 u v hu hv hne (himp u v hu hv hne hg), h2⟩

/-- Base case: any subset `S` with at most `1` active element admits a trivial empty PEO sandwich. -/
theorem hasPEOSandwichOn_of_card_le_one {q : Nat} (S : Fin q → Bool)
    (G₁ G₂ : Fin q → Fin q → Bool)
    (hcard : ((PlanarIntervals.finList q).filter S).length ≤ 1) :
    HasPEOSandwichOn S G₁ G₂ := by
  have huniq : ∀ u v : Fin q, S u = true → S v = true → u = v := by
    intro u v hu hv
    apply Classical.byContradiction
    intro hne
    have hnd : ([u, v] : List (Fin q)).Nodup := by simp [hne]
    have hsub : ∀ x ∈ ([u, v] : List (Fin q)), x ∈ (PlanarIntervals.finList q).filter S := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x, hu⟩
      · rcases List.mem_cons.mp hx' with rfl | hnil
        · exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x, hv⟩
        · nomatch hnil
    have hle := NPCompleteness.nodup_length_le_of_subset hnd hsub
    simp at hle; omega
  refine ⟨fun _ _ => false, fun u => u.val,
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ heq => Fin.ext heq,
     fun _ _ _ _ _ _ hd _ _ _ _ => by cases hd⟩,
    fun u v hu hv hne _ => absurd (huniq u v hu hv) hne,
    fun _ _ _ _ _ hd => by cases hd⟩

private def maxNatOnFin {q : Nat} (f : Fin q → Nat) : List (Fin q) → Nat
  | [] => 0
  | x :: xs => Nat.max (f x) (maxNatOnFin f xs)

private theorem le_maxNatOnFin {q : Nat} (f : Fin q → Nat) :
    ∀ (l : List (Fin q)) (u : Fin q), u ∈ l → f u ≤ maxNatOnFin f l
  | [], _, hm => nomatch hm
  | x :: xs, u, hm => by
    dsimp only [maxNatOnFin]
    rcases List.mem_cons.mp hm with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxNatOnFin f xs u hxs) (Nat.le_max_right _ _)

/-- **Universal-Vertex Snoc Lemma (`hasPEOSandwichOn_snoc_universal`)**:
    If `b` is active (`S b = true`) and `G₂`-adjacent to every other active vertex (`G₂` symmetric),
    placing `b` at maximum PEO position reduces `HasPEOSandwichOn S G₁ G₂` to `S \ {b}`. -/
theorem hasPEOSandwichOn_snoc_universal {q : Nat} {S : Fin q → Bool}
    {G₁ G₂ : Fin q → Fin q → Bool} {b : Fin q}
    (_hb : S b = true)
    (hsym₂ : ∀ u v, G₂ u v = G₂ v u)
    (huniv : ∀ u, S u = true → u ≠ b → G₂ b u = true)
    (hsub : HasPEOSandwichOn (fun v => S v && decide (v ≠ b)) G₁ G₂) :
    HasPEOSandwichOn S G₁ G₂ := by
  let S' : Fin q → Bool := fun v => S v && decide (v ≠ b)
  obtain ⟨D', pos', ⟨hirr', hsym', hinj', hsimp'⟩, h1', h2'⟩ := hsub
  let topPos : Nat := maxNatOnFin pos' (PlanarIntervals.finList q) + 1
  let D (u v : Fin q) : Bool :=
    if u = v then false
    else if u = b ∨ v = b then true
    else D' u v
  let pos (u : Fin q) : Nat := if u = b then topPos else pos' u
  have hlt_top : ∀ u : Fin q, u ≠ b → pos u < pos b := by
    intro u hub
    dsimp only [pos, topPos]
    rw [if_neg hub, if_pos rfl]
    have hle := le_maxNatOnFin pos' (PlanarIntervals.finList q) u (PlanarIntervals.mem_finList u)
    omega
  have hS' : ∀ u : Fin q, S u = true → u ≠ b → S' u = true := by
    intro u hu hub; dsimp only [S']; rw [hu, decide_eq_true hub]; rfl
  refine ⟨D, pos, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u; dsimp only [D]; rw [if_pos rfl]
  · intro u v; dsimp only [D]
    by_cases huv : u = v
    · subst u; simp
    · rw [if_neg huv, if_neg (Ne.symm huv)]
      by_cases hub : u = b
      · subst u; simp
      · by_cases hvb : v = b
        · subst v; simp
        · simp [hub, hvb, hsym' u v]
  · intro u v hu hv heq
    by_cases hub : u = b
    · subst u
      by_cases hvb : v = b
      · exact hvb.symm
      · have := hlt_top v hvb; omega
    · by_cases hvb : v = b
      · subst v; have := hlt_top u hub; omega
      · dsimp only [pos] at heq
        rw [if_neg hub, if_neg hvb] at heq
        exact hinj' u v (hS' u hu hub) (hS' v hv hvb) heq
  · intro v u w hv hu hw hdvu hdvw hpvu hpvw huw
    by_cases hvb : v = b
    · subst v
      by_cases hub : u = b
      · subst u; dsimp only [D] at hdvu; simp at hdvu
      · have := hlt_top u hub; omega
    · dsimp only [D]
      rw [if_neg huw]
      by_cases hub : u = b
      · rw [if_pos (Or.inl hub)]
      · by_cases hwb : w = b
        · rw [if_pos (Or.inr hwb)]
        · rw [if_neg (fun h => h.elim hub hwb)]
          dsimp only [D] at hdvu hdvw
          have hvu : v ≠ u := fun h => by subst v; simp at hpvu
          have hvw : v ≠ w := fun h => by subst v; simp at hpvw
          rw [if_neg hvu, if_neg (fun h => h.elim hvb hub)] at hdvu
          rw [if_neg hvw, if_neg (fun h => h.elim hvb hwb)] at hdvw
          dsimp only [pos] at hpvu hpvw
          rw [if_neg hvb, if_neg hub] at hpvu
          rw [if_neg hvb, if_neg hwb] at hpvw
          exact hsimp' v u w (hS' v hv hvb) (hS' u hu hub) (hS' w hw hwb)
            hdvu hdvw hpvu hpvw huw
  · intro u v hu hv huv hg1
    dsimp only [D]; rw [if_neg huv]
    by_cases hbw : u = b ∨ v = b
    · rw [if_pos hbw]
    · rw [if_neg hbw]
      have hub : u ≠ b := fun h => hbw (Or.inl h)
      have hvb : v ≠ b := fun h => hbw (Or.inr h)
      exact h1' u v (hS' u hu hub) (hS' v hv hvb) huv hg1
  · intro u v hu hv huv hd
    dsimp only [D] at hd
    rw [if_neg huv] at hd
    by_cases hub : u = b
    · subst u; exact huniv v hv huv.symm
    · by_cases hvb : v = b
      · subst v; rw [hsym₂]; exact huniv u hu huv
      · rw [if_neg (fun h => h.elim hub hvb)] at hd
        exact h2' u v (hS' u hu hub) (hS' v hv hvb) huv hd

/-- **1-Vertex Simplicial Cons Lemma (`hasPEOSandwichOn_cons_simplicial`)**:
    If `x₀` (`S x₀ = true`) has all active `G₁`-neighbors contained in a subset `K ⊆ S \ {x₀}` of
    vertices `G₂`-adjacent to `x₀`, then eliminating `x₀` first (`pos x₀ = 0`) reduces
    `HasPEOSandwichOn S G₁ G₂` to `HasPEOSandwichOn (S \ {x₀}) (G₁ ∪ subsetClique K) G₂`. -/
theorem hasPEOSandwichOn_cons_simplicial {q : Nat} {S K : Fin q → Bool}
    {G₁ G₂ : Fin q → Fin q → Bool} {x₀ : Fin q}
    (_hx₀ : S x₀ = true)
    (hsym₁ : ∀ u v, G₁ u v = G₁ v u)
    (hsym₂ : ∀ u v, G₂ u v = G₂ v u)
    (_hK_sub : ∀ u, K u = true → S u = true ∧ u ≠ x₀)
    (hK_cov : ∀ u, S u = true → u ≠ x₀ → G₁ x₀ u = true → K u = true)
    (hK_comp : ∀ u, K u = true → G₂ x₀ u = true)
    (hsub : HasPEOSandwichOn (fun v => S v && decide (v ≠ x₀))
      (fun u w => G₁ u w || subsetClique K u w) G₂) :
    HasPEOSandwichOn S G₁ G₂ := by
  let S' : Fin q → Bool := fun v => S v && decide (v ≠ x₀)
  obtain ⟨D', pos', ⟨hirr', hsym', hinj', hsimp'⟩, h1', h2'⟩ := hsub
  let D (u v : Fin q) : Bool :=
    if u = v then false
    else if u = x₀ then K v
    else if v = x₀ then K u
    else D' u v
  let pos (u : Fin q) : Nat := if u = x₀ then 0 else pos' u + 1
  have hS' : ∀ u : Fin q, S u = true → u ≠ x₀ → S' u = true := by
    intro u hu hne; dsimp only [S']; rw [hu, decide_eq_true hne]; rfl
  refine ⟨D, pos, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u; dsimp only [D]; rw [if_pos rfl]
  · intro u v; dsimp only [D]
    by_cases huv : u = v
    · subst u; simp
    · rw [if_neg huv, if_neg (Ne.symm huv)]
      by_cases hux : u = x₀
      · subst u; rw [if_pos rfl, if_neg (Ne.symm huv), if_pos rfl]
      · by_cases hvx : v = x₀
        · subst v; rw [if_neg hux, if_pos rfl, if_pos rfl]
        · rw [if_neg hux, if_neg hvx, if_neg hvx, if_neg hux, hsym' u v]
  · intro u v hu hv heq
    dsimp only [pos] at heq
    by_cases hux : u = x₀
    · subst u
      by_cases hvx : v = x₀
      · exact hvx.symm
      · rw [if_pos rfl, if_neg hvx] at heq; omega
    · by_cases hvx : v = x₀
      · subst v; rw [if_neg hux, if_pos rfl] at heq; omega
      · rw [if_neg hux, if_neg hvx] at heq
        exact hinj' u v (hS' u hu hux) (hS' v hv hvx) (by omega)
  · intro v u w hv hu hw hdvu hdvw hpvu hpvw huw
    have hv_ne_u : v ≠ u := fun h => by subst v; omega
    have hv_ne_w : v ≠ w := fun h => by subst v; omega
    by_cases hvx : v = x₀
    · subst v
      dsimp only [D] at hdvu hdvw ⊢
      rw [if_neg hv_ne_u, if_pos rfl] at hdvu
      rw [if_neg hv_ne_w, if_pos rfl] at hdvw
      have hux : u ≠ x₀ := hv_ne_u.symm
      have hwx : w ≠ x₀ := hv_ne_w.symm
      rw [if_neg huw, if_neg hux, if_neg hwx]
      exact h1' u w (hS' u hu hux) (hS' w hw hwx) huw
        (Bool.or_eq_true_iff.mpr (Or.inr (by simp [subsetClique, hdvu, hdvw, huw])))
    · have hux : u ≠ x₀ := by
        intro h; subst u; dsimp only [pos] at hpvu; rw [if_neg hvx, if_pos rfl] at hpvu; omega
      have hwx : w ≠ x₀ := by
        intro h; subst w; dsimp only [pos] at hpvw; rw [if_neg hvx, if_pos rfl] at hpvw; omega
      dsimp only [D] at hdvu hdvw ⊢
      rw [if_neg hv_ne_u, if_neg hvx, if_neg hux] at hdvu
      rw [if_neg hv_ne_w, if_neg hvx, if_neg hwx] at hdvw
      rw [if_neg huw, if_neg hux, if_neg hwx]
      dsimp only [pos] at hpvu hpvw
      rw [if_neg hvx, if_neg hux] at hpvu
      rw [if_neg hvx, if_neg hwx] at hpvw
      exact hsimp' v u w (hS' v hv hvx) (hS' u hu hux) (hS' w hw hwx)
        hdvu hdvw (by omega) (by omega) huw
  · intro u v hu hv huv hg1
    dsimp only [D]; rw [if_neg huv]
    by_cases hux : u = x₀
    · subst u; rw [if_pos rfl]
      exact hK_cov v hv huv.symm hg1
    · rw [if_neg hux]
      by_cases hvx : v = x₀
      · subst v; rw [if_pos rfl]
        rw [hsym₁] at hg1
        exact hK_cov u hu huv hg1
      · rw [if_neg hvx]
        exact h1' u v (hS' u hu hux) (hS' v hv hvx) huv (Bool.or_eq_true_iff.mpr (Or.inl hg1))
  · intro u v hu hv huv hd
    dsimp only [D] at hd
    rw [if_neg huv] at hd
    by_cases hux : u = x₀
    · subst u; rw [if_pos rfl] at hd
      exact hK_comp v hd
    · rw [if_neg hux] at hd
      by_cases hvx : v = x₀
      · subst v; rw [if_pos rfl] at hd
        rw [hsym₂]; exact hK_comp u hd
      · rw [if_neg hvx] at hd
        exact h2' u v (hS' u hu hux) (hS' v hv hvx) huv hd

/-- **Top-Down Chain-Envelope Peeling Theorem (`hasPEOSandwichOn_peel_topDownChain`)**:
    Given a poset `(Fin q, le)` (`IsPoset le`), active mask `S`, symmetric graph `G₁`,
    a `Nodup` top-down chain `L` inside `S` (`x` before `y` in `L` implies `le y x = true`),
    and an external chain `E` inside `S \ L`, if every active `G₁`-neighbor `u` of any `y ∈ L`
    either belongs to `L` or satisfies `E u = true ∧ le y u = true`, then peeling `L` reduces
    `HasPEOSandwichOn S G₁ (posetComp le)` to
    `HasPEOSandwichOn (S \ L) (G₁ ∪ subsetClique E) (posetComp le)`. -/
theorem hasPEOSandwichOn_peel_topDownChain {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : PlanarIntervals.IsPoset le) :
    ∀ (L : List (Fin q)) {S E : Fin q → Bool} {G₁ : Fin q → Fin q → Bool},
      L.Nodup →
      (∀ x ∈ L, S x = true) →
      L.Pairwise (fun x y => le y x = true) →
      (∀ w, E w = true → S w = true ∧ w ∉ L) →
      (∀ u v, G₁ u v = G₁ v u) →
      (∀ y ∈ L, ∀ u, S u = true → u ≠ y → G₁ y u = true →
        u ∈ L ∨ (E u = true ∧ le y u = true)) →
      HasPEOSandwichOn (fun v => S v && decide (v ∉ L))
        (fun u w => G₁ u w || subsetClique E u w) (PlanarIntervals.posetComp le) →
      HasPEOSandwichOn S G₁ (PlanarIntervals.posetComp le)
  | [], S, _, G₁, _, _, _, _, _, _, hrem => by
    have heq : (fun v => S v && decide (v ∉ ([] : List (Fin q)))) = S := by
      funext v; simp
    rw [heq] at hrem
    exact hasPEOSandwichOn_mono (fun _ _ _ _ _ hg => Bool.or_eq_true_iff.mpr (Or.inl hg)) hrem
  | x :: xs, S, E, G₁, hnd, hL_S, hpw, hE_ext, hsym₁, hnbr, hrem => by
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    let K : Fin q → Bool := fun u => decide (u ∈ xs) || (E u && le x u)
    let S' : Fin q → Bool := fun v => S v && decide (v ≠ x)
    let G₁' : Fin q → Fin q → Bool := fun u w => G₁ u w || subsetClique K u w
    refine hasPEOSandwichOn_cons_simplicial (K := K)
      (hL_S x List.mem_cons_self) hsym₁ (PlanarIntervals.posetComp_symm le) ?_ ?_ ?_ ?_
    · intro u hKu
      rcases Bool.or_eq_true_iff.mp hKu with hxs | hEx
      · have hm : u ∈ xs := of_decide_eq_true hxs
        exact ⟨hL_S u (List.mem_cons_of_mem _ hm), fun heq => hnd.1 (heq ▸ hm)⟩
      · obtain ⟨hEu, _⟩ := Bool.and_eq_true_iff.mp hEx
        obtain ⟨hSu, hnotL⟩ := hE_ext u hEu
        exact ⟨hSu, fun heq => hnotL (heq ▸ List.mem_cons_self)⟩
    · intro u hSu hux hg1
      dsimp only [K]
      rcases hnbr x List.mem_cons_self u hSu hux hg1 with huL | ⟨hEu, hlexu⟩
      · rcases List.mem_cons.mp huL with rfl | huxs
        · exact absurd rfl hux
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true huxs))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hEu, hlexu⟩))
    · intro u hKu
      have hne_xu : x ≠ u := by
        intro heq; subst heq
        rcases Bool.or_eq_true_iff.mp hKu with hxs | hEx
        · exact hnd.1 (of_decide_eq_true hxs)
        · exact (hE_ext x (Bool.and_eq_true_iff.mp hEx).1).2 List.mem_cons_self
      dsimp only [PlanarIntervals.posetComp]
      rcases Bool.or_eq_true_iff.mp hKu with hxs | hEx
      · have hlux : le u x = true := hpw.1 u (of_decide_eq_true hxs)
        exact Bool.or_eq_true_iff.mpr
          (Or.inr ((PlanarIntervals.posetLt_iff le u x).mpr ⟨hlux, hne_xu.symm⟩))
      · have hlexu : le x u = true := (Bool.and_eq_true_iff.mp hEx).2
        exact Bool.or_eq_true_iff.mpr
          (Or.inl ((PlanarIntervals.posetLt_iff le x u).mpr ⟨hlexu, hne_xu⟩))
    · -- Apply IH to `xs` on `S'` and `G₁'`:
      refine hasPEOSandwichOn_peel_topDownChain hp xs (E := E) hnd.2 ?_ hpw.2 ?_ ?_ ?_ ?_
      · intro y hy
        dsimp only [S']
        exact Bool.and_eq_true_iff.mpr
          ⟨hL_S y (List.mem_cons_of_mem _ hy), decide_eq_true (fun heq => hnd.1 (heq ▸ hy))⟩
      · intro w hEw
        obtain ⟨hSw, hnotL⟩ := hE_ext w hEw
        refine ⟨Bool.and_eq_true_iff.mpr
          ⟨hSw, decide_eq_true (fun heq => hnotL (heq ▸ List.mem_cons_self))⟩,
          fun hm => hnotL (List.mem_cons_of_mem _ hm)⟩
      · intro u v
        dsimp only [G₁', subsetClique]
        rw [hsym₁ u v]
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, Ne.symm huv, Bool.and_comm (K u) (K v)]
      · intro y hy u hS'u huy hg1'
        obtain ⟨hSu, hux_b⟩ := Bool.and_eq_true_iff.mp hS'u
        have hux : u ≠ x := of_decide_eq_true hux_b
        have hleyx : le y x = true := hpw.1 y hy
        rcases Bool.or_eq_true_iff.mp hg1' with hg1 | hclK
        · rcases hnbr y (List.mem_cons_of_mem _ hy) u hSu huy hg1 with huL | hEu
          · rcases List.mem_cons.mp huL with rfl | huxs
            · exact absurd rfl hux
            · exact Or.inl huxs
          · exact Or.inr hEu
        · dsimp only [subsetClique] at hclK
          have hKu : K u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hclK).1).2
          rcases Bool.or_eq_true_iff.mp hKu with huxs | hEx
          · exact Or.inl (of_decide_eq_true huxs)
          · obtain ⟨hEu, hlexu⟩ := Bool.and_eq_true_iff.mp hEx
            exact Or.inr ⟨hEu, hp.trans y x u hleyx hlexu⟩
      · -- Show `G₁' ∪ subsetClique E` on `S' \ xs = S \ (x :: xs)` follows from `hrem`:
        have hmask_eq :
            (fun v => S' v && decide (v ∉ xs)) = (fun v => S v && decide (v ∉ (x :: xs))) := by
          funext v
          dsimp only [S']
          by_cases hvx : v = x <;> by_cases hvxs : v ∈ xs <;> simp [hvx, hvxs]
        rw [hmask_eq]
        refine hasPEOSandwichOn_mono ?_ hrem
        intro u w hSuw hSww huw hg
        have hnot_u : u ∉ xs := fun hm => by
          have := (Bool.and_eq_true_iff.mp hSuw).2
          simp [List.mem_cons_of_mem _ hm] at this
        have hnot_w : w ∉ xs := fun hm => by
          have := (Bool.and_eq_true_iff.mp hSww).2
          simp [List.mem_cons_of_mem _ hm] at this
        rcases Bool.or_eq_true_iff.mp hg with hg1' | hclE
        · rcases Bool.or_eq_true_iff.mp hg1' with hg1 | hclK
          · exact Bool.or_eq_true_iff.mpr (Or.inl hg1)
          · dsimp only [subsetClique] at hclK
            have hKu : K u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hclK).1).1
            have hKw : K w = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hclK).1).2
            dsimp only [K] at hKu hKw
            simp only [decide_eq_false hnot_u, decide_eq_false hnot_w, Bool.false_or] at hKu hKw
            have hEu := (Bool.and_eq_true_iff.mp hKu).1
            have hEw := (Bool.and_eq_true_iff.mp hKw).1
            exact Bool.or_eq_true_iff.mpr (Or.inr (by simp [subsetClique, hEu, hEw, huw]))
        · exact Bool.or_eq_true_iff.mpr (Or.inr hclE)

/-! ### 3-Crown Monotone Signature Obstruction to `HasChordalSandwich` -/

private theorem nodup_append_left {α : Type} :
    ∀ {A B : List α}, (A ++ B).Nodup → A.Nodup
  | [], _, _ => List.Pairwise.nil
  | _ :: _, _, h => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (.inl ha), nodup_append_left h.2⟩

private theorem nodup_append_of_disj {α : Type} :
    ∀ {A B : List α}, A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) → (A ++ B).Nodup
  | [], _, _, hB, _ => hB
  | a :: as, _, hA, hB, hdisj => by
    rw [List.nodup_cons] at hA
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨fun hm => hm.elim hA.1 (hdisj a List.mem_cons_self),
      nodup_append_of_disj hA.2 hB (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩

private theorem nodup_reverse_of_nodup {α : Type} :
    ∀ {L : List α}, L.Nodup → L.reverse.Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.reverse_cons]
    refine nodup_append_of_disj (nodup_reverse_of_nodup h.2)
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩) ?_
    intro x hx hmem
    rcases List.mem_cons.mp hmem with rfl | hnil
    · exact h.1 (List.mem_reverse.mp hx)
    · nomatch hnil

private def crownPieceSig : Nat → Bool × Bool × Bool
  | 0 | 1 | 11 => (true, false, false)
  | 2 => (true, false, true)
  | 3 | 4 | 5 => (false, false, true)
  | 6 => (false, true, true)
  | 7 | 8 | 9 => (false, true, false)
  | _ => (true, true, false)

private def suffixCat12 {α : Type} (P : Nat → List α) : Nat → List α
  | 0 => P 11
  | k + 1 => P (11 - (k + 1)) ++ suffixCat12 P k

private theorem suffixCat12_nodup {α : Type} (P : Nat → List α)
    (hndP : ∀ t < 12, (P t).Nodup)
    (hdisjP : ∀ s t, s < t → t < 12 → ∀ x, x ∈ P s → x ∈ P t → False) :
    ∀ k ≤ 11, (suffixCat12 P k).Nodup ∧
      ∀ x ∈ suffixCat12 P k, ∃ j, 11 - k ≤ j ∧ j < 12 ∧ x ∈ P j
  | 0, _ => ⟨hndP 11 (by omega), fun x hx => ⟨11, by omega, by omega, hx⟩⟩
  | k + 1, hk => by
    obtain ⟨hnd_k, hmem_k⟩ := suffixCat12_nodup P hndP hdisjP k (by omega)
    dsimp only [suffixCat12]
    refine ⟨nodup_append_of_disj (hndP (11 - (k + 1)) (by omega)) hnd_k ?_, ?_⟩
    · intro x hxl hxr
      obtain ⟨j, hj_ge, hj_lt, hxj⟩ := hmem_k x hxr
      exact hdisjP (11 - (k + 1)) j (by omega) hj_lt x hxl hxj
    · intro x hx
      rcases List.mem_append.mp hx with hxl | hxr
      · exact ⟨11 - (k + 1), Nat.le_refl _, by omega, hxl⟩
      · obtain ⟨j, hj_ge, hj_lt, hxj⟩ := hmem_k x hxr
        exact ⟨j, by omega, hj_lt, hxj⟩

private theorem dwalk_step_and_last_pub {V : Type} {D : V → V → Bool} :
    ∀ (u : V) (W : List V) (f : V), PlanarIntervals.IsDWalk D u W f →
      (∀ (i : Nat) (hi : i + 1 < (u :: W).length),
        D ((u :: W)[i]'(by omega)) ((u :: W)[i + 1]'hi) = true) ∧
      D ((u :: W)[(u :: W).length - 1]'(by simp)) f = true
  | u, [], f, h => ⟨fun i hi => by simp at hi, by simpa using h⟩
  | u, w :: ws, f, ⟨huw, hrest⟩ => by
    obtain ⟨hstep, hlast⟩ := dwalk_step_and_last_pub w ws f hrest
    refine ⟨fun i hi => ?_, by simpa using hlast⟩
    cases i with
    | zero => simpa using huw
    | succ i' => exact hstep i' (Nat.lt_of_succ_lt_succ hi)

private theorem closed_dwalk_edges {V : Type} {D : V → V → Bool} {first : V} {rest : List V}
    (hw : PlanarIntervals.IsDWalk D first rest first) :
    ∀ i (hi : i < (first :: rest).length),
      D ((first :: rest)[i]'hi)
        ((first :: rest)[PlanarIntervals.cycNext (first :: rest).length i]'
          (PlanarIntervals.cycNext_lt hi)) = true := by
  obtain ⟨hstep, hlast⟩ := dwalk_step_and_last_pub first rest first hw
  intro i hi
  unfold PlanarIntervals.cycNext
  by_cases hwrap : i + 1 = (first :: rest).length
  · simp only [hwrap, ↓reduceIte]
    have hi_eq : i = (first :: rest).length - 1 := by omega
    subst hi_eq
    simpa using hlast
  · simp only [hwrap, ↓reduceIte]
    exact hstep i (by omega)

/-- **3-Crown Monotone Signature Obstruction (`threeCrownSignature_not_chordalSandwich`)**:
    In any finite poset `(Fin q, le)`, suppose `w₀, w₁, w₂` and their pairwise meets
    `u₀ = w₁ ∧ w₂`, `u₁ = w₀ ∧ w₂`, `u₂ = w₀ ∧ w₁` admit three monotone Boolean predicates
    `f₀, f₁, f₂ : Fin q → Bool` separating the 6 crown elements with signatures
    `w₀ ↦ (0,1,1), w₁ ↦ (1,0,1), w₂ ↦ (1,1,0), u₀ ↦ (1,0,0), u₁ ↦ (0,1,0), u₂ ↦ (0,0,1)`
    such that every element `z` in an open interval `(uᵢ, wⱼ)` (`j ≠ i`) has the same
    `(f₀, f₁, f₂)` signature as `uᵢ`. Then `¬ HasChordalSandwich (posetCover le) (posetComp le)`. -/
theorem threeCrownSignature_not_chordalSandwich {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : PlanarIntervals.IsPoset le)
    {w₀ w₁ w₂ u₀ u₁ u₂ : Fin q}
    (hm₀ : PlanarIntervals.IsMeetOf le w₁ w₂ u₀)
    (hm₁ : PlanarIntervals.IsMeetOf le w₀ w₂ u₁)
    (hm₂ : PlanarIntervals.IsMeetOf le w₀ w₁ u₂)
    {f₀ f₁ f₂ : Fin q → Bool}
    (hf₀ : ∀ x y, le x y = true → f₀ x = true → f₀ y = true)
    (hf₁ : ∀ x y, le x y = true → f₁ x = true → f₁ y = true)
    (hf₂ : ∀ x y, le x y = true → f₂ x = true → f₂ y = true)
    (hw₀ : f₀ w₀ = false ∧ f₁ w₀ = true ∧ f₂ w₀ = true)
    (hw₁ : f₀ w₁ = true ∧ f₁ w₁ = false ∧ f₂ w₁ = true)
    (hw₂ : f₀ w₂ = true ∧ f₁ w₂ = true ∧ f₂ w₂ = false)
    (hu₀ : f₀ u₀ = true ∧ f₁ u₀ = false ∧ f₂ u₀ = false)
    (hu₁ : f₀ u₁ = false ∧ f₁ u₁ = true ∧ f₂ u₁ = false)
    (hu₂ : f₀ u₂ = false ∧ f₁ u₂ = false ∧ f₂ u₂ = true)
    (hI₀₁ : ∀ z, PlanarIntervals.posetLt le u₀ z = true → PlanarIntervals.posetLt le z w₁ = true →
      f₀ z = true ∧ f₁ z = false ∧ f₂ z = false)
    (hI₀₂ : ∀ z, PlanarIntervals.posetLt le u₀ z = true → PlanarIntervals.posetLt le z w₂ = true →
      f₀ z = true ∧ f₁ z = false ∧ f₂ z = false)
    (hI₁₀ : ∀ z, PlanarIntervals.posetLt le u₁ z = true → PlanarIntervals.posetLt le z w₀ = true →
      f₀ z = false ∧ f₁ z = true ∧ f₂ z = false)
    (hI₁₂ : ∀ z, PlanarIntervals.posetLt le u₁ z = true → PlanarIntervals.posetLt le z w₂ = true →
      f₀ z = false ∧ f₁ z = true ∧ f₂ z = false)
    (hI₂₀ : ∀ z, PlanarIntervals.posetLt le u₂ z = true → PlanarIntervals.posetLt le z w₀ = true →
      f₀ z = false ∧ f₁ z = false ∧ f₂ z = true)
    (hI₂₁ : ∀ z, PlanarIntervals.posetLt le u₂ z = true → PlanarIntervals.posetLt le z w₁ = true →
      f₀ z = false ∧ f₁ z = false ∧ f₂ z = true) :
    ¬ PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover le) (PlanarIntervals.posetComp le) := by
  rintro ⟨D, hirr, hsym, hchord, hcov_sub, hcomp_sub⟩
  let sig (x : Fin q) : Bool × Bool × Bool := (f₀ x, f₁ x, f₂ x)
  have hsig_w0 : sig w₀ = (false, true, true) := Prod.ext hw₀.1 (Prod.ext hw₀.2.1 hw₀.2.2)
  have hsig_w1 : sig w₁ = (true, false, true) := Prod.ext hw₁.1 (Prod.ext hw₁.2.1 hw₁.2.2)
  have hsig_w2 : sig w₂ = (true, true, false) := Prod.ext hw₂.1 (Prod.ext hw₂.2.1 hw₂.2.2)
  have hsig_u0 : sig u₀ = (true, false, false) := Prod.ext hu₀.1 (Prod.ext hu₀.2.1 hu₀.2.2)
  have hsig_u1 : sig u₁ = (false, true, false) := Prod.ext hu₁.1 (Prod.ext hu₁.2.1 hu₁.2.2)
  have hsig_u2 : sig u₂ = (false, false, true) := Prod.ext hu₂.1 (Prod.ext hu₂.2.1 hu₂.2.2)
  -- Strict order along all 6 crown comparabilities:
  have hlt01 : PlanarIntervals.posetLt le u₀ w₁ = true :=
    (PlanarIntervals.posetLt_iff le u₀ w₁).mpr ⟨hm₀.1, fun h => by rw [h, hw₁.2.2] at hu₀; cases hu₀.2.2⟩
  have hlt02 : PlanarIntervals.posetLt le u₀ w₂ = true :=
    (PlanarIntervals.posetLt_iff le u₀ w₂).mpr ⟨hm₀.2.1, fun h => by rw [h, hw₂.2.1] at hu₀; cases hu₀.2.1⟩
  have hlt10 : PlanarIntervals.posetLt le u₁ w₀ = true :=
    (PlanarIntervals.posetLt_iff le u₁ w₀).mpr ⟨hm₁.1, fun h => by rw [h, hw₀.2.2] at hu₁; cases hu₁.2.2⟩
  have hlt12 : PlanarIntervals.posetLt le u₁ w₂ = true :=
    (PlanarIntervals.posetLt_iff le u₁ w₂).mpr ⟨hm₁.2.1, fun h => by rw [h, hw₂.1] at hu₁; cases hu₁.1⟩
  have hlt20 : PlanarIntervals.posetLt le u₂ w₀ = true :=
    (PlanarIntervals.posetLt_iff le u₂ w₀).mpr ⟨hm₂.1, fun h => by rw [h, hw₀.2.1] at hu₂; cases hu₂.2.1⟩
  have hlt21 : PlanarIntervals.posetLt le u₂ w₁ = true :=
    (PlanarIntervals.posetLt_iff le u₂ w₁).mpr ⟨hm₂.2.1, fun h => by rw [h, hw₁.1] at hu₂; cases hu₂.1⟩
  have mkArm : ∀ {u v : Fin q}, PlanarIntervals.posetLt le u v = true →
      ∃ W : List (Fin q),
        (∀ z ∈ W, PlanarIntervals.posetLt le u z = true ∧ PlanarIntervals.posetLt le z v = true) ∧
        PlanarIntervals.IsInducedDWalk D u W v := by
    intro u v huv
    obtain ⟨W₀, hw0_walk, hsub0⟩ := PlanarIntervals.exists_cover_walk hp huv
    have hd0 := PlanarIntervals.isDWalk_mono (PlanarIntervals.posetCover_irrefl le) hcov_sub hw0_walk
    have hne : u ≠ v := (PlanarIntervals.posetLt_iff le u v).mp huv |>.2
    obtain ⟨W, hW_sub, hind⟩ :=
      PlanarIntervals.exists_induced_dwalk hirr hsym W₀.length (Nat.le_refl _) hne hd0
    exact ⟨W, fun z hz => hsub0 z (hW_sub z hz), hind⟩
  obtain ⟨W₀₁, hB₀₁, hd₀₁, hnd₀₁, hlin₀₁⟩ := mkArm hlt01
  obtain ⟨W₂₁, hB₂₁, hd₂₁, hnd₂₁, hlin₂₁⟩ := mkArm hlt21
  obtain ⟨W₂₀, hB₂₀, hd₂₀, hnd₂₀, hlin₂₀⟩ := mkArm hlt20
  obtain ⟨W₁₀, hB₁₀, hd₁₀, hnd₁₀, hlin₁₀⟩ := mkArm hlt10
  obtain ⟨W₁₂, hB₁₂, hd₁₂, hnd₁₂, hlin₁₂⟩ := mkArm hlt12
  obtain ⟨W₀₂, hB₀₂, hd₀₂, hnd₀₂, hlin₀₂⟩ := mkArm hlt02
  -- Signatures on open-interval lists:
  have hsig_W01 : ∀ z ∈ W₀₁, sig z = (true, false, false) := fun z hz => by
    obtain ⟨h1, h2⟩ := hB₀₁ z hz; obtain ⟨a, b, c⟩ := hI₀₁ z h1 h2; exact Prod.ext a (Prod.ext b c)
  have hsig_W02 : ∀ z ∈ W₀₂, sig z = (true, false, false) := fun z hz => by
    obtain ⟨h1, h2⟩ := hB₀₂ z hz; obtain ⟨a, b, c⟩ := hI₀₂ z h1 h2; exact Prod.ext a (Prod.ext b c)
  have hsig_W10 : ∀ z ∈ W₁₀, sig z = (false, true, false) := fun z hz => by
    obtain ⟨h1, h2⟩ := hB₁₀ z hz; obtain ⟨a, b, c⟩ := hI₁₀ z h1 h2; exact Prod.ext a (Prod.ext b c)
  have hsig_W12 : ∀ z ∈ W₁₂, sig z = (false, true, false) := fun z hz => by
    obtain ⟨h1, h2⟩ := hB₁₂ z hz; obtain ⟨a, b, c⟩ := hI₁₂ z h1 h2; exact Prod.ext a (Prod.ext b c)
  have hsig_W20 : ∀ z ∈ W₂₀, sig z = (false, false, true) := fun z hz => by
    obtain ⟨h1, h2⟩ := hB₂₀ z hz; obtain ⟨a, b, c⟩ := hI₂₀ z h1 h2; exact Prod.ext a (Prod.ext b c)
  have hsig_W21 : ∀ z ∈ W₂₁, sig z = (false, false, true) := fun z hz => by
    obtain ⟨h1, h2⟩ := hB₂₁ z hz; obtain ⟨a, b, c⟩ := hI₂₁ z h1 h2; exact Prod.ext a (Prod.ext b c)
  -- Disjointness inside same-signature corner pairs via meet universal property:
  have hnot_le_W01_w2 : ∀ z ∈ W₀₁, le z w₂ = false := by
    intro z hz; apply Bool.eq_false_iff.mpr; intro hzw2
    obtain ⟨hu0z, hzw1⟩ := hB₀₁ z hz
    have hzu0 := hm₀.2.2 z ((PlanarIntervals.posetLt_iff le z w₁).mp hzw1).1 hzw2
    have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le u₀ z).mp hu0z
    exact hne (hp.antisymm u₀ z h1 hzu0)
  have hnot_le_W02_w1 : ∀ z ∈ W₀₂, le z w₁ = false := by
    intro z hz; apply Bool.eq_false_iff.mpr; intro hzw1
    obtain ⟨hu0z, hzw2⟩ := hB₀₂ z hz
    have hzu0 := hm₀.2.2 z hzw1 ((PlanarIntervals.posetLt_iff le z w₂).mp hzw2).1
    have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le u₀ z).mp hu0z
    exact hne (hp.antisymm u₀ z h1 hzu0)
  have hnot_le_W10_w2 : ∀ z ∈ W₁₀, le z w₂ = false := by
    intro z hz; apply Bool.eq_false_iff.mpr; intro hzw2
    obtain ⟨hu1z, hzw0⟩ := hB₁₀ z hz
    have hzu1 := hm₁.2.2 z ((PlanarIntervals.posetLt_iff le z w₀).mp hzw0).1 hzw2
    have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le u₁ z).mp hu1z
    exact hne (hp.antisymm u₁ z h1 hzu1)
  have hnot_le_W12_w0 : ∀ z ∈ W₁₂, le z w₀ = false := by
    intro z hz; apply Bool.eq_false_iff.mpr; intro hzw0
    obtain ⟨hu1z, hzw2⟩ := hB₁₂ z hz
    have hzu1 := hm₁.2.2 z hzw0 ((PlanarIntervals.posetLt_iff le z w₂).mp hzw2).1
    have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le u₁ z).mp hu1z
    exact hne (hp.antisymm u₁ z h1 hzu1)
  have hnot_le_W20_w1 : ∀ z ∈ W₂₀, le z w₁ = false := by
    intro z hz; apply Bool.eq_false_iff.mpr; intro hzw1
    obtain ⟨hu2z, hzw0⟩ := hB₂₀ z hz
    have hzu2 := hm₂.2.2 z ((PlanarIntervals.posetLt_iff le z w₀).mp hzw0).1 hzw1
    have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le u₂ z).mp hu2z
    exact hne (hp.antisymm u₂ z h1 hzu2)
  have hnot_le_W21_w0 : ∀ z ∈ W₂₁, le z w₀ = false := by
    intro z hz; apply Bool.eq_false_iff.mpr; intro hzw0
    obtain ⟨hu2z, hzw1⟩ := hB₂₁ z hz
    have hzu2 := hm₂.2.2 z hzw0 ((PlanarIntervals.posetLt_iff le z w₁).mp hzw1).1
    have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le u₂ z).mp hu2z
    exact hne (hp.antisymm u₂ z h1 hzu2)
  -- Assemble the 6-arm closed walk:
  -- u₀ -(W₀₁)-> w₁ -(W₂₁.rev)-> u₂ -(W₂₀)-> w₀ -(W₁₀.rev)-> u₁ -(W₁₂)-> w₂ -(W₀₂.rev)-> u₀
  let seg₁ : List (Fin q) := W₀₁ ++ w₁ :: W₂₁.reverse
  let seg₂ : List (Fin q) := seg₁ ++ u₂ :: W₂₀
  let seg₃ : List (Fin q) := seg₂ ++ w₀ :: W₁₀.reverse
  let seg₄ : List (Fin q) := seg₃ ++ u₁ :: W₁₂
  let rest : List (Fin q) := seg₄ ++ w₂ :: W₀₂.reverse
  let cyc : List (Fin q) := u₀ :: rest
  have hw_seg1 : PlanarIntervals.IsDWalk D u₀ seg₁ u₂ :=
    PlanarIntervals.isDWalk_append hd₀₁ (PlanarIntervals.isDWalk_rev hsym hd₂₁)
  have hw_seg2 : PlanarIntervals.IsDWalk D u₀ seg₂ w₀ :=
    PlanarIntervals.isDWalk_append hw_seg1 hd₂₀
  have hw_seg3 : PlanarIntervals.IsDWalk D u₀ seg₃ u₁ :=
    PlanarIntervals.isDWalk_append hw_seg2 (PlanarIntervals.isDWalk_rev hsym hd₁₀)
  have hw_seg4 : PlanarIntervals.IsDWalk D u₀ seg₄ w₂ :=
    PlanarIntervals.isDWalk_append hw_seg3 hd₁₂
  have hw_cyc : PlanarIntervals.IsDWalk D u₀ rest u₀ :=
    PlanarIntervals.isDWalk_append hw_seg4 (PlanarIntervals.isDWalk_rev hsym hd₀₂)
  -- Assign each of the 12 pieces a distinct role tag `0..11`:
  have hmem_piece : ∀ x ∈ cyc,
      x = u₀ ∨ x ∈ W₀₁ ∨ x = w₁ ∨ x ∈ W₂₁ ∨ x = u₂ ∨ x ∈ W₂₀ ∨
      x = w₀ ∨ x ∈ W₁₀ ∨ x = u₁ ∨ x ∈ W₁₂ ∨ x = w₂ ∨ x ∈ W₀₂ := by
    intro x hx
    dsimp only [cyc, rest, seg₄, seg₃, seg₂, seg₁] at hx
    rcases List.mem_cons.mp hx with rfl | h_r
    · exact Or.inl rfl
    · rcases List.mem_append.mp h_r with h_s4 | hw2_r
      · rcases List.mem_append.mp h_s4 with h_s3 | hu1_r
        · rcases List.mem_append.mp h_s3 with h_s2 | hw0_r
          · rcases List.mem_append.mp h_s2 with h_s1 | hu2_r
            · rcases List.mem_append.mp h_s1 with hw01 | hw1_r
              · exact Or.inr (Or.inl hw01)
              · rcases List.mem_cons.mp hw1_r with rfl | hw21
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_reverse.mp hw21))))
            · rcases List.mem_cons.mp hu2_r with rfl | hw20
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw20)))))
          · rcases List.mem_cons.mp hw0_r with rfl | hw10
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl (List.mem_reverse.mp hw10))))))))
        · rcases List.mem_cons.mp hu1_r with rfl | hw12
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl hw12)))))))))
      · rcases List.mem_cons.mp hw2_r with rfl | hw02
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (List.mem_reverse.mp hw02)))))))))))
  -- Pairwise disjointness helper for `cyc.Nodup`:
  have hnd_W01 : W₀₁.Nodup := nodup_append_left (List.nodup_cons.mp hnd₀₁).2
  have hnd_W21r : W₂₁.reverse.Nodup := nodup_reverse_of_nodup (nodup_append_left (List.nodup_cons.mp hnd₂₁).2)
  have hnd_W20 : W₂₀.Nodup := nodup_append_left (List.nodup_cons.mp hnd₂₀).2
  have hnd_W10r : W₁₀.reverse.Nodup := nodup_reverse_of_nodup (nodup_append_left (List.nodup_cons.mp hnd₁₀).2)
  have hnd_W12 : W₁₂.Nodup := nodup_append_left (List.nodup_cons.mp hnd₁₂).2
  have hnd_W02r : W₀₂.reverse.Nodup := nodup_reverse_of_nodup (nodup_append_left (List.nodup_cons.mp hnd₀₂).2)
  let P : Nat → List (Fin q)
    | 0 => [u₀] | 1 => W₀₁ | 2 => [w₁] | 3 => W₂₁.reverse | 4 => [u₂] | 5 => W₂₀
    | 6 => [w₀] | 7 => W₁₀.reverse | 8 => [u₁] | 9 => W₁₂ | 10 => [w₂] | _ => W₀₂.reverse
  have hndP : ∀ t < 12, (P t).Nodup := by
    intro t ht
    have hsing : ∀ z : Fin q, ([z] : List (Fin q)).Nodup :=
      fun _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩
    match t with
    | 0 => exact hsing u₀
    | 1 => exact hnd_W01
    | 2 => exact hsing w₁
    | 3 => exact hnd_W21r
    | 4 => exact hsing u₂
    | 5 => exact hnd_W20
    | 6 => exact hsing w₀
    | 7 => exact hnd_W10r
    | 8 => exact hsing u₁
    | 9 => exact hnd_W12
    | 10 => exact hsing w₂
    | 11 => exact hnd_W02r
    | n + 12 => omega
  have sig_of : ∀ k < 12, ∀ z ∈ P k, sig z = crownPieceSig k := by
    intro k hk z hz
    match k with
    | 0 => simp [P] at hz; subst z; exact hsig_u0
    | 1 => exact hsig_W01 z hz
    | 2 => simp [P] at hz; subst z; exact hsig_w1
    | 3 => exact hsig_W21 z (List.mem_reverse.mp hz)
    | 4 => simp [P] at hz; subst z; exact hsig_u2
    | 5 => exact hsig_W20 z hz
    | 6 => simp [P] at hz; subst z; exact hsig_w0
    | 7 => exact hsig_W10 z (List.mem_reverse.mp hz)
    | 8 => simp [P] at hz; subst z; exact hsig_u1
    | 9 => exact hsig_W12 z hz
    | 10 => simp [P] at hz; subst z; exact hsig_w2
    | 11 => simp [P] at hz; exact hsig_W02 z hz
    | n + 12 => omega
  have hdisjP : ∀ s t, s < t → t < 12 → ∀ x, x ∈ P s → x ∈ P t → False := by
    intro s t hst ht12 x hxs hxt
    have heq_sig : crownPieceSig s = crownPieceSig t :=
      (sig_of s (by omega) x hxs).symm.trans (sig_of t ht12 x hxt)
    match s, t with
    | 0, 1 =>
      simp [P] at hxs hxt; subst x
      exact ((PlanarIntervals.posetLt_iff le u₀ u₀).mp (hB₀₁ u₀ hxt).1).2 rfl
    | 0, 11 =>
      simp [P] at hxs hxt; subst x
      exact ((PlanarIntervals.posetLt_iff le u₀ u₀).mp (hB₀₂ u₀ hxt).1).2 rfl
    | 1, 11 =>
      simp [P] at hxs hxt
      have h1 := hnot_le_W01_w2 x hxs
      have h2 := ((PlanarIntervals.posetLt_iff le x w₂).mp (hB₀₂ x hxt).2).1
      rw [h2] at h1; cases h1
    | 3, 4 =>
      simp [P] at hxs hxt; subst x
      exact ((PlanarIntervals.posetLt_iff le u₂ u₂).mp (hB₂₁ u₂ hxs).1).2 rfl
    | 3, 5 =>
      simp [P] at hxs hxt
      have h1 := hnot_le_W21_w0 x hxs
      have h2 := ((PlanarIntervals.posetLt_iff le x w₀).mp (hB₂₀ x hxt).2).1
      rw [h2] at h1; cases h1
    | 4, 5 =>
      simp [P] at hxs hxt; subst x
      exact ((PlanarIntervals.posetLt_iff le u₂ u₂).mp (hB₂₀ u₂ hxt).1).2 rfl
    | 7, 8 =>
      simp [P] at hxs hxt; subst x
      exact ((PlanarIntervals.posetLt_iff le u₁ u₁).mp (hB₁₀ u₁ hxs).1).2 rfl
    | 7, 9 =>
      simp [P] at hxs hxt
      have h1 := hnot_le_W10_w2 x hxs
      have h2 := ((PlanarIntervals.posetLt_iff le x w₂).mp (hB₁₂ x hxt).2).1
      rw [h2] at h1; cases h1
    | 8, 9 =>
      simp [P] at hxs hxt; subst x
      exact ((PlanarIntervals.posetLt_iff le u₁ u₁).mp (hB₁₂ u₁ hxt).1).2 rfl
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6
    | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7
    | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8
    | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 9
    | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 10
    | 11, _ | n + 12, _ => omega
    | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10
    | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10
    | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10 | 2, 11
    | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10 | 3, 11
    | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10 | 4, 11
    | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10 | 5, 11
    | 6, 7 | 6, 8 | 6, 9 | 6, 10 | 6, 11
    | 7, 10 | 7, 11 | 8, 10 | 8, 11 | 9, 10 | 9, 11 | 10, 11 =>
      dsimp [crownPieceSig] at heq_sig; cases heq_sig
    | _, n + 12 => omega
  have hnd_cyc : cyc.Nodup := by
    have h11 := (suffixCat12_nodup P hndP hdisjP 11 (Nat.le_refl 11)).1
    have heq_cyc : suffixCat12 P 11 = cyc := by
      dsimp only [suffixCat12, P, cyc, rest, seg₄, seg₃, seg₂, seg₁]
      simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [← heq_cyc]; exact h11
  have hlen_cyc : 4 ≤ cyc.length := by
    dsimp only [cyc, rest, seg₄, seg₃, seg₂, seg₁]
    simp only [List.length_cons, List.length_append]
    omega
  have hsc : PlanarIntervals.SimpleCycle (fun u v => D u v = true) cyc :=
    ⟨hlen_cyc, hnd_cyc, closed_dwalk_edges hw_cyc⟩
  obtain ⟨i, j, hi, hj, hnc, hdij⟩ := hchord cyc hsc
  let x := cyc[i]'hi
  let y := cyc[j]'hj
  have hxy_ne : x ≠ y := PlanarIntervals.getElem_ne_of_nodup hnd_cyc hi hj (Nat.ne_of_lt hnc.1)
  have hcomp_xy : PlanarIntervals.posetComp le x y = true := hcomp_sub x y hxy_ne hdij
  -- Any comparable pair `{x, y}` on `cyc` lies in a single one of the 6 arms!
  let arm₀₁ := u₀ :: W₀₁ ++ [w₁]
  let arm₂₁ := u₂ :: W₂₁ ++ [w₁]
  let arm₂₀ := u₂ :: W₂₀ ++ [w₀]
  let arm₁₀ := u₁ :: W₁₀ ++ [w₀]
  let arm₁₂ := u₁ :: W₁₂ ++ [w₂]
  let arm₀₂ := u₀ :: W₀₂ ++ [w₂]
  have same_arm_of_le : ∀ {a b : Fin q}, a ∈ cyc → b ∈ cyc → a ≠ b → le a b = true →
      (a ∈ arm₀₁ ∧ b ∈ arm₀₁) ∨ (a ∈ arm₂₁ ∧ b ∈ arm₂₁) ∨ (a ∈ arm₂₀ ∧ b ∈ arm₂₀) ∨
      (a ∈ arm₁₀ ∧ b ∈ arm₁₀) ∨ (a ∈ arm₁₂ ∧ b ∈ arm₁₂) ∨ (a ∈ arm₀₂ ∧ b ∈ arm₀₂) := by
    intro a b ha hb hab hle_ab
    have hm0 := hf₀ a b hle_ab
    have hm1 := hf₁ a b hle_ab
    have hm2 := hf₂ a b hle_ab
    -- Helper memberships in each arm:
    have mu0_01 : u₀ ∈ arm₀₁ := List.mem_cons_self
    have mw1_01 : w₁ ∈ arm₀₁ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have mW_01 : ∀ z ∈ W₀₁, z ∈ arm₀₁ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have mu2_21 : u₂ ∈ arm₂₁ := List.mem_cons_self
    have mw1_21 : w₁ ∈ arm₂₁ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have mW_21 : ∀ z ∈ W₂₁, z ∈ arm₂₁ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have mu2_20 : u₂ ∈ arm₂₀ := List.mem_cons_self
    have mw0_20 : w₀ ∈ arm₂₀ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have mW_20 : ∀ z ∈ W₂₀, z ∈ arm₂₀ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have mu1_10 : u₁ ∈ arm₁₀ := List.mem_cons_self
    have mw0_10 : w₀ ∈ arm₁₀ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have mW_10 : ∀ z ∈ W₁₀, z ∈ arm₁₀ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have mu1_12 : u₁ ∈ arm₁₂ := List.mem_cons_self
    have mw2_12 : w₂ ∈ arm₁₂ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have mW_12 : ∀ z ∈ W₁₂, z ∈ arm₁₂ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have mu0_02 : u₀ ∈ arm₀₂ := List.mem_cons_self
    have mw2_02 : w₂ ∈ arm₀₂ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have mW_02 : ∀ z ∈ W₀₂, z ∈ arm₀₂ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    -- Classify `a` and `b` by `hmem_piece`:
    -- Note that if `f₀ a = true`, then `f₀ b = true` (so `b` has `f₀ b = true`), etc.!
    rcases hmem_piece a ha with
      rfl | ha01 | rfl | ha21 | rfl | ha20 | rfl | ha10 | rfl | ha12 | rfl | ha02
    · -- a = u₀: f₀ b = true, so b ∈ {u₀, W₀₁, w₁, w₂, W₀₂}
      have hfb0 := hm0 hu₀.1
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · exact absurd rfl hab
      · exact Or.inl ⟨mu0_01, mW_01 _ hb01⟩
      · exact Or.inl ⟨mu0_01, mw1_01⟩
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).1] at hfb0; cases hfb0
      · rw [hu₂.1] at hfb0; cases hfb0
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).1] at hfb0; cases hfb0
      · rw [hw₀.1] at hfb0; cases hfb0
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).1] at hfb0; cases hfb0
      · rw [hu₁.1] at hfb0; cases hfb0
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).1] at hfb0; cases hfb0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mu0_02, mw2_02⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mu0_02, mW_02 _ hb02⟩))))
    · -- a ∈ W₀₁: f₀ b = true, and ¬(a ≤ w₂)
      have hfb0 := hm0 (hI₀₁ a (hB₀₁ a ha01).1 (hB₀₁ a ha01).2).1
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le b a).mp (hB₀₁ a ha01).1
        exact absurd (hp.antisymm b a h1 hle_ab) hne
      · exact Or.inl ⟨mW_01 _ ha01, mW_01 _ hb01⟩
      · exact Or.inl ⟨mW_01 _ ha01, mw1_01⟩
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).1] at hfb0; cases hfb0
      · rw [hu₂.1] at hfb0; cases hfb0
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).1] at hfb0; cases hfb0
      · rw [hw₀.1] at hfb0; cases hfb0
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).1] at hfb0; cases hfb0
      · rw [hu₁.1] at hfb0; cases hfb0
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).1] at hfb0; cases hfb0
      · have := hnot_le_W01_w2 a ha01; rw [hle_ab] at this; cases this
      · have hbw2 := ((PlanarIntervals.posetLt_iff le b w₂).mp (hB₀₂ b hb02).2).1
        have haw2 := hp.trans a b w₂ hle_ab hbw2
        have := hnot_le_W01_w2 a ha01; rw [haw2] at this; cases this
    · -- a = w₁: f₀ b = true ∧ f₂ b = true — ONLY w₁ on `cyc` has both!
      have hfb0 := hm0 hw₁.1
      have hfb2 := hm2 hw₁.2.2
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.2] at hfb2; cases hfb2
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.2] at hfb2; cases hfb2
      · exact absurd rfl hab
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).1] at hfb0; cases hfb0
      · rw [hu₂.1] at hfb0; cases hfb0
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).1] at hfb0; cases hfb0
      · rw [hw₀.1] at hfb0; cases hfb0
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).1] at hfb0; cases hfb0
      · rw [hu₁.1] at hfb0; cases hfb0
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).1] at hfb0; cases hfb0
      · rw [hw₂.2.2] at hfb2; cases hfb2
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.2] at hfb2; cases hfb2
    · -- a ∈ W₂₁: f₂ b = true, and ¬(a ≤ w₀)
      have hfb2 := hm2 (hI₂₁ a (hB₂₁ a ha21).1 (hB₂₁ a ha21).2).2.2
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.2] at hfb2; cases hfb2
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.2] at hfb2; cases hfb2
      · exact Or.inr (Or.inl ⟨mW_21 _ ha21, mw1_21⟩)
      · exact Or.inr (Or.inl ⟨mW_21 _ ha21, mW_21 _ hb21⟩)
      · have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le b a).mp (hB₂₁ a ha21).1
        exact absurd (hp.antisymm b a h1 hle_ab) hne
      · have hbw0 := ((PlanarIntervals.posetLt_iff le b w₀).mp (hB₂₀ b hb20).2).1
        have haw0 := hp.trans a b w₀ hle_ab hbw0
        have := hnot_le_W21_w0 a ha21; rw [haw0] at this; cases this
      · have := hnot_le_W21_w0 a ha21; rw [hle_ab] at this; cases this
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).2.2] at hfb2; cases hfb2
      · rw [hu₁.2.2] at hfb2; cases hfb2
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).2.2] at hfb2; cases hfb2
      · rw [hw₂.2.2] at hfb2; cases hfb2
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.2] at hfb2; cases hfb2
    · -- a = u₂: f₂ b = true
      have hfb2 := hm2 hu₂.2.2
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.2] at hfb2; cases hfb2
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.2] at hfb2; cases hfb2
      · exact Or.inr (Or.inl ⟨mu2_21, mw1_21⟩)
      · exact Or.inr (Or.inl ⟨mu2_21, mW_21 _ hb21⟩)
      · exact absurd rfl hab
      · exact Or.inr (Or.inr (Or.inl ⟨mu2_20, mW_20 _ hb20⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨mu2_20, mw0_20⟩))
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).2.2] at hfb2; cases hfb2
      · rw [hu₁.2.2] at hfb2; cases hfb2
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).2.2] at hfb2; cases hfb2
      · rw [hw₂.2.2] at hfb2; cases hfb2
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.2] at hfb2; cases hfb2
    · -- a ∈ W₂₀: f₂ b = true, and ¬(a ≤ w₁)
      have hfb2 := hm2 (hI₂₀ a (hB₂₀ a ha20).1 (hB₂₀ a ha20).2).2.2
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.2] at hfb2; cases hfb2
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.2] at hfb2; cases hfb2
      · have := hnot_le_W20_w1 a ha20; rw [hle_ab] at this; cases this
      · have hbw1 := ((PlanarIntervals.posetLt_iff le b w₁).mp (hB₂₁ b hb21).2).1
        have haw1 := hp.trans a b w₁ hle_ab hbw1
        have := hnot_le_W20_w1 a ha20; rw [haw1] at this; cases this
      · have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le b a).mp (hB₂₀ a ha20).1
        exact absurd (hp.antisymm b a h1 hle_ab) hne
      · exact Or.inr (Or.inr (Or.inl ⟨mW_20 _ ha20, mW_20 _ hb20⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨mW_20 _ ha20, mw0_20⟩))
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).2.2] at hfb2; cases hfb2
      · rw [hu₁.2.2] at hfb2; cases hfb2
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).2.2] at hfb2; cases hfb2
      · rw [hw₂.2.2] at hfb2; cases hfb2
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.2] at hfb2; cases hfb2
    · -- a = w₀: f₁ b = true ∧ f₂ b = true — ONLY w₀ on `cyc` has both!
      have hfb1 := hm1 hw₀.2.1
      have hfb2 := hm2 hw₀.2.2
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.1] at hfb1; cases hfb1
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.1] at hfb1; cases hfb1
      · rw [hw₁.2.1] at hfb1; cases hfb1
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).2.1] at hfb1; cases hfb1
      · rw [hu₂.2.1] at hfb1; cases hfb1
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).2.1] at hfb1; cases hfb1
      · exact absurd rfl hab
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).2.2] at hfb2; cases hfb2
      · rw [hu₁.2.2] at hfb2; cases hfb2
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).2.2] at hfb2; cases hfb2
      · rw [hw₂.2.2] at hfb2; cases hfb2
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.1] at hfb1; cases hfb1
    · -- a ∈ W₁₀: f₁ b = true, and ¬(a ≤ w₂)
      have hfb1 := hm1 (hI₁₀ a (hB₁₀ a ha10).1 (hB₁₀ a ha10).2).2.1
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.1] at hfb1; cases hfb1
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.1] at hfb1; cases hfb1
      · rw [hw₁.2.1] at hfb1; cases hfb1
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).2.1] at hfb1; cases hfb1
      · rw [hu₂.2.1] at hfb1; cases hfb1
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).2.1] at hfb1; cases hfb1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mW_10 _ ha10, mw0_10⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mW_10 _ ha10, mW_10 _ hb10⟩)))
      · have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le b a).mp (hB₁₀ a ha10).1
        exact absurd (hp.antisymm b a h1 hle_ab) hne
      · have hbw2 := ((PlanarIntervals.posetLt_iff le b w₂).mp (hB₁₂ b hb12).2).1
        have haw2 := hp.trans a b w₂ hle_ab hbw2
        have := hnot_le_W10_w2 a ha10; rw [haw2] at this; cases this
      · have := hnot_le_W10_w2 a ha10; rw [hle_ab] at this; cases this
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.1] at hfb1; cases hfb1
    · -- a = u₁: f₁ b = true
      have hfb1 := hm1 hu₁.2.1
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.1] at hfb1; cases hfb1
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.1] at hfb1; cases hfb1
      · rw [hw₁.2.1] at hfb1; cases hfb1
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).2.1] at hfb1; cases hfb1
      · rw [hu₂.2.1] at hfb1; cases hfb1
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).2.1] at hfb1; cases hfb1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mu1_10, mw0_10⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mu1_10, mW_10 _ hb10⟩)))
      · exact absurd rfl hab
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu1_12, mW_12 _ hb12⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu1_12, mw2_12⟩))))
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.1] at hfb1; cases hfb1
    · -- a ∈ W₁₂: f₁ b = true, and ¬(a ≤ w₀)
      have hfb1 := hm1 (hI₁₂ a (hB₁₂ a ha12).1 (hB₁₂ a ha12).2).2.1
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.1] at hfb1; cases hfb1
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.1] at hfb1; cases hfb1
      · rw [hw₁.2.1] at hfb1; cases hfb1
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).2.1] at hfb1; cases hfb1
      · rw [hu₂.2.1] at hfb1; cases hfb1
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).2.1] at hfb1; cases hfb1
      · have := hnot_le_W12_w0 a ha12; rw [hle_ab] at this; cases this
      · have hbw0 := ((PlanarIntervals.posetLt_iff le b w₀).mp (hB₁₀ b hb10).2).1
        have haw0 := hp.trans a b w₀ hle_ab hbw0
        have := hnot_le_W12_w0 a ha12; rw [haw0] at this; cases this
      · have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le b a).mp (hB₁₂ a ha12).1
        exact absurd (hp.antisymm b a h1 hle_ab) hne
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mW_12 _ ha12, mW_12 _ hb12⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mW_12 _ ha12, mw2_12⟩))))
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.1] at hfb1; cases hfb1
    · -- a = w₂: f₀ b = true ∧ f₁ b = true — ONLY w₂ on `cyc` has both!
      have hfb0 := hm0 hw₂.1
      have hfb1 := hm1 hw₂.2.1
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · rw [hu₀.2.1] at hfb1; cases hfb1
      · rw [(hI₀₁ b (hB₀₁ b hb01).1 (hB₀₁ b hb01).2).2.1] at hfb1; cases hfb1
      · rw [hw₁.2.1] at hfb1; cases hfb1
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).2.1] at hfb1; cases hfb1
      · rw [hu₂.1] at hfb0; cases hfb0
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).1] at hfb0; cases hfb0
      · rw [hw₀.1] at hfb0; cases hfb0
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).1] at hfb0; cases hfb0
      · rw [hu₁.1] at hfb0; cases hfb0
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).1] at hfb0; cases hfb0
      · exact absurd rfl hab
      · rw [(hI₀₂ b (hB₀₂ b hb02).1 (hB₀₂ b hb02).2).2.1] at hfb1; cases hfb1
    · -- a ∈ W₀₂: f₀ b = true, and ¬(a ≤ w₁)
      have hfb0 := hm0 (hI₀₂ a (hB₀₂ a ha02).1 (hB₀₂ a ha02).2).1
      rcases hmem_piece b hb with
        rfl | hb01 | rfl | hb21 | rfl | hb20 | rfl | hb10 | rfl | hb12 | rfl | hb02
      · have ⟨h1, hne⟩ := (PlanarIntervals.posetLt_iff le b a).mp (hB₀₂ a ha02).1
        exact absurd (hp.antisymm b a h1 hle_ab) hne
      · have hbw1 := ((PlanarIntervals.posetLt_iff le b w₁).mp (hB₀₁ b hb01).2).1
        have haw1 := hp.trans a b w₁ hle_ab hbw1
        have := hnot_le_W02_w1 a ha02; rw [haw1] at this; cases this
      · have := hnot_le_W02_w1 a ha02; rw [hle_ab] at this; cases this
      · rw [(hI₂₁ b (hB₂₁ b hb21).1 (hB₂₁ b hb21).2).1] at hfb0; cases hfb0
      · rw [hu₂.1] at hfb0; cases hfb0
      · rw [(hI₂₀ b (hB₂₀ b hb20).1 (hB₂₀ b hb20).2).1] at hfb0; cases hfb0
      · rw [hw₀.1] at hfb0; cases hfb0
      · rw [(hI₁₀ b (hB₁₀ b hb10).1 (hB₁₀ b hb10).2).1] at hfb0; cases hfb0
      · rw [hu₁.1] at hfb0; cases hfb0
      · rw [(hI₁₂ b (hB₁₂ b hb12).1 (hB₁₂ b hb12).2).1] at hfb0; cases hfb0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mW_02 _ ha02, mw2_02⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mW_02 _ ha02, mW_02 _ hb02⟩))))
  -- Deduce `CycConsecPair u₀ cyc x y`:
  have hx_mem : x ∈ cyc := List.getElem_mem hi
  have hy_mem : y ∈ cyc := List.getElem_mem hj
  have harm_xy :
      (x ∈ arm₀₁ ∧ y ∈ arm₀₁) ∨ (x ∈ arm₂₁ ∧ y ∈ arm₂₁) ∨ (x ∈ arm₂₀ ∧ y ∈ arm₂₀) ∨
      (x ∈ arm₁₀ ∧ y ∈ arm₁₀) ∨ (x ∈ arm₁₂ ∧ y ∈ arm₁₂) ∨ (x ∈ arm₀₂ ∧ y ∈ arm₀₂) := by
    rcases Bool.or_eq_true_iff.mp hcomp_xy with hlt_xy | hlt_yx
    · exact same_arm_of_le hx_mem hy_mem hxy_ne ((PlanarIntervals.posetLt_iff le x y).mp hlt_xy).1
    · rcases same_arm_of_le hy_mem hx_mem hxy_ne.symm ((PlanarIntervals.posetLt_iff le y x).mp hlt_yx).1 with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
  have hcp : PlanarIntervals.CycConsecPair u₀ cyc x y := by
    -- Helper: `cyc` embeds each contiguous arm as a sublist (`A ++ arm ++ B`) or wrap-around!
    rcases harm_xy with ⟨hx01, hy01⟩ | ⟨hx21, hy21⟩ | ⟨hx20, hy20⟩ | ⟨hx10, hy10⟩ | ⟨hx12, hy12⟩ | ⟨hx02, hy02⟩
    · have hlin := hlin₀₁ x hx01 y hy01 hdij
      have hsplit : cyc = arm₀₁ ++ (W₂₁.reverse ++ u₂ :: W₂₀ ++ w₀ :: W₁₀.reverse ++ u₁ :: W₁₂ ++ w₂ :: W₀₂.reverse) := by
        dsimp only [cyc, rest, seg₄, seg₃, seg₂, seg₁, arm₀₁]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hsplit]
      exact PlanarIntervals.cycConsecPair_of_linearConsec u₀ _ x y
        (PlanarIntervals.linearConsec_append_right arm₀₁ _ x y hlin)
    · have hlin_rev : PlanarIntervals.LinearConsec (w₁ :: W₂₁.reverse ++ [u₂]) x y := by
        have hrev_eq : (u₂ :: W₂₁ ++ [w₁]).reverse = w₁ :: W₂₁.reverse ++ [u₂] := by
          simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
            List.cons_append, List.nil_append, List.append_assoc]
        rw [← hrev_eq]
        exact PlanarIntervals.linearConsec_reverse _ x y (hlin₂₁ x hx21 y hy21 hdij)
      have hsplit : cyc = (u₀ :: W₀₁) ++ (w₁ :: W₂₁.reverse ++ [u₂]) ++ (W₂₀ ++ w₀ :: W₁₀.reverse ++ u₁ :: W₁₂ ++ w₂ :: W₀₂.reverse) := by
        dsimp only [cyc, rest, seg₄, seg₃, seg₂, seg₁]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hsplit]
      exact PlanarIntervals.cycConsecPair_of_linearConsec u₀ _ x y
        (PlanarIntervals.linearConsec_append_right _ _ x y
          (PlanarIntervals.linearConsec_append_left (u₀ :: W₀₁) _ x y hlin_rev))
    · have hlin := hlin₂₀ x hx20 y hy20 hdij
      have hsplit : cyc = (u₀ :: W₀₁ ++ w₁ :: W₂₁.reverse) ++ arm₂₀ ++ (W₁₀.reverse ++ u₁ :: W₁₂ ++ w₂ :: W₀₂.reverse) := by
        dsimp only [cyc, rest, seg₄, seg₃, seg₂, seg₁, arm₂₀]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hsplit]
      exact PlanarIntervals.cycConsecPair_of_linearConsec u₀ _ x y
        (PlanarIntervals.linearConsec_append_right _ _ x y
          (PlanarIntervals.linearConsec_append_left _ arm₂₀ x y hlin))
    · have hlin_rev : PlanarIntervals.LinearConsec (w₀ :: W₁₀.reverse ++ [u₁]) x y := by
        have hrev_eq : (u₁ :: W₁₀ ++ [w₀]).reverse = w₀ :: W₁₀.reverse ++ [u₁] := by
          simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
            List.cons_append, List.nil_append, List.append_assoc]
        rw [← hrev_eq]
        exact PlanarIntervals.linearConsec_reverse _ x y (hlin₁₀ x hx10 y hy10 hdij)
      have hsplit : cyc = (u₀ :: W₀₁ ++ w₁ :: W₂₁.reverse ++ u₂ :: W₂₀) ++ (w₀ :: W₁₀.reverse ++ [u₁]) ++ (W₁₂ ++ w₂ :: W₀₂.reverse) := by
        dsimp only [cyc, rest, seg₄, seg₃, seg₂, seg₁]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hsplit]
      exact PlanarIntervals.cycConsecPair_of_linearConsec u₀ _ x y
        (PlanarIntervals.linearConsec_append_right _ _ x y
          (PlanarIntervals.linearConsec_append_left _ _ x y hlin_rev))
    · have hlin := hlin₁₂ x hx12 y hy12 hdij
      have hsplit : cyc = (u₀ :: W₀₁ ++ w₁ :: W₂₁.reverse ++ u₂ :: W₂₀ ++ w₀ :: W₁₀.reverse) ++ arm₁₂ ++ W₀₂.reverse := by
        dsimp only [cyc, rest, seg₄, seg₃, seg₂, seg₁, arm₁₂]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hsplit]
      exact PlanarIntervals.cycConsecPair_of_linearConsec u₀ _ x y
        (PlanarIntervals.linearConsec_append_right _ _ x y
          (PlanarIntervals.linearConsec_append_left _ arm₁₂ x y hlin))
    · have hlin_rev : PlanarIntervals.LinearConsec (w₂ :: W₀₂.reverse ++ [u₀]) x y := by
        have hrev_eq : (u₀ :: W₀₂ ++ [w₂]).reverse = w₂ :: W₀₂.reverse ++ [u₀] := by
          simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
            List.cons_append, List.nil_append, List.append_assoc]
        rw [← hrev_eq]
        exact PlanarIntervals.linearConsec_reverse _ x y (hlin₀₂ x hx02 y hy02 hdij)
      have hsplit : cyc = (u₀ :: seg₄) ++ w₂ :: W₀₂.reverse := by
        dsimp only [cyc, rest, List.cons_append]
      rw [hsplit]
      exact PlanarIntervals.cycConsecPair_wrap_tail u₀ (u₀ :: seg₄) w₂ W₀₂.reverse x y hlin_rev
  exact PlanarIntervals.not_nonConsec_of_cycConsecPair hnd_cyc hi hj hnc hcp

/-- Undirected subposet cover graph on active subset `S : Fin q → Bool`. -/
def subCover {q : Nat} (le : Fin q → Fin q → Bool) (S : Fin q → Bool) (u v : Fin q) : Bool :=
  PlanarIntervals.subDirCover le S u v || PlanarIntervals.subDirCover le S v u

private theorem subDirCover_iff_local {q : Nat} (le : Fin q → Fin q → Bool)
    (S : Fin q → Bool) (x y : Fin q) :
    PlanarIntervals.subDirCover le S x y = true ↔
      S x = true ∧ S y = true ∧ PlanarIntervals.posetLt le x y = true ∧
      ∀ z : Fin q, S z = true →
        ¬ (PlanarIntervals.posetLt le x z = true ∧ PlanarIntervals.posetLt le z y = true) := by
  simp only [PlanarIntervals.subDirCover, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  refine ⟨fun ⟨⟨⟨hx, hy⟩, hlt⟩, hall⟩ => ⟨hx, hy, hlt, fun z hz ⟨h1, h2⟩ =>
      hall z (PlanarIntervals.mem_finList z) ⟨⟨hz, h1⟩, h2⟩⟩,
    fun ⟨hx, hy, hlt, hall⟩ => ⟨⟨⟨hx, hy⟩, hlt⟩, fun z _ ⟨⟨hz, h1⟩, h2⟩ => hall z hz ⟨h1, h2⟩⟩⟩

theorem subCover_symm {q : Nat} (le : Fin q → Fin q → Bool) (S : Fin q → Bool) (u v : Fin q) :
    subCover le S u v = subCover le S v u :=
  Bool.or_comm _ _

theorem subCover_mono {q : Nat} {le : Fin q → Fin q → Bool} {S S' : Fin q → Bool}
    (hsub : ∀ z, S' z = true → S z = true) {u v : Fin q}
    (hu : S' u = true) (hv : S' v = true)
    (hcov : subCover le S u v = true) :
    subCover le S' u v = true := by
  unfold subCover at hcov ⊢
  rcases Bool.or_eq_true_iff.mp hcov with h1 | h2
  · obtain ⟨_, _, hlt, hno⟩ := (subDirCover_iff_local le S u v).mp h1
    exact Bool.or_eq_true_iff.mpr (Or.inl
      ((subDirCover_iff_local le S' u v).mpr ⟨hu, hv, hlt, fun z hz => hno z (hsub z hz)⟩))
  · obtain ⟨_, _, hlt, hno⟩ := (subDirCover_iff_local le S v u).mp h2
    exact Bool.or_eq_true_iff.mpr (Or.inr
      ((subDirCover_iff_local le S' v u).mpr ⟨hv, hu, hlt, fun z hz => hno z (hsub z hz)⟩))

theorem posetCover_imp_subCover {q : Nat} {le : Fin q → Fin q → Bool} {S : Fin q → Bool}
    {u v : Fin q} (hu : S u = true) (hv : S v = true)
    (hcov : PlanarIntervals.posetCover le u v = true) :
    subCover le S u v = true := by
  unfold PlanarIntervals.posetCover at hcov
  unfold subCover
  rcases Bool.or_eq_true_iff.mp hcov with h1 | h2
  · obtain ⟨hlt, hno⟩ := (PlanarIntervals.posetDirCover_iff le u v).mp h1
    exact Bool.or_eq_true_iff.mpr (Or.inl
      ((subDirCover_iff_local le S u v).mpr ⟨hu, hv, hlt, fun z _ => hno z⟩))
  · obtain ⟨hlt, hno⟩ := (PlanarIntervals.posetDirCover_iff le v u).mp h2
    exact Bool.or_eq_true_iff.mpr (Or.inr
      ((subDirCover_iff_local le S v u).mpr ⟨hv, hu, hlt, fun z _ => hno z⟩))

/-- Coordinate-minimality predicate on active subset `S`: `u ∈ S` and every `w ∈ S` with
    `f u ≤ f w` satisfies `le u w = true`. -/
def isCoordMin {q : Nat} (le : Fin q → Fin q → Bool) (S : Fin q → Bool)
    (f : Fin q → Nat) (u : Fin q) : Bool :=
  S u && (PlanarIntervals.finList q).all (fun w => !(S w) || !(decide (f u ≤ f w)) || le u w)

theorem isCoordMin_iff {q : Nat} (le : Fin q → Fin q → Bool) (S : Fin q → Bool)
    (f : Fin q → Nat) (u : Fin q) :
    isCoordMin le S f u = true ↔
      S u = true ∧ ∀ w : Fin q, S w = true → f u ≤ f w → le u w = true := by
  unfold isCoordMin
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hu, hall⟩
    refine ⟨hu, fun w hw hle => ?_⟩
    have h := hall w (PlanarIntervals.mem_finList w)
    rw [hw, decide_eq_true hle] at h
    simpa using h
  · rintro ⟨hu, hall⟩
    refine ⟨hu, fun w _ => ?_⟩
    cases hSw : S w
    · simp
    · by_cases hle : f u ≤ f w
      · rw [decide_eq_true hle, hall w hSw hle]
        simp
      · rw [decide_eq_false hle]
        simp

theorem isCoordMin_mono {q : Nat} {le : Fin q → Fin q → Bool} {S S' : Fin q → Bool}
    (hsub : ∀ z, S' z = true → S z = true) {f : Fin q → Nat} {u : Fin q}
    (hu : S' u = true) (hmin : isCoordMin le S f u = true) :
    isCoordMin le S' f u = true := by
  obtain ⟨_, hall⟩ := (isCoordMin_iff le S f u).mp hmin
  exact (isCoordMin_iff le S' f u).mpr ⟨hu, fun w hw hle => hall w (hsub w hw) hle⟩

theorem isCoordMin_comp {q : Nat} {le : Fin q → Fin q → Bool} {S : Fin q → Bool}
    {f : Fin q → Nat} {u v : Fin q}
    (hu : isCoordMin le S f u = true) (hv : isCoordMin le S f v = true) (hne : u ≠ v) :
    PlanarIntervals.posetComp le u v = true := by
  obtain ⟨huS, hall_u⟩ := (isCoordMin_iff le S f u).mp hu
  obtain ⟨hvS, hall_v⟩ := (isCoordMin_iff le S f v).mp hv
  unfold PlanarIntervals.posetComp
  by_cases hle : f u ≤ f v
  · have huv : PlanarIntervals.posetLt le u v = true :=
      (PlanarIntervals.posetLt_iff le u v).mpr ⟨hall_u v hvS hle, hne⟩
    exact Bool.or_eq_true_iff.mpr (Or.inl huv)
  · have hle' : f v ≤ f u := by omega
    have hvu : PlanarIntervals.posetLt le v u = true :=
      (PlanarIntervals.posetLt_iff le v u).mpr ⟨hall_v u huS hle', hne.symm⟩
    exact Bool.or_eq_true_iff.mpr (Or.inr hvu)

/-- Coordinate-minimal envelope graph on `S`: union of `subCover le S` and the `d` cliques of
    `f c`-coordinate-minimal elements on `S`. -/
def coordMinEnv {q d : Nat} (le : Fin q → Fin q → Bool) (f : Fin d → Fin q → Nat)
    (S : Fin q → Bool) (u v : Fin q) : Bool :=
  (S u && S v && decide (u ≠ v)) &&
    (subCover le S u v ||
     (PlanarIntervals.finList d).any (fun c => isCoordMin le S (f c) u && isCoordMin le S (f c) v))

theorem coordMinEnv_iff {q d : Nat} (le : Fin q → Fin q → Bool) (f : Fin d → Fin q → Nat)
    (S : Fin q → Bool) (u v : Fin q) :
    coordMinEnv le f S u v = true ↔
      S u = true ∧ S v = true ∧ u ≠ v ∧
      (subCover le S u v = true ∨
       ∃ c : Fin d, isCoordMin le S (f c) u = true ∧ isCoordMin le S (f c) v = true) := by
  unfold coordMinEnv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨hu, hv⟩, hne⟩, hcov | ⟨c, _, hc⟩⟩
    · exact ⟨hu, hv, hne, Or.inl hcov⟩
    · exact ⟨hu, hv, hne, Or.inr ⟨c, hc⟩⟩
  · rintro ⟨hu, hv, hne, hcov | ⟨c, hc⟩⟩
    · exact ⟨⟨⟨hu, hv⟩, hne⟩, Or.inl hcov⟩
    · exact ⟨⟨⟨hu, hv⟩, hne⟩, Or.inr ⟨c, PlanarIntervals.mem_finList c, hc⟩⟩

theorem coordMinEnv_symm {q d : Nat} (le : Fin q → Fin q → Bool) (f : Fin d → Fin q → Nat)
    (S : Fin q → Bool) (u v : Fin q) :
    coordMinEnv le f S u v = coordMinEnv le f S v u := by
  apply Bool.eq_iff_iff.mpr
  rw [coordMinEnv_iff, coordMinEnv_iff]
  constructor
  · rintro ⟨hu, hv, hne, hcov | ⟨c, hcu, hcv⟩⟩
    · exact ⟨hv, hu, hne.symm, Or.inl (by rw [subCover_symm]; exact hcov)⟩
    · exact ⟨hv, hu, hne.symm, Or.inr ⟨c, hcv, hcu⟩⟩
  · rintro ⟨hv, hu, hne, hcov | ⟨c, hcv, hcu⟩⟩
    · exact ⟨hu, hv, hne.symm, Or.inl (by rw [subCover_symm]; exact hcov)⟩
    · exact ⟨hu, hv, hne.symm, Or.inr ⟨c, hcu, hcv⟩⟩

theorem coordMinEnv_mono {q d : Nat} {le : Fin q → Fin q → Bool} {f : Fin d → Fin q → Nat}
    {S S' : Fin q → Bool} (hsub : ∀ z, S' z = true → S z = true) {u v : Fin q}
    (hu : S' u = true) (hv : S' v = true)
    (henv : coordMinEnv le f S u v = true) :
    coordMinEnv le f S' u v = true := by
  obtain ⟨_, _, hne, hcov | ⟨c, hcu, hcv⟩⟩ := (coordMinEnv_iff le f S u v).mp henv
  · exact (coordMinEnv_iff le f S' u v).mpr ⟨hu, hv, hne, Or.inl (subCover_mono hsub hu hv hcov)⟩
  · exact (coordMinEnv_iff le f S' u v).mpr
      ⟨hu, hv, hne, Or.inr ⟨c, isCoordMin_mono hsub hu hcu, isCoordMin_mono hsub hv hcv⟩⟩

/-- **Universal Snoc Reduction for `coordMinEnv` (`hasPEOSandwichOn_snoc_coordMin`)**:
    Removing an active element `b ∈ S` that is comparable to every other element of `S` reduces
    `HasPEOSandwichOn S (coordMinEnv le f S) (posetComp le)` to `S \ {b}`. -/
theorem hasPEOSandwichOn_snoc_coordMin {q d : Nat} {le : Fin q → Fin q → Bool}
    {f : Fin d → Fin q → Nat} {S : Fin q → Bool} {b : Fin q}
    (hb : S b = true)
    (huniv : ∀ w : Fin q, S w = true → w ≠ b → PlanarIntervals.posetComp le b w = true)
    (hsub : HasPEOSandwichOn (fun v => S v && decide (v ≠ b))
      (coordMinEnv le f (fun v => S v && decide (v ≠ b))) (PlanarIntervals.posetComp le)) :
    HasPEOSandwichOn S (coordMinEnv le f S) (PlanarIntervals.posetComp le) := by
  let S' : Fin q → Bool := fun v => S v && decide (v ≠ b)
  have hS'_sub : ∀ z, S' z = true → S z = true := fun z hz => (Bool.and_eq_true_iff.mp hz).1
  refine hasPEOSandwichOn_snoc_universal hb (PlanarIntervals.posetComp_symm le) huniv ?_
  exact hasPEOSandwichOn_mono
    (fun u v hu hv _ henv => coordMinEnv_mono hS'_sub hu hv henv) hsub

/-- **Coordinate-Minimal Simplicial Cons Reduction (`hasPEOSandwichOn_cons_coordMin`)**:
    Suppose `f : Fin d → Fin q → Nat` is coordinatewise monotone (`le u v → f c u ≤ f c v`),
    `x ∈ S` is `f c₁`-minimal on `S` and NOT `f c`-minimal on `S` for any `c ≠ c₁`, every
    `u ∈ S` strictly below `x` is also `f c₁`-minimal on `S`, and the strict upper set
    `{u ∈ S : x < u}` has a minimum `M ∈ S`. Then `x` is simplicial in `coordMinEnv le f S` and
    eliminating `x` reduces `HasPEOSandwichOn S (coordMinEnv le f S) (posetComp le)` to `S \ {x}`. -/
theorem hasPEOSandwichOn_cons_coordMin {q d : Nat} {le : Fin q → Fin q → Bool}
    (_hp : PlanarIntervals.IsPoset le) {f : Fin d → Fin q → Nat}
    {S : Fin q → Bool} {x M : Fin q} {c₁ : Fin d}
    (hf_mono : ∀ (c : Fin d) (u v : Fin q), le u v = true → f c u ≤ f c v)
    (hxS : S x = true) (hMS : S M = true)
    (hxM : PlanarIntervals.posetLt le x M = true)
    (hmin_x : isCoordMin le S (f c₁) x = true)
    (hnot_other : ∀ c : Fin d, c ≠ c₁ → isCoordMin le S (f c) x = false)
    (hbelow_x : ∀ u : Fin q, S u = true → PlanarIntervals.posetLt le u x = true →
      isCoordMin le S (f c₁) u = true)
    (habove_M : ∀ u : Fin q, S u = true → PlanarIntervals.posetLt le x u = true → le M u = true)
    (hsub : HasPEOSandwichOn (fun v => S v && decide (v ≠ x))
      (coordMinEnv le f (fun v => S v && decide (v ≠ x))) (PlanarIntervals.posetComp le)) :
    HasPEOSandwichOn S (coordMinEnv le f S) (PlanarIntervals.posetComp le) := by
  let S' : Fin q → Bool := fun v => S v && decide (v ≠ x)
  let K : Fin q → Bool := fun u => S' u && coordMinEnv le f S x u
  have hS'_sub : ∀ z, S' z = true → S z = true := fun z hz => (Bool.and_eq_true_iff.mp hz).1
  obtain ⟨hxM_le, hx_ne_M⟩ := (PlanarIntervals.posetLt_iff le x M).mp hxM
  have hM_S' : S' M = true := Bool.and_eq_true_iff.mpr ⟨hMS, decide_eq_true hx_ne_M.symm⟩
  -- Key closure step: M becomes f c₁-minimal on S' = S \ {x}!
  have hM_min : isCoordMin le S' (f c₁) M = true := by
    refine (isCoordMin_iff le S' (f c₁) M).mpr ⟨hM_S', fun w hwS' hle_Mw => ?_⟩
    have hwS : S w = true := (Bool.and_eq_true_iff.mp hwS').1
    have hw_ne_x : w ≠ x := of_decide_eq_true (Bool.and_eq_true_iff.mp hwS').2
    have hfxM : f c₁ x ≤ f c₁ M := hf_mono c₁ x M hxM_le
    have hxw_le : le x w = true :=
      ((isCoordMin_iff le S (f c₁) x).mp hmin_x).2 w hwS (Nat.le_trans hfxM hle_Mw)
    have hxw_lt : PlanarIntervals.posetLt le x w = true :=
      (PlanarIntervals.posetLt_iff le x w).mpr ⟨hxw_le, hw_ne_x.symm⟩
    exact habove_M w hwS hxw_lt
  have hK_props : ∀ u : Fin q, K u = true →
      PlanarIntervals.posetComp le x u = true ∧ isCoordMin le S' (f c₁) u = true := by
    intro u hKu
    obtain ⟨huS', henv⟩ := Bool.and_eq_true_iff.mp hKu
    obtain ⟨huS, hu_ne_x_b⟩ := Bool.and_eq_true_iff.mp huS'
    have hu_ne_x : u ≠ x := of_decide_eq_true hu_ne_x_b
    obtain ⟨_, _, _, hcov | ⟨c, hcx, hcu⟩⟩ := (coordMinEnv_iff le f S x u).mp henv
    · unfold subCover at hcov
      rcases Bool.or_eq_true_iff.mp hcov with hxu | hux
      · obtain ⟨_, _, hlt_xu, hno⟩ := (subDirCover_iff_local le S x u).mp hxu
        have hcomp : PlanarIntervals.posetComp le x u = true :=
          Bool.or_eq_true_iff.mpr (Or.inl hlt_xu)
        have hMu_le : le M u = true := habove_M u huS hlt_xu
        have hu_eq_M : u = M := by
          apply Classical.byContradiction
          intro hne_uM
          have hMu_lt : PlanarIntervals.posetLt le M u = true :=
            (PlanarIntervals.posetLt_iff le M u).mpr ⟨hMu_le, Ne.symm hne_uM⟩
          exact hno M hMS ⟨hxM, hMu_lt⟩
        exact ⟨hcomp, hu_eq_M ▸ hM_min⟩
      · obtain ⟨_, _, hlt_ux, _⟩ := (subDirCover_iff_local le S u x).mp hux
        have hcomp : PlanarIntervals.posetComp le x u = true :=
          Bool.or_eq_true_iff.mpr (Or.inr hlt_ux)
        exact ⟨hcomp, isCoordMin_mono hS'_sub huS' (hbelow_x u huS hlt_ux)⟩
    · have hc_eq : c = c₁ := by
        apply Classical.byContradiction
        intro hc_ne
        rw [hnot_other c hc_ne] at hcx
        cases hcx
      subst hc_eq
      exact ⟨isCoordMin_comp hmin_x hcu hu_ne_x.symm,
             isCoordMin_mono hS'_sub huS' hcu⟩
  refine hasPEOSandwichOn_cons_simplicial hxS
    (coordMinEnv_symm le f S) (PlanarIntervals.posetComp_symm le)
    (fun u hKu => by
      have huS' := (Bool.and_eq_true_iff.mp hKu).1
      exact ⟨(Bool.and_eq_true_iff.mp huS').1, of_decide_eq_true (Bool.and_eq_true_iff.mp huS').2⟩)
    (fun u huS hu_ne henv => Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨huS, decide_eq_true hu_ne⟩, henv⟩)
    (fun u hKu => (hK_props u hKu).1) ?_
  refine hasPEOSandwichOn_mono ?_ hsub
  intro u w huS' hwS' hne hor
  rcases Bool.or_eq_true_iff.mp hor with henv | hclq
  · exact coordMinEnv_mono hS'_sub huS' hwS' henv
  · unfold subsetClique at hclq
    have h12 := (Bool.and_eq_true_iff.mp hclq).1
    obtain ⟨hKu, hKw⟩ := Bool.and_eq_true_iff.mp h12
    exact (coordMinEnv_iff le f S' u w).mpr
      ⟨huS', hwS', hne, Or.inr ⟨c₁, (hK_props u hKu).2, (hK_props w hKw).2⟩⟩

end PosetSandwichEngine

/-! ## Section 4: Complete `≤ 3`-Leaf / Subdivided-Claw Tree-Convex Chain-Bag Dichotomy

For any matrix `A` row-tree-convex (or column-tree-convex) on a host tree `t` with
`leafCount t ≤ 3`, we establish the complete structural equivalence:
`MatrixChainBags A ↔ HasChordalSandwich(L(A)) ↔ ChordalBipartite A ↔ ¬ ∃ r c, BipartiteHole A 3 r c`,
closing the exact leaf-count frontier between `leafCount t ≤ 2` (unconditionally `w(A) = 1`) and
`leafCount t ≥ 4` (where `gammaFreeWitness6` is bitree-convex and `Γ`-free yet `w(A) > 1`). -/

section ThreeLeafDichotomy

private abbrev arm0 : Fin 3 := ⟨0, by decide⟩
private abbrev arm1 : Fin 3 := ⟨1, by decide⟩
private abbrev arm2 : Fin 3 := ⟨2, by decide⟩

private def maxNatList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => Nat.max (f x) (maxNatList f xs)

private theorem le_maxNatList {α : Type} (f : α → Nat) :
    ∀ (l : List α) (x : α), x ∈ l → f x ≤ maxNatList f l
  | [], _, hm => nomatch hm
  | a :: as, x, hm => by
    dsimp only [maxNatList]
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxNatList f as x hrest) (Nat.le_max_right _ _)

private theorem maxNatList_le_of_all {α : Type} (f : α → Nat) (M : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ M) → maxNatList f l ≤ M
  | [], _ => Nat.zero_le M
  | a :: as, hall => by
    dsimp only [maxNatList]
    exact Nat.max_le.mpr ⟨hall a List.mem_cons_self,
      maxNatList_le_of_all f M as (fun x hx => hall x (List.mem_cons_of_mem _ hx))⟩

private theorem exists_mem_eq_maxNatList {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, f x = maxNatList f l
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self, (Nat.max_zero (f a)).symm⟩
  | a :: b :: bs, _ => by
    obtain ⟨m, hm, heq⟩ := exists_mem_eq_maxNatList f (List.cons_ne_nil b bs)
    change ∃ x ∈ a :: b :: bs, f x = Nat.max (f a) (maxNatList f (b :: bs))
    by_cases hge : maxNatList f (b :: bs) ≤ f a
    · exact ⟨a, List.mem_cons_self, (Nat.max_eq_left hge).symm⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm,
        heq.trans (Nat.max_eq_right (Nat.le_of_not_le hge)).symm⟩

private theorem exists_mem_eq_minNatList {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, f x = minNatList f l
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self, rfl⟩
  | a :: b :: bs, _ => by
    obtain ⟨m, hm, heq⟩ := exists_mem_eq_minNatList f (List.cons_ne_nil b bs)
    change ∃ x ∈ a :: b :: bs, f x = Nat.min (f a) (minNatList f (b :: bs))
    by_cases hle : f a ≤ minNatList f (b :: bs)
    · exact ⟨a, List.mem_cons_self, (Nat.min_eq_left hle).symm⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm,
        heq.trans (Nat.min_eq_right (Nat.le_of_not_le hle)).symm⟩

/-- Maximum distance from `D.hub` reached by subset `U` along the `k`-th arm (`0` if disjoint). -/
def setArmMaxDist {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) (U : Fin n → Bool) : Nat :=
  maxNatList (fun y => treeDist t y D.hub)
    ((PlanarIntervals.finList n).filter (fun y => decide (onArm D k y) && U y))

/-- Minimum distance from `D.hub` over all vertices in `U` (`0` if `U` is empty). -/
def setMinDist {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (U : Fin n → Bool) : Nat :=
  minNatList (fun y => treeDist t y D.hub) ((PlanarIntervals.finList n).filter U)

theorem le_setArmMaxDist {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) (U : Fin n → Bool) {y : Fin n}
    (hy_arm : onArm D k y) (hyU : U y = true) :
    treeDist t y D.hub ≤ setArmMaxDist D k U := by
  unfold setArmMaxDist
  refine le_maxNatList (fun z => treeDist t z D.hub) _ y ?_
  exact List.mem_filter.mpr ⟨PlanarIntervals.mem_finList y,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true hy_arm, hyU⟩⟩

theorem setArmMaxDist_le_leaf {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) (U : Fin n → Bool) :
    setArmMaxDist D k U ≤ treeDist t (D.leaf k) D.hub := by
  unfold setArmMaxDist
  refine maxNatList_le_of_all _ _ _ (fun y hy => ?_)
  have hy_arm : onArm D k y :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2).1
  unfold onArm at hy_arm
  omega

theorem setArmMaxDist_mono {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    (k : Fin 3) {U V : Fin n → Bool} (hsub : PlanarIntervals.BoolSub U V) :
    setArmMaxDist D k U ≤ setArmMaxDist D k V := by
  unfold setArmMaxDist
  refine maxNatList_le_of_all _ _ _ (fun y hy => ?_)
  obtain ⟨hy_arm_b, hyU⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2
  exact le_setArmMaxDist D k V (of_decide_eq_true hy_arm_b) (hsub y hyU)

/-- **Hub-Centered Subtree Coordinate Lemma (`hub_convex_mem_iff`)**:
    Any tree-convex set `U` containing `D.hub` intersects arm `k` in the closed ball
    `{y ∈ Arm(k) : dist(y, hub) ≤ setArmMaxDist D k U}`. -/
theorem hub_convex_mem_iff {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    {U : Fin n → Bool} (hconv : IsTreeConvexSet t U) (hhub : U D.hub = true)
    (k : Fin 3) {y : Fin n} (hy_arm : onArm D k y) :
    U y = true ↔ treeDist t y D.hub ≤ setArmMaxDist D k U := by
  constructor
  · exact le_setArmMaxDist D k U hy_arm
  · intro hle
    let pts := (PlanarIntervals.finList n).filter (fun z => decide (onArm D k z) && U z)
    have hpts_ne : pts ≠ [] := by
      intro hemp
      have hm : D.hub ∈ pts := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList D.hub,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (onArm_hub D k), hhub⟩⟩
      rw [hemp] at hm; nomatch hm
    obtain ⟨z, hz_mem, hz_eq⟩ := exists_mem_eq_maxNatList (fun w => treeDist t w D.hub) hpts_ne
    obtain ⟨hz_arm_b, hzU⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hz_mem).2
    have hz_arm : onArm D k z := of_decide_eq_true hz_arm_b
    have hdist_yz : treeDist t y D.hub ≤ treeDist t z D.hub := by
      unfold setArmMaxDist at hle
      dsimp only [pts] at hz_eq
      omega
    have hbet := (same_arm_between D hy_arm hz_arm hdist_yz).1
    exact ((isTreeConvexSet_iff_pathConvex t U).mp hconv) z D.hub y hzU hhub hbet

theorem hub_convex_sub_iff {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    {U V : Fin n → Bool} (hU : IsTreeConvexSet t U) (hV : IsTreeConvexSet t V)
    (hhubU : U D.hub = true) (hhubV : V D.hub = true) :
    PlanarIntervals.BoolSub U V ↔ ∀ k : Fin 3, setArmMaxDist D k U ≤ setArmMaxDist D k V := by
  constructor
  · intro hsub k
    exact setArmMaxDist_mono D k hsub
  · intro hall x hxU
    obtain ⟨k, hxk⟩ := D.arm_cover x
    have hleU := (hub_convex_mem_iff D hU hhubU k hxk).mp hxU
    exact (hub_convex_mem_iff D hV hhubV k hxk).mpr (Nat.le_trans hleU (hall k))

theorem hub_convex_rowAnd_armMaxDist {n : Nat} {t : NPCompleteness.FinRootedTree n}
    (D : ThreeLeafDecomp t) {U V : Fin n → Bool}
    (hU : IsTreeConvexSet t U) (hV : IsTreeConvexSet t V)
    (hhubU : U D.hub = true) (hhubV : V D.hub = true) (k : Fin 3) :
    setArmMaxDist D k (PlanarIntervals.rowAnd U V) =
      Nat.min (setArmMaxDist D k U) (setArmMaxDist D k V) := by
  let m := Nat.min (setArmMaxDist D k U) (setArmMaxDist D k V)
  have hle : setArmMaxDist D k (PlanarIntervals.rowAnd U V) ≤ m :=
    Nat.le_min.mpr
      ⟨setArmMaxDist_mono D k (fun x hx => (Bool.and_eq_true_iff.mp hx).1),
       setArmMaxDist_mono D k (fun x hx => (Bool.and_eq_true_iff.mp hx).2)⟩
  have hm_leaf : m ≤ treeDist t (D.leaf k) D.hub :=
    Nat.le_trans (Nat.min_le_left _ _) (setArmMaxDist_le_leaf D k U)
  obtain ⟨z, hz_arm, hz_dist⟩ := exists_onArm_at_dist D k hm_leaf
  have hzU : U z = true :=
    (hub_convex_mem_iff D hU hhubU k hz_arm).mpr (by rw [hz_dist]; exact Nat.min_le_left _ _)
  have hzV : V z = true :=
    (hub_convex_mem_iff D hV hhubV k hz_arm).mpr (by rw [hz_dist]; exact Nat.min_le_right _ _)
  have hge : m ≤ setArmMaxDist D k (PlanarIntervals.rowAnd U V) := by
    rw [← hz_dist]
    exact le_setArmMaxDist D k (PlanarIntervals.rowAnd U V) hz_arm
      (Bool.and_eq_true_iff.mpr ⟨hzU, hzV⟩)
  exact Nat.le_antisymm hle hge

/-- **Open-Arm Subtree Interval Lemma (`openArm_convex_spec`)**:
    Any nonempty tree-convex set `U` with `U D.hub = false` lies strictly inside a unique arm `k`
    as the closed distance interval `[setMinDist D U, setArmMaxDist D k U]`. -/
theorem openArm_convex_spec {n : Nat} {t : NPCompleteness.FinRootedTree n} (D : ThreeLeafDecomp t)
    {U : Fin n → Bool} (hconv : IsTreeConvexSet t U) (hhub : U D.hub = false)
    (hne : ∃ x₀ : Fin n, U x₀ = true) :
    ∃ k : Fin 3,
      1 ≤ setMinDist D U ∧
      setMinDist D U ≤ setArmMaxDist D k U ∧
      (∀ c : Fin 3, c ≠ k → setArmMaxDist D c U = 0) ∧
      (∀ y : Fin n, U y = true ↔
        onArm D k y ∧ setMinDist D U ≤ treeDist t y D.hub ∧
        treeDist t y D.hub ≤ setArmMaxDist D k U) := by
  obtain ⟨x₀, hx₀U⟩ := hne
  obtain ⟨k, hx₀_arm⟩ := D.arm_cover x₀
  have hpath := (isTreeConvexSet_iff_pathConvex t U).mp hconv
  have hall_arm : ∀ y : Fin n, U y = true → onArm D k y ∧ 1 ≤ treeDist t y D.hub := by
    intro y hyU
    have hy_ne_hub : y ≠ D.hub := fun h => by subst h; rw [hyU] at hhub; cases hhub
    have hpos : 1 ≤ treeDist t y D.hub := by
      have hne0 : treeDist t y D.hub ≠ 0 := fun h0 => hy_ne_hub ((treeDist_eq_zero_iff t y D.hub).mp h0)
      omega
    obtain ⟨l, hy_arm_l⟩ := D.arm_cover y
    by_cases hkl : k = l
    · exact ⟨hkl ▸ hy_arm_l, hpos⟩
    · exfalso
      have hcross := cross_arm_dist D hkl hx₀_arm hy_arm_l
      have hhub_in := hpath x₀ y D.hub hx₀U hyU hcross
      rw [hhub_in] at hhub; cases hhub
  let ptsU := (PlanarIntervals.finList n).filter U
  have hptsU_ne : ptsU ≠ [] := by
    intro hemp
    have hm : x₀ ∈ ptsU := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x₀, hx₀U⟩
    rw [hemp] at hm; nomatch hm
  obtain ⟨y_min, hy_min_mem, hy_min_eq⟩ :=
    exists_mem_eq_minNatList (fun y => treeDist t y D.hub) hptsU_ne
  have hy_min_U : U y_min = true := (List.mem_filter.mp hy_min_mem).2
  obtain ⟨hy_min_arm, hy_min_pos⟩ := hall_arm y_min hy_min_U
  let ptsK := (PlanarIntervals.finList n).filter (fun y => decide (onArm D k y) && U y)
  have hptsK_ne : ptsK ≠ [] := by
    intro hemp
    have hm : x₀ ∈ ptsK := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x₀,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hx₀_arm, hx₀U⟩⟩
    rw [hemp] at hm; nomatch hm
  obtain ⟨y_max, hy_max_mem, hy_max_eq⟩ :=
    exists_mem_eq_maxNatList (fun y => treeDist t y D.hub) hptsK_ne
  obtain ⟨hy_max_arm_b, hy_max_U⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hy_max_mem).2
  have hy_max_arm : onArm D k y_max := of_decide_eq_true hy_max_arm_b
  have hmin_val : treeDist t y_min D.hub = setMinDist D U := hy_min_eq
  have hmax_val : treeDist t y_max D.hub = setArmMaxDist D k U := hy_max_eq
  have hmin_le_max : setMinDist D U ≤ setArmMaxDist D k U := by
    rw [← hmin_val]
    exact le_setArmMaxDist D k U hy_min_arm hy_min_U
  refine ⟨k, by omega, hmin_le_max, ?_, ?_⟩
  · intro c hck
    unfold setArmMaxDist
    have hemp : (PlanarIntervals.finList n).filter (fun y => decide (onArm D c y) && U y) = [] := by
      refine List.filter_eq_nil_iff.mpr (fun y _ => ?_)
      intro hand
      obtain ⟨hyc_b, hyU⟩ := Bool.and_eq_true_iff.mp hand
      obtain ⟨hyk, hy_pos⟩ := hall_arm y hyU
      have heq_hub := onArm_inter D hck (of_decide_eq_true hyc_b) hyk
      subst heq_hub; rw [treeDist_self] at hy_pos; omega
    rw [hemp]; rfl
  · intro y
    constructor
    · intro hyU
      obtain ⟨hyk, _⟩ := hall_arm y hyU
      have hge_min : setMinDist D U ≤ treeDist t y D.hub :=
        minNatList_le_mem (fun z => treeDist t z D.hub) ptsU y
          (List.mem_filter.mpr ⟨PlanarIntervals.mem_finList y, hyU⟩)
      exact ⟨hyk, hge_min, le_setArmMaxDist D k U hyk hyU⟩
    · rintro ⟨hyk, hge_min, hle_max⟩
      have hd1 : treeDist t y_min D.hub ≤ treeDist t y D.hub := by omega
      have hd2 : treeDist t y D.hub ≤ treeDist t y_max D.hub := by omega
      have hd3 : treeDist t y_min D.hub ≤ treeDist t y_max D.hub := by omega
      have hb1 := (same_arm_between D hy_min_arm hyk hd1).1
      have hb2 := (same_arm_between D hyk hy_max_arm hd2).1
      have hb3 := (same_arm_between D hy_min_arm hy_max_arm hd3).1
      exact hpath y_max y_min y hy_max_U hy_min_U (by omega)

/-- Intent-level arm coordinate `armCoord A D k u := setArmMaxDist D k (intentAt A u)`. -/
def armCoord {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t)
    (k : Fin 3) (u : PlanarIntervals.IntentIdx A) : Nat :=
  setArmMaxDist D k (PlanarIntervals.intentAt A u)

theorem armCoord_mono {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t) (k : Fin 3)
    {u v : PlanarIntervals.IntentIdx A}
    (hle : PlanarIntervals.intentPosetLe A u v = true) :
    armCoord A D k u ≤ armCoord A D k v :=
  setArmMaxDist_mono D k ((PlanarIntervals.intentPosetLe_iff A u v).mp hle)

theorem intentAt_isTreeConvexSet {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    {A : Fin nR → Fin nC → Bool} (hconv : IsRowTreeConvex A t)
    (u : PlanarIntervals.IntentIdx A) :
    IsTreeConvexSet t (PlanarIntervals.intentAt A u) :=
  intent_isTreeConvexSet_of_rowTreeConvex hconv
    ((npIsIntentOf_iff_piIsIntentOf A _).mpr (PlanarIntervals.intentAt_isIntentOf A u))

/-- Explicit binary meet constructor on `IntentIdx A` (`intentAt = rowAnd`). -/
private theorem exists_intent_rowAnd {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (u v : PlanarIntervals.IntentIdx A) :
    ∃ m : PlanarIntervals.IntentIdx A,
      PlanarIntervals.intentAt A m =
        PlanarIntervals.rowAnd (PlanarIntervals.intentAt A u) (PlanarIntervals.intentAt A v) ∧
      PlanarIntervals.IsMeetOf (PlanarIntervals.intentPosetLe A) u v m := by
  let meetU := PlanarIntervals.rowAnd (PlanarIntervals.intentAt A u) (PlanarIntervals.intentAt A v)
  have hmeetInt : PlanarIntervals.IsIntentOf A meetU := by
    apply (PlanarIntervals.isIntentOf_iff_intentClosure_eq A meetU).mpr
    apply PlanarIntervals.boolSub_antisymm _ (PlanarIntervals.boolSub_intentClosure A meetU)
    intro j hj
    have hmu : PlanarIntervals.BoolSub (PlanarIntervals.intentClosure A meetU) (PlanarIntervals.intentAt A u) := by
      have h1 := PlanarIntervals.intentClosure_mono A (U := meetU)
        (fun c hc => (Bool.and_eq_true_iff.mp hc).1)
      rw [(PlanarIntervals.isIntentOf_iff_intentClosure_eq A (PlanarIntervals.intentAt A u)).mp
            (PlanarIntervals.intentAt_isIntentOf A u)] at h1
      exact h1
    have hmv : PlanarIntervals.BoolSub (PlanarIntervals.intentClosure A meetU) (PlanarIntervals.intentAt A v) := by
      have h1 := PlanarIntervals.intentClosure_mono A (U := meetU)
        (fun c hc => (Bool.and_eq_true_iff.mp hc).2)
      rw [(PlanarIntervals.isIntentOf_iff_intentClosure_eq A (PlanarIntervals.intentAt A v)).mp
            (PlanarIntervals.intentAt_isIntentOf A v)] at h1
      exact h1
    exact Bool.and_eq_true_iff.mpr ⟨hmu j hj, hmv j hj⟩
  obtain ⟨m, hm⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf A hmeetInt
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · apply (PlanarIntervals.intentPosetLe_iff A m u).mpr
    rw [hm]; exact fun c hc => (Bool.and_eq_true_iff.mp hc).1
  · apply (PlanarIntervals.intentPosetLe_iff A m v).mpr
    rw [hm]; exact fun c hc => (Bool.and_eq_true_iff.mp hc).2
  · intro z hzu hzv
    apply (PlanarIntervals.intentPosetLe_iff A z m).mpr
    rw [hm]; intro c hc
    exact Bool.and_eq_true_iff.mpr
      ⟨(PlanarIntervals.intentPosetLe_iff A z u).mp hzu c hc,
       (PlanarIntervals.intentPosetLe_iff A z v).mp hzv c hc⟩

/-- Every single row `A i` is a concept intent of `A`. -/
private theorem row_isIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (i : Fin nR) :
    PlanarIntervals.IsIntentOf A (A i) := by
  refine ⟨[A i], ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hnil
    · exact List.mem_map.mpr ⟨i, PlanarIntervals.mem_finList i, rfl⟩
    · nomatch hnil
  · funext j
    exact (Bool.true_and (A i j)).symm

/-- **Hub-Crown Predicate (`IsHubCrownTriple`, `HasHubCrown`)**:
    Three hub-containing intents `w₀, w₁, w₂` whose arm radii form a 3-crown
    (`r_k(w_k) < min_{j ≠ k} r_k(w_j)` for `k = 0, 1, 2`). -/
def IsHubCrownTriple {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t)
    (w₀ w₁ w₂ : PlanarIntervals.IntentIdx A) : Prop :=
  PlanarIntervals.intentAt A w₀ D.hub = true ∧
  PlanarIntervals.intentAt A w₁ D.hub = true ∧
  PlanarIntervals.intentAt A w₂ D.hub = true ∧
  armCoord A D arm0 w₀ < armCoord A D arm0 w₁ ∧
  armCoord A D arm0 w₀ < armCoord A D arm0 w₂ ∧
  armCoord A D arm1 w₁ < armCoord A D arm1 w₀ ∧
  armCoord A D arm1 w₁ < armCoord A D arm1 w₂ ∧
  armCoord A D arm2 w₂ < armCoord A D arm2 w₀ ∧
  armCoord A D arm2 w₂ < armCoord A D arm2 w₁

def HasHubCrown {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t) : Prop :=
  ∃ w₀ w₁ w₂ : PlanarIntervals.IntentIdx A, IsHubCrownTriple A D w₀ w₁ w₂

private theorem exists_ext_row_false {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (u : PlanarIntervals.IntentIdx A) {y : Fin nC}
    (hy : PlanarIntervals.intentAt A u y = false) :
    ∃ R : Fin nR, PlanarIntervals.extentOf A (PlanarIntervals.intentAt A u) R = true ∧
      A R y = false := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ R : Fin nR,
      PlanarIntervals.extentOf A (PlanarIntervals.intentAt A u) R = true → A R y = true := by
    intro R hR
    cases hARy : A R y
    · exact False.elim (hno ⟨R, hR, hARy⟩)
    · rfl
  have hcl : PlanarIntervals.intentClosure A (PlanarIntervals.intentAt A u) y = true :=
    (PlanarIntervals.intentOfExtent_eq_true_iff A _ y).mpr hall
  rw [(PlanarIntervals.isIntentOf_iff_intentClosure_eq A (PlanarIntervals.intentAt A u)).mp
        (PlanarIntervals.intentAt_isIntentOf A u)] at hcl
  rw [hcl] at hy; cases hy

/-- **Hub-Crown Implies Induced `6`-Hole (`hubCrown_imp_sixHole`)**:
    Every `HasHubCrown A D` produces an explicit induced `6`-hole (`BipartiteHole A 3`) with one
    column on each open arm of `D`. -/
theorem hubCrown_imp_sixHole {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t)
    (hconv : IsRowTreeConvex A t) (hcrown : HasHubCrown A D) :
    ∃ r c, NPCompleteness.BipartiteHole A 3 r c := by
  obtain ⟨w₀, w₁, w₂, hh₀, hh₁, hh₂, h01, h02, h10, h12, h20, h21⟩ := hcrown
  have hd₀ : armCoord A D arm0 w₀ + 1 ≤ treeDist t (D.leaf arm0) D.hub :=
    Nat.le_trans h01 (setArmMaxDist_le_leaf D arm0 _)
  have hd₁ : armCoord A D arm1 w₁ + 1 ≤ treeDist t (D.leaf arm1) D.hub :=
    Nat.le_trans h10 (setArmMaxDist_le_leaf D arm1 _)
  have hd₂ : armCoord A D arm2 w₂ + 1 ≤ treeDist t (D.leaf arm2) D.hub :=
    Nat.le_trans h20 (setArmMaxDist_le_leaf D arm2 _)
  obtain ⟨y₀, hy₀_arm, hy₀_dist⟩ := exists_onArm_at_dist D arm0 hd₀
  obtain ⟨y₁, hy₁_arm, hy₁_dist⟩ := exists_onArm_at_dist D arm1 hd₁
  obtain ⟨y₂, hy₂_arm, hy₂_dist⟩ := exists_onArm_at_dist D arm2 hd₂
  have hw₀_y₀ : PlanarIntervals.intentAt A w₀ y₀ = false := by
    cases h : PlanarIntervals.intentAt A w₀ y₀
    · rfl
    · have hle := (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₀) hh₀ arm0 hy₀_arm).mp h
      change treeDist t y₀ D.hub ≤ armCoord A D arm0 w₀ at hle; omega
  have hw₁_y₁ : PlanarIntervals.intentAt A w₁ y₁ = false := by
    cases h : PlanarIntervals.intentAt A w₁ y₁
    · rfl
    · have hle := (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₁) hh₁ arm1 hy₁_arm).mp h
      change treeDist t y₁ D.hub ≤ armCoord A D arm1 w₁ at hle; omega
  have hw₂_y₂ : PlanarIntervals.intentAt A w₂ y₂ = false := by
    cases h : PlanarIntervals.intentAt A w₂ y₂
    · rfl
    · have hle := (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₂) hh₂ arm2 hy₂_arm).mp h
      change treeDist t y₂ D.hub ≤ armCoord A D arm2 w₂ at hle; omega
  have hw₀_y₁ : PlanarIntervals.intentAt A w₀ y₁ = true :=
    (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₀) hh₀ arm1 hy₁_arm).mpr
      (by change treeDist t y₁ D.hub ≤ armCoord A D arm1 w₀; omega)
  have hw₀_y₂ : PlanarIntervals.intentAt A w₀ y₂ = true :=
    (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₀) hh₀ arm2 hy₂_arm).mpr
      (by change treeDist t y₂ D.hub ≤ armCoord A D arm2 w₀; omega)
  have hw₁_y₀ : PlanarIntervals.intentAt A w₁ y₀ = true :=
    (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₁) hh₁ arm0 hy₀_arm).mpr
      (by change treeDist t y₀ D.hub ≤ armCoord A D arm0 w₁; omega)
  have hw₁_y₂ : PlanarIntervals.intentAt A w₁ y₂ = true :=
    (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₁) hh₁ arm2 hy₂_arm).mpr
      (by change treeDist t y₂ D.hub ≤ armCoord A D arm2 w₁; omega)
  have hw₂_y₀ : PlanarIntervals.intentAt A w₂ y₀ = true :=
    (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₂) hh₂ arm0 hy₀_arm).mpr
      (by change treeDist t y₀ D.hub ≤ armCoord A D arm0 w₂; omega)
  have hw₂_y₁ : PlanarIntervals.intentAt A w₂ y₁ = true :=
    (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₂) hh₂ arm1 hy₁_arm).mpr
      (by change treeDist t y₁ D.hub ≤ armCoord A D arm1 w₂; omega)
  obtain ⟨R₀, hR₀_ext, hR₀_y₀⟩ := exists_ext_row_false A w₀ hw₀_y₀
  obtain ⟨R₁, hR₁_ext, hR₁_y₁⟩ := exists_ext_row_false A w₁ hw₁_y₁
  obtain ⟨R₂, hR₂_ext, hR₂_y₂⟩ := exists_ext_row_false A w₂ hw₂_y₂
  have hsub₀ := (PlanarIntervals.extentOf_eq_true_iff A _ R₀).mp hR₀_ext
  have hsub₁ := (PlanarIntervals.extentOf_eq_true_iff A _ R₁).mp hR₁_ext
  have hsub₂ := (PlanarIntervals.extentOf_eq_true_iff A _ R₂).mp hR₂_ext
  have hR₀_y₁ : A R₀ y₁ = true := hsub₀ y₁ hw₀_y₁
  have hR₀_y₂ : A R₀ y₂ = true := hsub₀ y₂ hw₀_y₂
  have hR₁_y₀ : A R₁ y₀ = true := hsub₁ y₀ hw₁_y₀
  have hR₁_y₂ : A R₁ y₂ = true := hsub₁ y₂ hw₁_y₂
  have hR₂_y₀ : A R₂ y₀ = true := hsub₂ y₀ hw₂_y₀
  have hR₂_y₁ : A R₂ y₁ = true := hsub₂ y₁ hw₂_y₁
  let rFn : Nat → Fin nR
    | 0 => R₁
    | 1 => R₂
    | _ => R₀
  let cFn : Nat → Fin nC
    | 0 => y₀
    | 1 => y₁
    | _ => y₂
  refine ⟨rFn, cFn, ?_, ?_⟩
  · intro i j hij hj3
    rcases (show (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => (by dsimp [rFn] at h; rw [h, hR₂_y₁] at hR₁_y₁; cases hR₁_y₁),
             fun h => (by dsimp [cFn] at h; rw [h, hR₁_y₁] at hR₁_y₀; cases hR₁_y₀)⟩
    · exact ⟨fun h => (by dsimp [rFn] at h; rw [h, hR₀_y₁] at hR₁_y₁; cases hR₁_y₁),
             fun h => (by dsimp [cFn] at h; rw [h, hR₂_y₂] at hR₂_y₀; cases hR₂_y₀)⟩
    · exact ⟨fun h => (by dsimp [rFn] at h; rw [h, hR₀_y₂] at hR₂_y₂; cases hR₂_y₂),
             fun h => (by dsimp [cFn] at h; rw [h, hR₂_y₂] at hR₂_y₁; cases hR₂_y₁)⟩
  · intro i j hi3 hj3
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₁_y₀]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₁_y₁]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₁_y₂]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₂_y₀]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₂_y₁]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₂_y₂]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₀_y₀]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₀_y₁]
    · dsimp [rFn, cFn, NPCompleteness.cycNext]; simp [hR₀_y₂]

private theorem fin3_cases (x : Fin 3) : x = arm0 ∨ x = arm1 ∨ x = arm2 := by
  rcases x with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem fin3_surj_of_inj (f : Fin 3 → Fin 3)
    (hinj : ∀ i j : Fin 3, f i = f j → i = j) (k : Fin 3) :
    ∃ i : Fin 3, f i = k := by
  by_cases h0 : f arm0 = k
  · exact ⟨arm0, h0⟩
  · by_cases h1 : f arm1 = k
    · exact ⟨arm1, h1⟩
    · by_cases h2 : f arm2 = k
      · exact ⟨arm2, h2⟩
      · exfalso
        have h01 : (f arm0).val ≠ (f arm1).val := fun hv => by
          have := hinj arm0 arm1 (Fin.ext hv); cases this
        have h02 : (f arm0).val ≠ (f arm2).val := fun hv => by
          have := hinj arm0 arm2 (Fin.ext hv); cases this
        have h12 : (f arm1).val ≠ (f arm2).val := fun hv => by
          have := hinj arm1 arm2 (Fin.ext hv); cases this
        have hk0 : (f arm0).val ≠ k.val := fun hv => h0 (Fin.ext hv)
        have hk1 : (f arm1).val ≠ k.val := fun hv => h1 (Fin.ext hv)
        have hk2 : (f arm2).val ≠ k.val := fun hv => h2 (Fin.ext hv)
        have := (f arm0).isLt; have := (f arm1).isLt; have := (f arm2).isLt; have := k.isLt
        omega

private theorem fin3_third (a b : Fin 3) (hab : a ≠ b) :
    ∃ d : Fin 3, a ≠ d ∧ b ≠ d := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨arm2, by decide, by decide⟩
  · exact ⟨arm1, by decide, by decide⟩
  · exact ⟨arm2, by decide, by decide⟩
  · exact absurd rfl hab
  · exact ⟨arm0, by decide, by decide⟩
  · exact ⟨arm1, by decide, by decide⟩
  · exact ⟨arm0, by decide, by decide⟩
  · exact absurd rfl hab

/-- **Induced `6`-Hole Implies Hub-Crown (`sixHole_imp_hubCrown`)**:
    If `A` is row-tree-convex on `t` (`D : ThreeLeafDecomp t`) and contains an induced `6`-hole
    (`BipartiteHole A 3`), then its three hole rows sit on distinct open arms and form a hub-crown
    `HasHubCrown A D`. -/
theorem sixHole_imp_hubCrown {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t)
    (hconv : IsRowTreeConvex A t) {r : Nat → Fin nR} {c : Nat → Fin nC}
    (hHole : NPCompleteness.BipartiteHole A 3 r c) :
    HasHubCrown A D := by
  let rowMiss (i : Fin 3) : Fin nR :=
    if i.val = 0 then r 2 else if i.val = 1 then r 0 else r 1
  let colPt (j : Fin 3) : Fin nC := c j.val
  have hinc : ∀ i j : Fin 3, A (rowMiss i) (colPt j) = true ↔ i ≠ j := by
    intro i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl
    · have h := hHole.2 2 0 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 2 1 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 2 2 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 0 0 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 0 1 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 0 2 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 1 0 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 1 1 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
    · have h := hHole.2 1 2 (by decide) (by decide)
      simp [rowMiss, colPt, arm0, arm1, arm2, NPCompleteness.cycNext] at h ⊢; exact h
  -- Geodesic non-collinearity of the 3 hole columns:
  have hno_between : ∀ a b d : Fin 3, a ≠ b → b ≠ d → a ≠ d →
      treeDist t (colPt a) (colPt b) + treeDist t (colPt b) (colPt d) ≠
        treeDist t (colPt a) (colPt d) := by
    intro a b d hab hbd _ heq
    have hpath := (isTreeConvexSet_iff_pathConvex t (A (rowMiss b))).mp (hconv (rowMiss b))
    have ha_in : A (rowMiss b) (colPt a) = true := (hinc b a).mpr hab.symm
    have hd_in : A (rowMiss b) (colPt d) = true := (hinc b d).mpr hbd
    have hb_in : A (rowMiss b) (colPt b) = true := hpath (colPt a) (colPt d) (colPt b) ha_in hd_in heq
    exact ((hinc b b).mp hb_in) rfl
  -- Choose an arm for each hole column and show the 3 arms are pairwise distinct:
  let armOf (i : Fin 3) : Fin 3 :=
    if decide (onArm D arm0 (colPt i)) then arm0
    else if decide (onArm D arm1 (colPt i)) then arm1
    else arm2
  have harmOf_spec : ∀ i : Fin 3, onArm D (armOf i) (colPt i) := by
    intro i
    dsimp only [armOf]
    by_cases h0 : onArm D arm0 (colPt i)
    · rw [if_pos (decide_eq_true h0)]; exact h0
    · rw [if_neg (by rw [decide_eq_false h0]; decide)]
      by_cases h1 : onArm D arm1 (colPt i)
      · rw [if_pos (decide_eq_true h1)]; exact h1
      · rw [if_neg (by rw [decide_eq_false h1]; decide)]
        obtain ⟨k, hcov_k⟩ := D.arm_cover (colPt i)
        rcases fin3_cases k with rfl | rfl | rfl
        · exact absurd hcov_k h0
        · exact absurd hcov_k h1
        · exact hcov_k
  have harmOf_inj : ∀ a b : Fin 3, armOf a = armOf b → a = b := by
    intro a b heq_arm
    apply Classical.byContradiction
    intro (hab : a ≠ b)
    obtain ⟨d, had, hbd⟩ := fin3_third a b hab
    have ha_k : onArm D (armOf a) (colPt a) := harmOf_spec a
    have hb_k : onArm D (armOf a) (colPt b) := by rw [heq_arm]; exact harmOf_spec b
    have hd_l : onArm D (armOf d) (colPt d) := harmOf_spec d
    have same_arm_contradiction : ∀ x y : Fin 3, x ≠ y → x ≠ d → y ≠ d →
        onArm D (armOf a) (colPt x) → onArm D (armOf a) (colPt y) →
        treeDist t (colPt x) D.hub ≤ treeDist t (colPt y) D.hub → False := by
      intro x y hxy hxd hyd hxk hyk hle_xy
      have hbet_xy := (same_arm_between D hxk hyk hle_xy).1
      by_cases hkl : armOf a = armOf d
      · have hdk : onArm D (armOf a) (colPt d) := by rw [hkl]; exact hd_l
        by_cases hdx : treeDist t (colPt d) D.hub ≤ treeDist t (colPt x) D.hub
        · have hb1 := (same_arm_between D hdk hxk hdx).1
          have hb2 := (same_arm_between D hdk hyk (Nat.le_trans hdx hle_xy)).1
          exact hno_between y x d hxy.symm hxd hyd (by omega)
        · by_cases hdy : treeDist t (colPt d) D.hub ≤ treeDist t (colPt y) D.hub
          · have hb1 := (same_arm_between D hxk hdk (by omega)).1
            have hb2 := (same_arm_between D hdk hyk hdy).1
            exact hno_between y d x hyd hxd.symm hxy.symm (by omega)
          · have hb1 := (same_arm_between D hyk hdk (by omega)).1
            have hb2 := (same_arm_between D hxk hdk (by omega)).1
            exact hno_between d y x hyd.symm hxy.symm hxd.symm (by omega)
      · have hc_yd := cross_arm_dist D hkl hyk hd_l
        have hc_xd := cross_arm_dist D hkl hxk hd_l
        exact hno_between y x d hxy.symm hxd hyd (by omega)
    by_cases hle : treeDist t (colPt a) D.hub ≤ treeDist t (colPt b) D.hub
    · exact same_arm_contradiction a b hab had hbd ha_k hb_k hle
    · exact same_arm_contradiction b a hab.symm hbd had hb_k ha_k (by omega)
  obtain ⟨i₀, hi₀⟩ := fin3_surj_of_inj armOf harmOf_inj arm0
  obtain ⟨i₁, hi₁⟩ := fin3_surj_of_inj armOf harmOf_inj arm1
  obtain ⟨i₂, hi₂⟩ := fin3_surj_of_inj armOf harmOf_inj arm2
  have hi01 : i₀ ≠ i₁ := fun h => by rw [h, hi₁] at hi₀; cases hi₀
  have hi02 : i₀ ≠ i₂ := fun h => by rw [h, hi₂] at hi₀; cases hi₀
  have hi12 : i₁ ≠ i₂ := fun h => by rw [h, hi₂] at hi₁; cases hi₁
  obtain ⟨w₀, hw₀⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf A (row_isIntentOf A (rowMiss i₀))
  obtain ⟨w₁, hw₁⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf A (row_isIntentOf A (rowMiss i₁))
  obtain ⟨w₂, hw₂⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf A (row_isIntentOf A (rowMiss i₂))
  have hc0 : onArm D arm0 (colPt i₀) := hi₀ ▸ harmOf_spec i₀
  have hc1 : onArm D arm1 (colPt i₁) := hi₁ ▸ harmOf_spec i₁
  have hc2 : onArm D arm2 (colPt i₂) := hi₂ ▸ harmOf_spec i₂
  have hhub0 : PlanarIntervals.intentAt A w₀ D.hub = true := by
    rw [hw₀]
    have hpath := (isTreeConvexSet_iff_pathConvex t (A (rowMiss i₀))).mp (hconv (rowMiss i₀))
    exact hpath (colPt i₁) (colPt i₂) D.hub ((hinc i₀ i₁).mpr hi01) ((hinc i₀ i₂).mpr hi02)
      (cross_arm_dist D (by decide) hc1 hc2)
  have hhub1 : PlanarIntervals.intentAt A w₁ D.hub = true := by
    rw [hw₁]
    have hpath := (isTreeConvexSet_iff_pathConvex t (A (rowMiss i₁))).mp (hconv (rowMiss i₁))
    exact hpath (colPt i₀) (colPt i₂) D.hub ((hinc i₁ i₀).mpr (Ne.symm hi01)) ((hinc i₁ i₂).mpr hi12)
      (cross_arm_dist D (by decide) hc0 hc2)
  have hhub2 : PlanarIntervals.intentAt A w₂ D.hub = true := by
    rw [hw₂]
    have hpath := (isTreeConvexSet_iff_pathConvex t (A (rowMiss i₂))).mp (hconv (rowMiss i₂))
    exact hpath (colPt i₀) (colPt i₁) D.hub ((hinc i₂ i₀).mpr (Ne.symm hi02)) ((hinc i₂ i₁).mpr (Ne.symm hi12))
      (cross_arm_dist D (by decide) hc0 hc1)
  have hlt_w0_c0 : armCoord A D arm0 w₀ < treeDist t (colPt i₀) D.hub := by
    apply Classical.byContradiction; intro hge
    have hin := (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₀) hhub0 arm0 hc0).mpr
      (by unfold armCoord at hge; omega)
    rw [hw₀] at hin; exact ((hinc i₀ i₀).mp hin) rfl
  have hlt_w1_c1 : armCoord A D arm1 w₁ < treeDist t (colPt i₁) D.hub := by
    apply Classical.byContradiction; intro hge
    have hin := (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₁) hhub1 arm1 hc1).mpr
      (by unfold armCoord at hge; omega)
    rw [hw₁] at hin; exact ((hinc i₁ i₁).mp hin) rfl
  have hlt_w2_c2 : armCoord A D arm2 w₂ < treeDist t (colPt i₂) D.hub := by
    apply Classical.byContradiction; intro hge
    have hin := (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w₂) hhub2 arm2 hc2).mpr
      (by unfold armCoord at hge; omega)
    rw [hw₂] at hin; exact ((hinc i₂ i₂).mp hin) rfl
  have hle_c0_w1 : treeDist t (colPt i₀) D.hub ≤ armCoord A D arm0 w₁ :=
    le_setArmMaxDist D arm0 _ hc0 (by rw [hw₁]; exact (hinc i₁ i₀).mpr (Ne.symm hi01))
  have hle_c0_w2 : treeDist t (colPt i₀) D.hub ≤ armCoord A D arm0 w₂ :=
    le_setArmMaxDist D arm0 _ hc0 (by rw [hw₂]; exact (hinc i₂ i₀).mpr (Ne.symm hi02))
  have hle_c1_w0 : treeDist t (colPt i₁) D.hub ≤ armCoord A D arm1 w₀ :=
    le_setArmMaxDist D arm1 _ hc1 (by rw [hw₀]; exact (hinc i₀ i₁).mpr hi01)
  have hle_c1_w2 : treeDist t (colPt i₁) D.hub ≤ armCoord A D arm1 w₂ :=
    le_setArmMaxDist D arm1 _ hc1 (by rw [hw₂]; exact (hinc i₂ i₁).mpr (Ne.symm hi12))
  have hle_c2_w0 : treeDist t (colPt i₂) D.hub ≤ armCoord A D arm2 w₀ :=
    le_setArmMaxDist D arm2 _ hc2 (by rw [hw₀]; exact (hinc i₀ i₂).mpr hi02)
  have hle_c2_w1 : treeDist t (colPt i₂) D.hub ≤ armCoord A D arm2 w₁ :=
    le_setArmMaxDist D arm2 _ hc2 (by rw [hw₁]; exact (hinc i₁ i₂).mpr hi12)
  exact ⟨w₀, w₁, w₂, hhub0, hhub1, hhub2,
    Nat.lt_of_lt_of_le hlt_w0_c0 hle_c0_w1,
    Nat.lt_of_lt_of_le hlt_w0_c0 hle_c0_w2,
    Nat.lt_of_lt_of_le hlt_w1_c1 hle_c1_w0,
    Nat.lt_of_lt_of_le hlt_w1_c1 hle_c1_w2,
    Nat.lt_of_lt_of_le hlt_w2_c2 hle_c2_w0,
    Nat.lt_of_lt_of_le hlt_w2_c2 hle_c2_w1⟩

/-- **Exact `6`-Hole ↔ Intent Hub-Crown Equivalence (`sixHole_iff_hubCrown`)**. -/
theorem sixHole_iff_hubCrown {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t) (hconv : IsRowTreeConvex A t) :
    (∃ r c, NPCompleteness.BipartiteHole A 3 r c) ↔ HasHubCrown A D :=
  ⟨fun ⟨_, _, hH⟩ => sixHole_imp_hubCrown A D hconv hH, hubCrown_imp_sixHole A D hconv⟩

private def intentCoordSum {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t)
    (u : PlanarIntervals.IntentIdx A) : Nat :=
  armCoord A D arm0 u + armCoord A D arm1 u + armCoord A D arm2 u

private theorem intentCoordSum_lt_of_posetLt_hub {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    {A : Fin nR → Fin nC → Bool} (D : ThreeLeafDecomp t) (hconv : IsRowTreeConvex A t)
    {z w : PlanarIntervals.IntentIdx A}
    (hhub_z : PlanarIntervals.intentAt A z D.hub = true)
    (hhub_w : PlanarIntervals.intentAt A w D.hub = true)
    (hlt : PlanarIntervals.posetLt (PlanarIntervals.intentPosetLe A) z w = true) :
    intentCoordSum A D z < intentCoordSum A D w := by
  obtain ⟨hle, hne⟩ := (PlanarIntervals.posetLt_iff (PlanarIntervals.intentPosetLe A) z w).mp hlt
  have h0 := armCoord_mono A D arm0 hle
  have h1 := armCoord_mono A D arm1 hle
  have h2 := armCoord_mono A D arm2 hle
  apply Classical.byContradiction
  intro hnge
  have heq0 : armCoord A D arm0 z = armCoord A D arm0 w := by
    unfold intentCoordSum at hnge; omega
  have heq1 : armCoord A D arm1 z = armCoord A D arm1 w := by
    unfold intentCoordSum at hnge; omega
  have heq2 : armCoord A D arm2 z = armCoord A D arm2 w := by
    unfold intentCoordSum at hnge; omega
  have hsub_wz : PlanarIntervals.BoolSub (PlanarIntervals.intentAt A w) (PlanarIntervals.intentAt A z) := by
    refine (hub_convex_sub_iff D (intentAt_isTreeConvexSet hconv w)
      (intentAt_isTreeConvexSet hconv z) hhub_w hhub_z).mpr ?_
    intro k
    rcases fin3_cases k with rfl | rfl | rfl
    · change armCoord A D arm0 w ≤ armCoord A D arm0 z; omega
    · change armCoord A D arm1 w ≤ armCoord A D arm1 z; omega
    · change armCoord A D arm2 w ≤ armCoord A D arm2 z; omega
  have hle_wz : PlanarIntervals.intentPosetLe A w z = true :=
    (PlanarIntervals.intentPosetLe_iff A w z).mpr hsub_wz
  exact hne ((PlanarIntervals.intentPoset_isPoset A).antisymm z w hle hle_wz)

/-- **Hub-Crown Forbids Chordal Sandwiches (`hubCrown_not_chordalSandwich`)**:
    Any row-tree-convex matrix on a 3-leaf tree with `HasHubCrown A D` fails
    `HasChordalSandwich (posetCover (intentPosetLe A)) (posetComp (intentPosetLe A))`. -/
theorem hubCrown_not_chordalSandwich {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t)
    (hconv : IsRowTreeConvex A t) (hcrown : HasHubCrown A D) :
    ¬ PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) := by
  let le := PlanarIntervals.intentPosetLe A
  have hp := PlanarIntervals.intentPoset_isPoset A
  let pot (w₀ w₁ w₂ : PlanarIntervals.IntentIdx A) : Nat :=
    intentCoordSum A D w₀ + intentCoordSum A D w₁ + intentCoordSum A D w₂
  have aux : ∀ (B : Nat) (w₀ w₁ w₂ : PlanarIntervals.IntentIdx A),
      pot w₀ w₁ w₂ ≤ B → IsHubCrownTriple A D w₀ w₁ w₂ →
      ¬ PlanarIntervals.HasChordalSandwich
          (PlanarIntervals.posetCover le) (PlanarIntervals.posetComp le) := by
    intro B
    induction B with
    | zero =>
      intro w₀ w₁ w₂ hB ⟨_, _, _, h01, _, _, _, _, _⟩
      dsimp only [pot, intentCoordSum] at hB
      omega
    | succ B' ih =>
      intro w₀ w₁ w₂ hB hcr
      obtain ⟨hh₀, hh₁, hh₂, h01, h02, h10, h12, h20, h21⟩ := hcr
      obtain ⟨u₀, hu₀_eq, hm₀⟩ := exists_intent_rowAnd A w₁ w₂
      obtain ⟨u₁, hu₁_eq, hm₁⟩ := exists_intent_rowAnd A w₀ w₂
      obtain ⟨u₂, hu₂_eq, hm₂⟩ := exists_intent_rowAnd A w₀ w₁
      have hhub_u₀ : PlanarIntervals.intentAt A u₀ D.hub = true := by
        rw [hu₀_eq]; exact Bool.and_eq_true_iff.mpr ⟨hh₁, hh₂⟩
      have hhub_u₁ : PlanarIntervals.intentAt A u₁ D.hub = true := by
        rw [hu₁_eq]; exact Bool.and_eq_true_iff.mpr ⟨hh₀, hh₂⟩
      have hhub_u₂ : PlanarIntervals.intentAt A u₂ D.hub = true := by
        rw [hu₂_eq]; exact Bool.and_eq_true_iff.mpr ⟨hh₀, hh₁⟩
      have hu₀_coord : ∀ k : Fin 3,
          armCoord A D k u₀ = Nat.min (armCoord A D k w₁) (armCoord A D k w₂) := by
        intro k; unfold armCoord; rw [hu₀_eq]
        exact hub_convex_rowAnd_armMaxDist D
          (intentAt_isTreeConvexSet hconv w₁) (intentAt_isTreeConvexSet hconv w₂) hh₁ hh₂ k
      have hu₁_coord : ∀ k : Fin 3,
          armCoord A D k u₁ = Nat.min (armCoord A D k w₀) (armCoord A D k w₂) := by
        intro k; unfold armCoord; rw [hu₁_eq]
        exact hub_convex_rowAnd_armMaxDist D
          (intentAt_isTreeConvexSet hconv w₀) (intentAt_isTreeConvexSet hconv w₂) hh₀ hh₂ k
      have hu₂_coord : ∀ k : Fin 3,
          armCoord A D k u₂ = Nat.min (armCoord A D k w₀) (armCoord A D k w₁) := by
        intro k; unfold armCoord; rw [hu₂_eq]
        exact hub_convex_rowAnd_armMaxDist D
          (intentAt_isTreeConvexSet hconv w₀) (intentAt_isTreeConvexSet hconv w₁) hh₀ hh₁ k
      have hu₀_0 : armCoord A D arm0 w₀ < armCoord A D arm0 u₀ := by
        rw [hu₀_coord arm0]; simp only [Nat.min_def]; split <;> omega
      have hu₀_1 : armCoord A D arm1 u₀ = armCoord A D arm1 w₁ := by
        rw [hu₀_coord arm1]; simp only [Nat.min_def]; split <;> omega
      have hu₀_2 : armCoord A D arm2 u₀ = armCoord A D arm2 w₂ := by
        rw [hu₀_coord arm2]; simp only [Nat.min_def]; split <;> omega
      have hu₁_0 : armCoord A D arm0 u₁ = armCoord A D arm0 w₀ := by
        rw [hu₁_coord arm0]; simp only [Nat.min_def]; split <;> omega
      have hu₁_1 : armCoord A D arm1 w₁ < armCoord A D arm1 u₁ := by
        rw [hu₁_coord arm1]; simp only [Nat.min_def]; split <;> omega
      have hu₁_2 : armCoord A D arm2 u₁ = armCoord A D arm2 w₂ := by
        rw [hu₁_coord arm2]; simp only [Nat.min_def]; split <;> omega
      have hu₂_0 : armCoord A D arm0 u₂ = armCoord A D arm0 w₀ := by
        rw [hu₂_coord arm0]; simp only [Nat.min_def]; split <;> omega
      have hu₂_1 : armCoord A D arm1 u₂ = armCoord A D arm1 w₁ := by
        rw [hu₂_coord arm1]; simp only [Nat.min_def]; split <;> omega
      have hu₂_2 : armCoord A D arm2 w₂ < armCoord A D arm2 u₂ := by
        rw [hu₂_coord arm2]; simp only [Nat.min_def]; split <;> omega
      have hd₀ : armCoord A D arm0 w₀ + 1 ≤ treeDist t (D.leaf arm0) D.hub :=
        Nat.le_trans h01 (setArmMaxDist_le_leaf D arm0 _)
      have hd₁ : armCoord A D arm1 w₁ + 1 ≤ treeDist t (D.leaf arm1) D.hub :=
        Nat.le_trans h10 (setArmMaxDist_le_leaf D arm1 _)
      have hd₂ : armCoord A D arm2 w₂ + 1 ≤ treeDist t (D.leaf arm2) D.hub :=
        Nat.le_trans h20 (setArmMaxDist_le_leaf D arm2 _)
      obtain ⟨y₀, hy₀_arm, hy₀_dist⟩ := exists_onArm_at_dist D arm0 hd₀
      obtain ⟨y₁, hy₁_arm, hy₁_dist⟩ := exists_onArm_at_dist D arm1 hd₁
      obtain ⟨y₂, hy₂_arm, hy₂_dist⟩ := exists_onArm_at_dist D arm2 hd₂
      let f₀ (z : PlanarIntervals.IntentIdx A) : Bool := PlanarIntervals.intentAt A z y₀
      let f₁ (z : PlanarIntervals.IntentIdx A) : Bool := PlanarIntervals.intentAt A z y₁
      let f₂ (z : PlanarIntervals.IntentIdx A) : Bool := PlanarIntervals.intentAt A z y₂
      have hf₀_hub : ∀ z, PlanarIntervals.intentAt A z D.hub = true →
          (f₀ z = true ↔ armCoord A D arm0 w₀ < armCoord A D arm0 z) := by
        intro z hhz
        dsimp only [f₀]
        rw [hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv z) hhz arm0 hy₀_arm, hy₀_dist]
        change (_ ≤ armCoord A D arm0 z) ↔ _; omega
      have hf₁_hub : ∀ z, PlanarIntervals.intentAt A z D.hub = true →
          (f₁ z = true ↔ armCoord A D arm1 w₁ < armCoord A D arm1 z) := by
        intro z hhz
        dsimp only [f₁]
        rw [hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv z) hhz arm1 hy₁_arm, hy₁_dist]
        change (_ ≤ armCoord A D arm1 z) ↔ _; omega
      have hf₂_hub : ∀ z, PlanarIntervals.intentAt A z D.hub = true →
          (f₂ z = true ↔ armCoord A D arm2 w₂ < armCoord A D arm2 z) := by
        intro z hhz
        dsimp only [f₂]
        rw [hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv z) hhz arm2 hy₂_arm, hy₂_dist]
        change (_ ≤ armCoord A D arm2 z) ↔ _; omega
      have hfalse_of_not : ∀ {b : Bool}, ¬ (b = true) → b = false := by
        intro b hn
        cases b with
        | false => rfl
        | true => exact absurd rfl hn
      -- Check if any of the 6 open intervals contains an element violating constant signature;
      -- if so, tighten to a strictly smaller-potential hub-crown and invoke `ih`!
      by_cases hbad01 : ∃ z, PlanarIntervals.posetLt le u₀ z = true ∧
          PlanarIntervals.posetLt le z w₁ = true ∧ f₂ z = true
      · obtain ⟨z, hlt_uz, hlt_zw, hfz⟩ := hbad01
        have hhub_z : PlanarIntervals.intentAt A z D.hub = true :=
          (PlanarIntervals.intentPosetLe_iff A u₀ z).mp
            ((PlanarIntervals.posetLt_iff le u₀ z).mp hlt_uz).1 D.hub hhub_u₀
        have hz_lt := intentCoordSum_lt_of_posetLt_hub D hconv hhub_z hh₁ hlt_zw
        have hr0 : armCoord A D arm0 u₀ ≤ armCoord A D arm0 z :=
          armCoord_mono A D arm0 ((PlanarIntervals.posetLt_iff le u₀ z).mp hlt_uz).1
        have hr1 : armCoord A D arm1 z ≤ armCoord A D arm1 w₁ :=
          armCoord_mono A D arm1 ((PlanarIntervals.posetLt_iff le z w₁).mp hlt_zw).1
        have hr2 : armCoord A D arm2 w₂ < armCoord A D arm2 z := (hf₂_hub z hhub_z).mp hfz
        exact ih w₀ z w₂ (by dsimp only [pot] at hB ⊢; omega)
          ⟨hh₀, hhub_z, hh₂, by omega, h02, by omega, by omega, h20, hr2⟩
      by_cases hbad02 : ∃ z, PlanarIntervals.posetLt le u₀ z = true ∧
          PlanarIntervals.posetLt le z w₂ = true ∧ f₁ z = true
      · obtain ⟨z, hlt_uz, hlt_zw, hfz⟩ := hbad02
        have hhub_z : PlanarIntervals.intentAt A z D.hub = true :=
          (PlanarIntervals.intentPosetLe_iff A u₀ z).mp
            ((PlanarIntervals.posetLt_iff le u₀ z).mp hlt_uz).1 D.hub hhub_u₀
        have hz_lt := intentCoordSum_lt_of_posetLt_hub D hconv hhub_z hh₂ hlt_zw
        have hr0 : armCoord A D arm0 u₀ ≤ armCoord A D arm0 z :=
          armCoord_mono A D arm0 ((PlanarIntervals.posetLt_iff le u₀ z).mp hlt_uz).1
        have hr2 : armCoord A D arm2 z ≤ armCoord A D arm2 w₂ :=
          armCoord_mono A D arm2 ((PlanarIntervals.posetLt_iff le z w₂).mp hlt_zw).1
        have hr1 : armCoord A D arm1 w₁ < armCoord A D arm1 z := (hf₁_hub z hhub_z).mp hfz
        exact ih w₀ w₁ z (by dsimp only [pot] at hB ⊢; omega)
          ⟨hh₀, hh₁, hhub_z, h01, by omega, h10, hr1, by omega, by omega⟩
      by_cases hbad10 : ∃ z, PlanarIntervals.posetLt le u₁ z = true ∧
          PlanarIntervals.posetLt le z w₀ = true ∧ f₂ z = true
      · obtain ⟨z, hlt_uz, hlt_zw, hfz⟩ := hbad10
        have hhub_z : PlanarIntervals.intentAt A z D.hub = true :=
          (PlanarIntervals.intentPosetLe_iff A u₁ z).mp
            ((PlanarIntervals.posetLt_iff le u₁ z).mp hlt_uz).1 D.hub hhub_u₁
        have hz_lt := intentCoordSum_lt_of_posetLt_hub D hconv hhub_z hh₀ hlt_zw
        have hr1 : armCoord A D arm1 u₁ ≤ armCoord A D arm1 z :=
          armCoord_mono A D arm1 ((PlanarIntervals.posetLt_iff le u₁ z).mp hlt_uz).1
        have hr0 : armCoord A D arm0 z ≤ armCoord A D arm0 w₀ :=
          armCoord_mono A D arm0 ((PlanarIntervals.posetLt_iff le z w₀).mp hlt_zw).1
        have hr2 : armCoord A D arm2 w₂ < armCoord A D arm2 z := (hf₂_hub z hhub_z).mp hfz
        exact ih z w₁ w₂ (by dsimp only [pot] at hB ⊢; omega)
          ⟨hhub_z, hh₁, hh₂, by omega, by omega, by omega, h12, hr2, h21⟩
      by_cases hbad12 : ∃ z, PlanarIntervals.posetLt le u₁ z = true ∧
          PlanarIntervals.posetLt le z w₂ = true ∧ f₀ z = true
      · obtain ⟨z, hlt_uz, hlt_zw, hfz⟩ := hbad12
        have hhub_z : PlanarIntervals.intentAt A z D.hub = true :=
          (PlanarIntervals.intentPosetLe_iff A u₁ z).mp
            ((PlanarIntervals.posetLt_iff le u₁ z).mp hlt_uz).1 D.hub hhub_u₁
        have hz_lt := intentCoordSum_lt_of_posetLt_hub D hconv hhub_z hh₂ hlt_zw
        have hr1 : armCoord A D arm1 u₁ ≤ armCoord A D arm1 z :=
          armCoord_mono A D arm1 ((PlanarIntervals.posetLt_iff le u₁ z).mp hlt_uz).1
        have hr2 : armCoord A D arm2 z ≤ armCoord A D arm2 w₂ :=
          armCoord_mono A D arm2 ((PlanarIntervals.posetLt_iff le z w₂).mp hlt_zw).1
        have hr0 : armCoord A D arm0 w₀ < armCoord A D arm0 z := (hf₀_hub z hhub_z).mp hfz
        exact ih w₀ w₁ z (by dsimp only [pot] at hB ⊢; omega)
          ⟨hh₀, hh₁, hhub_z, h01, hr0, h10, by omega, by omega, by omega⟩
      by_cases hbad20 : ∃ z, PlanarIntervals.posetLt le u₂ z = true ∧
          PlanarIntervals.posetLt le z w₀ = true ∧ f₁ z = true
      · obtain ⟨z, hlt_uz, hlt_zw, hfz⟩ := hbad20
        have hhub_z : PlanarIntervals.intentAt A z D.hub = true :=
          (PlanarIntervals.intentPosetLe_iff A u₂ z).mp
            ((PlanarIntervals.posetLt_iff le u₂ z).mp hlt_uz).1 D.hub hhub_u₂
        have hz_lt := intentCoordSum_lt_of_posetLt_hub D hconv hhub_z hh₀ hlt_zw
        have hr2 : armCoord A D arm2 u₂ ≤ armCoord A D arm2 z :=
          armCoord_mono A D arm2 ((PlanarIntervals.posetLt_iff le u₂ z).mp hlt_uz).1
        have hr0 : armCoord A D arm0 z ≤ armCoord A D arm0 w₀ :=
          armCoord_mono A D arm0 ((PlanarIntervals.posetLt_iff le z w₀).mp hlt_zw).1
        have hr1 : armCoord A D arm1 w₁ < armCoord A D arm1 z := (hf₁_hub z hhub_z).mp hfz
        exact ih z w₁ w₂ (by dsimp only [pot] at hB ⊢; omega)
          ⟨hhub_z, hh₁, hh₂, by omega, by omega, hr1, h12, by omega, h21⟩
      by_cases hbad21 : ∃ z, PlanarIntervals.posetLt le u₂ z = true ∧
          PlanarIntervals.posetLt le z w₁ = true ∧ f₀ z = true
      · obtain ⟨z, hlt_uz, hlt_zw, hfz⟩ := hbad21
        have hhub_z : PlanarIntervals.intentAt A z D.hub = true :=
          (PlanarIntervals.intentPosetLe_iff A u₂ z).mp
            ((PlanarIntervals.posetLt_iff le u₂ z).mp hlt_uz).1 D.hub hhub_u₂
        have hz_lt := intentCoordSum_lt_of_posetLt_hub D hconv hhub_z hh₁ hlt_zw
        have hr2 : armCoord A D arm2 u₂ ≤ armCoord A D arm2 z :=
          armCoord_mono A D arm2 ((PlanarIntervals.posetLt_iff le u₂ z).mp hlt_uz).1
        have hr1 : armCoord A D arm1 z ≤ armCoord A D arm1 w₁ :=
          armCoord_mono A D arm1 ((PlanarIntervals.posetLt_iff le z w₁).mp hlt_zw).1
        have hr0 : armCoord A D arm0 w₀ < armCoord A D arm0 z := (hf₀_hub z hhub_z).mp hfz
        exact ih w₀ z w₂ (by dsimp only [pot] at hB ⊢; omega)
          ⟨hh₀, hhub_z, hh₂, hr0, h02, by omega, by omega, h20, by omega⟩
      -- All 6 open intervals have constant signature: apply threeCrownSignature_not_chordalSandwich!
      have hf₀_mono : ∀ x y, le x y = true → f₀ x = true → f₀ y = true :=
        fun x y hxy hx => (PlanarIntervals.intentPosetLe_iff A x y).mp hxy y₀ hx
      have hf₁_mono : ∀ x y, le x y = true → f₁ x = true → f₁ y = true :=
        fun x y hxy hx => (PlanarIntervals.intentPosetLe_iff A x y).mp hxy y₁ hx
      have hf₂_mono : ∀ x y, le x y = true → f₂ x = true → f₂ y = true :=
        fun x y hxy hx => (PlanarIntervals.intentPosetLe_iff A x y).mp hxy y₂ hx
      have hw₀_sig : f₀ w₀ = false ∧ f₁ w₀ = true ∧ f₂ w₀ = true :=
        ⟨hfalse_of_not (fun h => Nat.lt_irrefl _ ((hf₀_hub w₀ hh₀).mp h)),
         (hf₁_hub w₀ hh₀).mpr h10, (hf₂_hub w₀ hh₀).mpr h20⟩
      have hw₁_sig : f₀ w₁ = true ∧ f₁ w₁ = false ∧ f₂ w₁ = true :=
        ⟨(hf₀_hub w₁ hh₁).mpr h01,
         hfalse_of_not (fun h => Nat.lt_irrefl _ ((hf₁_hub w₁ hh₁).mp h)),
         (hf₂_hub w₁ hh₁).mpr h21⟩
      have hw₂_sig : f₀ w₂ = true ∧ f₁ w₂ = true ∧ f₂ w₂ = false :=
        ⟨(hf₀_hub w₂ hh₂).mpr h02, (hf₁_hub w₂ hh₂).mpr h12,
         hfalse_of_not (fun h => Nat.lt_irrefl _ ((hf₂_hub w₂ hh₂).mp h))⟩
      have hu₀_sig : f₀ u₀ = true ∧ f₁ u₀ = false ∧ f₂ u₀ = false :=
        ⟨(hf₀_hub u₀ hhub_u₀).mpr hu₀_0,
         hfalse_of_not (fun h => by have := (hf₁_hub u₀ hhub_u₀).mp h; omega),
         hfalse_of_not (fun h => by have := (hf₂_hub u₀ hhub_u₀).mp h; omega)⟩
      have hu₁_sig : f₀ u₁ = false ∧ f₁ u₁ = true ∧ f₂ u₁ = false :=
        ⟨hfalse_of_not (fun h => by have := (hf₀_hub u₁ hhub_u₁).mp h; omega),
         (hf₁_hub u₁ hhub_u₁).mpr hu₁_1,
         hfalse_of_not (fun h => by have := (hf₂_hub u₁ hhub_u₁).mp h; omega)⟩
      have hu₂_sig : f₀ u₂ = false ∧ f₁ u₂ = false ∧ f₂ u₂ = true :=
        ⟨hfalse_of_not (fun h => by have := (hf₀_hub u₂ hhub_u₂).mp h; omega),
         hfalse_of_not (fun h => by have := (hf₁_hub u₂ hhub_u₂).mp h; omega),
         (hf₂_hub u₂ hhub_u₂).mpr hu₂_2⟩
      exact threeCrownSignature_not_chordalSandwich hp hm₀ hm₁ hm₂
        hf₀_mono hf₁_mono hf₂_mono hw₀_sig hw₁_sig hw₂_sig hu₀_sig hu₁_sig hu₂_sig
        (fun z h1 h2 =>
          ⟨hf₀_mono u₀ z ((PlanarIntervals.posetLt_iff le u₀ z).mp h1).1 hu₀_sig.1,
           hfalse_of_not (fun ht => by
             rw [hf₁_mono z w₁ ((PlanarIntervals.posetLt_iff le z w₁).mp h2).1 ht] at hw₁_sig
             cases hw₁_sig.2.1),
           hfalse_of_not (fun ht => hbad01 ⟨z, h1, h2, ht⟩)⟩)
        (fun z h1 h2 =>
          ⟨hf₀_mono u₀ z ((PlanarIntervals.posetLt_iff le u₀ z).mp h1).1 hu₀_sig.1,
           hfalse_of_not (fun ht => hbad02 ⟨z, h1, h2, ht⟩),
           hfalse_of_not (fun ht => by
             rw [hf₂_mono z w₂ ((PlanarIntervals.posetLt_iff le z w₂).mp h2).1 ht] at hw₂_sig
             cases hw₂_sig.2.2)⟩)
        (fun z h1 h2 =>
          ⟨hfalse_of_not (fun ht => by
             rw [hf₀_mono z w₀ ((PlanarIntervals.posetLt_iff le z w₀).mp h2).1 ht] at hw₀_sig
             cases hw₀_sig.1),
           hf₁_mono u₁ z ((PlanarIntervals.posetLt_iff le u₁ z).mp h1).1 hu₁_sig.2.1,
           hfalse_of_not (fun ht => hbad10 ⟨z, h1, h2, ht⟩)⟩)
        (fun z h1 h2 =>
          ⟨hfalse_of_not (fun ht => hbad12 ⟨z, h1, h2, ht⟩),
           hf₁_mono u₁ z ((PlanarIntervals.posetLt_iff le u₁ z).mp h1).1 hu₁_sig.2.1,
           hfalse_of_not (fun ht => by
             rw [hf₂_mono z w₂ ((PlanarIntervals.posetLt_iff le z w₂).mp h2).1 ht] at hw₂_sig
             cases hw₂_sig.2.2)⟩)
        (fun z h1 h2 =>
          ⟨hfalse_of_not (fun ht => by
             rw [hf₀_mono z w₀ ((PlanarIntervals.posetLt_iff le z w₀).mp h2).1 ht] at hw₀_sig
             cases hw₀_sig.1),
           hfalse_of_not (fun ht => hbad20 ⟨z, h1, h2, ht⟩),
           hf₂_mono u₂ z ((PlanarIntervals.posetLt_iff le u₂ z).mp h1).1 hu₂_sig.2.2⟩)
        (fun z h1 h2 =>
          ⟨hfalse_of_not (fun ht => hbad21 ⟨z, h1, h2, ht⟩),
           hfalse_of_not (fun ht => by
             rw [hf₁_mono z w₁ ((PlanarIntervals.posetLt_iff le z w₁).mp h2).1 ht] at hw₁_sig
             cases hw₁_sig.2.1),
           hf₂_mono u₂ z ((PlanarIntervals.posetLt_iff le u₂ z).mp h1).1 hu₂_sig.2.2⟩)
  obtain ⟨w₀, w₁, w₂, hcr⟩ := hcrown
  exact aux (pot w₀ w₁ w₂) w₀ w₁ w₂ (Nat.le_refl _) hcr

/-- Any nonempty binary-meet-closed subset `S'` of `IntentIdx A` admits a unique minimum in `S'`. -/
private theorem exists_min_of_meetClosed {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (S' : PlanarIntervals.IntentIdx A → Bool)
    (hne : ∃ x₀, S' x₀ = true)
    (hcl : ∀ y z m, S' y = true → S' z = true →
      PlanarIntervals.IsMeetOf (PlanarIntervals.intentPosetLe A) y z m → S' m = true) :
    ∃ m₀, S' m₀ = true ∧ ∀ u, S' u = true → PlanarIntervals.intentPosetLe A m₀ u = true := by
  let le := PlanarIntervals.intentPosetLe A
  have hp := PlanarIntervals.intentPoset_isPoset A
  have list_min : ∀ (l : List (PlanarIntervals.IntentIdx A)),
      l ≠ [] → (∀ u ∈ l, S' u = true) →
      ∃ m₀, S' m₀ = true ∧ ∀ u ∈ l, le m₀ u = true := by
    intro l
    induction l with
    | nil => intro hnil _; exact absurd rfl hnil
    | cons a rest ih =>
      intro _ hall
      cases rest with
      | nil =>
        refine ⟨a, hall a List.mem_cons_self, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hnil
        · exact hp.refl u
        · nomatch hnil
      | cons b bs =>
        obtain ⟨m₁, hm₁_S, hm₁_le⟩ :=
          ih (List.cons_ne_nil b bs) (fun u hu => hall u (List.mem_cons_of_mem _ hu))
        obtain ⟨m₀, _, hm₀_meet⟩ := exists_intent_rowAnd A a m₁
        have hm₀_S : S' m₀ = true := hcl a m₁ m₀ (hall a List.mem_cons_self) hm₁_S hm₀_meet
        refine ⟨m₀, hm₀_S, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hrest
        · exact hm₀_meet.1
        · exact hp.trans m₀ m₁ u hm₀_meet.2.1 (hm₁_le u hrest)
  obtain ⟨x₀, hx₀⟩ := hne
  let L := (PlanarIntervals.finList _).filter S'
  have hL_ne : L ≠ [] := by
    intro hemp
    have hm : x₀ ∈ L := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x₀, hx₀⟩
    rw [hemp] at hm; nomatch hm
  obtain ⟨m₀, hm₀_S, hm₀_le⟩ := list_min L hL_ne (fun u hu => (List.mem_filter.mp hu).2)
  exact ⟨m₀, hm₀_S, fun u hu => hm₀_le u (List.mem_filter.mpr ⟨PlanarIntervals.mem_finList u, hu⟩)⟩

/-- Uniqueness of binary meets in a poset (`IsMeetOf le y z m₁` and `IsMeetOf le y z m₂` imply `m₁ = m₂`). -/
private theorem isMeetOf_unique {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : PlanarIntervals.IsPoset le) {y z m₁ m₂ : Fin q}
    (h₁ : PlanarIntervals.IsMeetOf le y z m₁) (h₂ : PlanarIntervals.IsMeetOf le y z m₂) :
    m₁ = m₂ :=
  hp.antisymm m₁ m₂ (h₂.2.2 m₁ h₁.1 h₁.2.1) (h₁.2.2 m₂ h₂.1 h₂.2.1)

/-- Lexical order unpacking for `a * B + b` when `b₁, b₂ < B`. -/
private theorem lex_le_iff {B a₁ b₁ a₂ b₂ : Nat} (hb₁ : b₁ < B) (hb₂ : b₂ < B) :
    a₁ * B + b₁ ≤ a₂ * B + b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ ≤ b₂) := by
  constructor
  · intro hle
    by_cases hlt : a₁ < a₂
    · exact Or.inl hlt
    · by_cases heq : a₁ = a₂
      · subst heq; exact Or.inr ⟨rfl, by omega⟩
      · exfalso
        have hge : a₂ + 1 ≤ a₁ := by omega
        have hmul : (a₂ + 1) * B ≤ a₁ * B := Nat.mul_le_mul_right B hge
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
  · rintro (hlt | ⟨rfl, hble⟩)
    · have hmul : (a₁ + 1) * B ≤ a₂ * B := Nat.mul_le_mul_right B hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · omega

/-- Antitonicity of `setMinDist` on nonempty subsets (`∅ ≠ U ⊆ V → setMinDist V ≤ setMinDist U`). -/
private theorem setMinDist_anti {n : Nat} {t : NPCompleteness.FinRootedTree n}
    (D : ThreeLeafDecomp t) {U V : Fin n → Bool}
    (hneU : ∃ x₀ : Fin n, U x₀ = true) (hsub : PlanarIntervals.BoolSub U V) :
    setMinDist D V ≤ setMinDist D U := by
  obtain ⟨x₀, hx₀⟩ := hneU
  let ptsU := (PlanarIntervals.finList n).filter U
  have hptsU_ne : ptsU ≠ [] := by
    intro hemp
    have hm : x₀ ∈ ptsU := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList x₀, hx₀⟩
    rw [hemp] at hm; nomatch hm
  obtain ⟨y_min, hy_mem, hy_eq⟩ := exists_mem_eq_minNatList (fun y => treeDist t y D.hub) hptsU_ne
  have hy_U : U y_min = true := (List.mem_filter.mp hy_mem).2
  have hy_V : V y_min = true := hsub y_min hy_U
  unfold setMinDist
  change minNatList (fun y => treeDist t y D.hub) ((PlanarIntervals.finList n).filter V) ≤
    minNatList (fun y => treeDist t y D.hub) ptsU
  rw [← hy_eq]
  exact minNatList_le_mem (fun y => treeDist t y D.hub) ((PlanarIntervals.finList n).filter V) y_min
    (List.mem_filter.mpr ⟨PlanarIntervals.mem_finList y_min, hy_V⟩)

/-- Pinning the open-arm index `k` directly from `1 ≤ setArmMaxDist D k U` when `U D.hub = false`. -/
private theorem openArm_spec_of_maxDist_pos {n : Nat} {t : NPCompleteness.FinRootedTree n}
    (D : ThreeLeafDecomp t) {U : Fin n → Bool} {k : Fin 3}
    (hconv : IsTreeConvexSet t U) (hhub : U D.hub = false)
    (hpos : 1 ≤ setArmMaxDist D k U) :
    1 ≤ setMinDist D U ∧
    setMinDist D U ≤ setArmMaxDist D k U ∧
    (∀ c : Fin 3, c ≠ k → setArmMaxDist D c U = 0) ∧
    (∀ y : Fin n, U y = true ↔
      onArm D k y ∧ setMinDist D U ≤ treeDist t y D.hub ∧
      treeDist t y D.hub ≤ setArmMaxDist D k U) := by
  have hne : ∃ x₀ : Fin n, U x₀ = true := by
    apply Classical.byContradiction
    intro hno
    have hemp : (PlanarIntervals.finList n).filter (fun y => decide (onArm D k y) && U y) = [] := by
      refine List.filter_eq_nil_iff.mpr (fun y _ hand => ?_)
      exact hno ⟨y, (Bool.and_eq_true_iff.mp hand).2⟩
    unfold setArmMaxDist at hpos
    rw [hemp] at hpos
    dsimp [maxNatList] at hpos; omega
  obtain ⟨k', h1, h2, hother, hmem⟩ := openArm_convex_spec D hconv hhub hne
  by_cases hkk : k' = k
  · subst hkk; exact ⟨h1, h2, hother, hmem⟩
  · exfalso
    have hz := hother k (Ne.symm hkk)
    omega

/-- Any `Nodup` list filtered to length `≥ 2` contains an element distinct from any given `b`. -/
private theorem exists_ne_of_filter_ge_two {n : Nat} (S : Fin n → Bool) (b : Fin n)
    (hlen : 2 ≤ ((PlanarIntervals.finList n).filter S).length) :
    ∃ u : Fin n, S u = true ∧ u ≠ b := by
  have hnd := nodup_filter_finList S
  cases hfl : (PlanarIntervals.finList n).filter S with
  | nil => rw [hfl] at hlen; simp at hlen
  | cons a₁ rest =>
    cases rest with
    | nil => rw [hfl] at hlen; simp at hlen
    | cons a₂ rs =>
      rw [hfl, List.nodup_cons] at hnd
      have ha₁_ne_a₂ : a₁ ≠ a₂ := fun heq => hnd.1 (heq ▸ List.mem_cons_self)
      have ha₁_S : S a₁ = true := by
        have hm : a₁ ∈ (PlanarIntervals.finList n).filter S := by rw [hfl]; exact List.mem_cons_self
        exact (List.mem_filter.mp hm).2
      have ha₂_S : S a₂ = true := by
        have hm : a₂ ∈ (PlanarIntervals.finList n).filter S := by
          rw [hfl]; exact List.mem_cons_of_mem _ List.mem_cons_self
        exact (List.mem_filter.mp hm).2
      by_cases hb1 : a₁ = b
      · exact ⟨a₂, ha₂_S, fun hb2 => ha₁_ne_a₂ (hb1.trans hb2.symm)⟩
      · exact ⟨a₁, ha₁_S, hb1⟩

/-- **Branch 1 Peeling Step (`openArm_peel_step`)**:
    When an active nonempty-intent subset `S` (containing `top` and closed under nonempty binary
    meets) contains at least one hub-avoiding intent `u₀`, the `(setMinDist, armCoord k)`-maximal
    hub-avoiding intent `x` on `u₀`'s arm peels cleanly via either `hasPEOSandwichOn_snoc_coordMin`
    or `hasPEOSandwichOn_cons_coordMin`. -/
private theorem openArm_peel_step {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t) (hconv : IsRowTreeConvex A t)
    {top : PlanarIntervals.IntentIdx A}
    (htop_eq : PlanarIntervals.intentAt A top = fun _ => true)
    {S : PlanarIntervals.IntentIdx A → Bool}
    (hS_ne : ∀ u, S u = true → ∃ c : Fin nC, PlanarIntervals.intentAt A u c = true)
    (htop_S : S top = true)
    (hmeet : ∀ y z m, S y = true → S z = true →
      PlanarIntervals.IsMeetOf (PlanarIntervals.intentPosetLe A) y z m →
      (∃ c : Fin nC, PlanarIntervals.intentAt A m c = true) → S m = true)
    {u₀ : PlanarIntervals.IntentIdx A} (hu₀_S : S u₀ = true)
    (hu₀_nhub : PlanarIntervals.intentAt A u₀ D.hub = false)
    (hIH : ∀ S' : PlanarIntervals.IntentIdx A → Bool,
      ((PlanarIntervals.finList _).filter S').length <
        ((PlanarIntervals.finList _).filter S).length →
      (∀ u, S' u = true → ∃ c : Fin nC, PlanarIntervals.intentAt A u c = true) →
      S' top = true →
      (∀ y z m, S' y = true → S' z = true →
        PlanarIntervals.IsMeetOf (PlanarIntervals.intentPosetLe A) y z m →
        (∃ c : Fin nC, PlanarIntervals.intentAt A m c = true) → S' m = true) →
      HasPEOSandwichOn S'
        (coordMinEnv (PlanarIntervals.intentPosetLe A) (armCoord A D) S')
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) :
    HasPEOSandwichOn S
      (coordMinEnv (PlanarIntervals.intentPosetLe A) (armCoord A D) S)
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) := by
  let le := PlanarIntervals.intentPosetLe A
  have hp := PlanarIntervals.intentPoset_isPoset A
  have htop_le : ∀ u, le u top = true := fun u =>
    (PlanarIntervals.intentPosetLe_iff A u top).mpr (fun c _ => by rw [htop_eq])
  have htop_hub : PlanarIntervals.intentAt A top D.hub = true := by rw [htop_eq]
  obtain ⟨k, hu₀_min1, hu₀_le_max, _, _⟩ :=
    openArm_convex_spec D (intentAt_isTreeConvexSet hconv u₀) hu₀_nhub (hS_ne u₀ hu₀_S)
  have hu₀_pos : 1 ≤ armCoord A D k u₀ := Nat.le_trans hu₀_min1 hu₀_le_max
  let P (u : PlanarIntervals.IntentIdx A) : Bool :=
    S u && !(PlanarIntervals.intentAt A u D.hub) && decide (1 ≤ armCoord A D k u)
  let L_P := (PlanarIntervals.finList _).filter P
  have hu₀_P : P u₀ = true := by
    dsimp only [P]
    rw [hu₀_S, hu₀_nhub, decide_eq_true hu₀_pos]; rfl
  have hLP_ne : L_P ≠ [] := by
    intro hemp
    have hm : u₀ ∈ L_P := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList u₀, hu₀_P⟩
    rw [hemp] at hm; nomatch hm
  let B_scale : Nat := treeDist t (D.leaf k) D.hub + 1
  have hcoord_lt_B : ∀ u, armCoord A D k u < B_scale := fun u =>
    Nat.lt_succ_of_le (setArmMaxDist_le_leaf D k (PlanarIntervals.intentAt A u))
  let score (u : PlanarIntervals.IntentIdx A) : Nat :=
    setMinDist D (PlanarIntervals.intentAt A u) * B_scale + armCoord A D k u
  obtain ⟨x, hx_mem, hx_max⟩ := PlanarIntervals.exists_argmax_list score hLP_ne
  have hx_P : P x = true := (List.mem_filter.mp hx_mem).2
  have hx_S : S x = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx_P).1).1
  have hx_nhub : PlanarIntervals.intentAt A x D.hub = false := by
    have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx_P).1).2
    cases h : PlanarIntervals.intentAt A x D.hub
    · rfl
    · rw [h] at hn; cases hn
  have hx_pos : 1 ≤ armCoord A D k x :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hx_P).2
  obtain ⟨hx_min_pos, hx_min_le_max, hx_other_zero, hx_mem_iff⟩ :=
    openArm_spec_of_maxDist_pos D (intentAt_isTreeConvexSet hconv x) hx_nhub hx_pos
  have hx_ne_top : x ≠ top := fun heq => by
    rw [heq, htop_hub] at hx_nhub; cases hx_nhub
  let S' (u : PlanarIntervals.IntentIdx A) : Bool := S u && decide (u ≠ x)
  have hlen_lt : ((PlanarIntervals.finList _).filter S').length <
      ((PlanarIntervals.finList _).filter S).length :=
    PlanarIntervals.filter_length_lt_of_strict
      (fun u hu => (Bool.and_eq_true_iff.mp hu).1)
      (PlanarIntervals.mem_finList x) (by dsimp [S']; simp) hx_S
  have hS'_ne : ∀ u, S' u = true → ∃ c, PlanarIntervals.intentAt A u c = true :=
    fun u hu => hS_ne u (Bool.and_eq_true_iff.mp hu).1
  have htop_S' : S' top = true :=
    Bool.and_eq_true_iff.mpr ⟨htop_S, decide_eq_true hx_ne_top.symm⟩
  -- Strict `setMinDist` drop for any proper hub-avoiding superset of `x` in `S`:
  have hstrict_min_of_proper : ∀ u, S' u = true → le x u = true →
      PlanarIntervals.intentAt A u D.hub = false →
      1 ≤ setMinDist D (PlanarIntervals.intentAt A u) ∧
      setMinDist D (PlanarIntervals.intentAt A u) < setMinDist D (PlanarIntervals.intentAt A x) := by
    intro u huS' hxu hu_nhub
    have hu_S : S u = true := (Bool.and_eq_true_iff.mp huS').1
    have hu_ne_x : u ≠ x := of_decide_eq_true (Bool.and_eq_true_iff.mp huS').2
    have hcoord_le : armCoord A D k x ≤ armCoord A D k u := armCoord_mono A D k hxu
    have hu_pos : 1 ≤ armCoord A D k u := Nat.le_trans hx_pos hcoord_le
    obtain ⟨hu_min_pos, _, _, hu_mem_iff⟩ :=
      openArm_spec_of_maxDist_pos D (intentAt_isTreeConvexSet hconv u) hu_nhub hu_pos
    have hu_P : P u = true := by
      dsimp only [P]; rw [hu_S, hu_nhub, decide_eq_true hu_pos]; rfl
    have hsc : score u ≤ score x :=
      hx_max u (List.mem_filter.mpr ⟨PlanarIntervals.mem_finList u, hu_P⟩)
    have hlex := (lex_le_iff (hcoord_lt_B u) (hcoord_lt_B x)).mp hsc
    rcases hlex with hlt | ⟨heq_min, hle_max⟩
    · exact ⟨hu_min_pos, hlt⟩
    · exfalso
      have heq_max : armCoord A D k u = armCoord A D k x := Nat.le_antisymm hle_max hcoord_le
      unfold armCoord at heq_max
      have hsub_ux : PlanarIntervals.BoolSub (PlanarIntervals.intentAt A u) (PlanarIntervals.intentAt A x) := by
        intro v hv
        obtain ⟨hvk, hv1, hv2⟩ := (hu_mem_iff v).mp hv
        exact (hx_mem_iff v).mpr ⟨hvk, by omega, by omega⟩
      exact hu_ne_x (hp.antisymm u x ((PlanarIntervals.intentPosetLe_iff A u x).mpr hsub_ux) hxu)
  -- Meet-closure of `S'`:
  have hmeet_S' : ∀ y z m, S' y = true → S' z = true →
      PlanarIntervals.IsMeetOf le y z m →
      (∃ c, PlanarIntervals.intentAt A m c = true) → S' m = true := by
    intro y z m hyS' hzS' hm hm_ne
    have hyS : S y = true := (Bool.and_eq_true_iff.mp hyS').1
    have hzS : S z = true := (Bool.and_eq_true_iff.mp hzS').1
    have hmS : S m = true := hmeet y z m hyS hzS hm hm_ne
    refine Bool.and_eq_true_iff.mpr ⟨hmS, decide_eq_true ?_⟩
    intro hmx
    rw [hmx] at hm
    obtain ⟨m', hm'_eq, hm'_meet⟩ := exists_intent_rowAnd A y z
    have hxm' : x = m' := isMeetOf_unique hp hm hm'_meet
    have hx_and : PlanarIntervals.intentAt A x =
        PlanarIntervals.rowAnd (PlanarIntervals.intentAt A y) (PlanarIntervals.intentAt A z) := by
      rw [hxm']; exact hm'_eq
    have hnot_both_hub : ¬ (PlanarIntervals.intentAt A y D.hub = true ∧
        PlanarIntervals.intentAt A z D.hub = true) := by
      rintro ⟨hhy, hhz⟩
      have hhx : PlanarIntervals.intentAt A x D.hub = true := by
        rw [hx_and]; exact Bool.and_eq_true_iff.mpr ⟨hhy, hhz⟩
      rw [hhx] at hx_nhub; cases hx_nhub
    have hmin_ge2 : 2 ≤ setMinDist D (PlanarIntervals.intentAt A x) := by
      cases hhy : PlanarIntervals.intentAt A y D.hub
      · have ⟨h1, h2⟩ := hstrict_min_of_proper y hyS' hm.1 hhy
        omega
      · cases hhz : PlanarIntervals.intentAt A z D.hub
        · have ⟨h1, h2⟩ := hstrict_min_of_proper z hzS' hm.2.1 hhz
          omega
        · exfalso; exact hnot_both_hub ⟨hhy, hhz⟩
    let d := setMinDist D (PlanarIntervals.intentAt A x) - 1
    have hd_leaf : d ≤ treeDist t (D.leaf k) D.hub :=
      Nat.le_trans (by omega : d ≤ setArmMaxDist D k (PlanarIntervals.intentAt A x))
        (setArmMaxDist_le_leaf D k _)
    obtain ⟨v_prev, hv_arm, hv_dist⟩ := exists_onArm_at_dist D k hd_leaf
    have hmem_prev : ∀ u, S' u = true → le x u = true → PlanarIntervals.intentAt A u v_prev = true := by
      intro u huS' hxu
      have hcoord_le : armCoord A D k x ≤ armCoord A D k u := armCoord_mono A D k hxu
      have hmax_le : setArmMaxDist D k (PlanarIntervals.intentAt A x) ≤
          setArmMaxDist D k (PlanarIntervals.intentAt A u) := hcoord_le
      cases hhu : PlanarIntervals.intentAt A u D.hub
      · obtain ⟨_, hlt_min⟩ := hstrict_min_of_proper u huS' hxu hhu
        have hu_pos : 1 ≤ armCoord A D k u := Nat.le_trans hx_pos hcoord_le
        obtain ⟨_, _, _, hu_iff⟩ :=
          openArm_spec_of_maxDist_pos D (intentAt_isTreeConvexSet hconv u) hhu hu_pos
        exact (hu_iff v_prev).mpr ⟨hv_arm, by omega, by omega⟩
      · exact (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv u) hhu k hv_arm).mpr
          (by omega)
    have hvy := hmem_prev y hyS' hm.1
    have hvz := hmem_prev z hzS' hm.2.1
    have hvx : PlanarIntervals.intentAt A x v_prev = true := by
      rw [hx_and]; exact Bool.and_eq_true_iff.mpr ⟨hvy, hvz⟩
    have hvx_ge := ((hx_mem_iff v_prev).mp hvx).2.1
    omega
  have hPEO_S' := hIH S' hlen_lt hS'_ne htop_S' hmeet_S'
  -- Now peel `x` either at the end (if universally comparable in `S`) or at the head:
  by_cases hall_ge : ∀ w, S w = true → le x w = true
  · refine hasPEOSandwichOn_snoc_coordMin hx_S ?_ hPEO_S'
    intro w hwS hne
    unfold PlanarIntervals.posetComp
    exact Bool.or_eq_true_iff.mpr
      (Or.inl ((PlanarIntervals.posetLt_iff le x w).mpr ⟨hall_ge w hwS, hne.symm⟩))
  · have hex_nle : ∃ w₀, S w₀ = true ∧ le x w₀ = false := by
      apply Classical.byContradiction
      intro hno
      apply hall_ge
      intro w hwS
      cases hxw : le x w
      · exact False.elim (hno ⟨w, hwS, hxw⟩)
      · rfl
    obtain ⟨w₀, hw₀_S, hw₀_nle⟩ := hex_nle
    -- Verify `isCoordMin le S (armCoord A D k) u = true` simultaneously for `x` and all `u ≤ x` in `S`:
    have hcoordMin_below : ∀ u, S u = true → le u x = true →
        isCoordMin le S (armCoord A D k) u = true := by
      intro u huS hux
      have hu_sub_x := (PlanarIntervals.intentPosetLe_iff A u x).mp hux
      have hu_nhub : PlanarIntervals.intentAt A u D.hub = false := by
        cases h : PlanarIntervals.intentAt A u D.hub
        · rfl
        · rw [hu_sub_x D.hub h] at hx_nhub; cases hx_nhub
      have hmin_ge : setMinDist D (PlanarIntervals.intentAt A x) ≤
          setMinDist D (PlanarIntervals.intentAt A u) :=
        setMinDist_anti D (hS_ne u huS) hu_sub_x
      obtain ⟨c_u, hc_u⟩ := hS_ne u huS
      have hc_u_k : onArm D k c_u := ((hx_mem_iff c_u).mp (hu_sub_x c_u hc_u)).1
      have hu_pos : 1 ≤ armCoord A D k u :=
        Nat.le_trans (Nat.le_trans hx_min_pos ((hx_mem_iff c_u).mp (hu_sub_x c_u hc_u)).2.1)
          (le_setArmMaxDist D k _ hc_u_k hc_u)
      obtain ⟨_, _, _, hu_iff⟩ :=
        openArm_spec_of_maxDist_pos D (intentAt_isTreeConvexSet hconv u) hu_nhub hu_pos
      refine (isCoordMin_iff le S (armCoord A D k) u).mpr ⟨huS, fun w hwS hkw => ?_⟩
      have hw_pos : 1 ≤ armCoord A D k w := Nat.le_trans hu_pos hkw
      apply (PlanarIntervals.intentPosetLe_iff A u w).mpr
      cases hhw : PlanarIntervals.intentAt A w D.hub
      · have hw_P : P w = true := by
          dsimp only [P]; rw [hwS, hhw, decide_eq_true hw_pos]; rfl
        have hsc : score w ≤ score x :=
          hx_max w (List.mem_filter.mpr ⟨PlanarIntervals.mem_finList w, hw_P⟩)
        have hmin_wx : setMinDist D (PlanarIntervals.intentAt A w) ≤
            setMinDist D (PlanarIntervals.intentAt A x) := by
          rcases (lex_le_iff (hcoord_lt_B w) (hcoord_lt_B x)).mp hsc with hlt | ⟨heq, _⟩ <;> omega
        obtain ⟨_, _, _, hw_iff⟩ :=
          openArm_spec_of_maxDist_pos D (intentAt_isTreeConvexSet hconv w) hhw hw_pos
        intro v hv
        obtain ⟨hvk, hv1, hv2⟩ := (hu_iff v).mp hv
        exact (hw_iff v).mpr ⟨hvk, by omega, Nat.le_trans hv2 hkw⟩
      · intro v hv
        obtain ⟨hvk, _, hv2⟩ := (hu_iff v).mp hv
        exact (hub_convex_mem_iff D (intentAt_isTreeConvexSet hconv w) hhw k hvk).mpr
          (Nat.le_trans hv2 hkw)
    -- Minimum of `{u ∈ S : posetLt le x u = true}`:
    let U_above (u : PlanarIntervals.IntentIdx A) : Bool := S u && PlanarIntervals.posetLt le x u
    have htop_above : U_above top = true :=
      Bool.and_eq_true_iff.mpr ⟨htop_S,
        (PlanarIntervals.posetLt_iff le x top).mpr ⟨htop_le x, hx_ne_top⟩⟩
    have hU_closed : ∀ y z m, U_above y = true → U_above z = true →
        PlanarIntervals.IsMeetOf le y z m → U_above m = true := by
      intro y z m hyU hzU hm
      obtain ⟨hyS, hxy_lt⟩ := Bool.and_eq_true_iff.mp hyU
      obtain ⟨hzS, hxz_lt⟩ := Bool.and_eq_true_iff.mp hzU
      obtain ⟨hxy, hne_xy⟩ := (PlanarIntervals.posetLt_iff le x y).mp hxy_lt
      obtain ⟨hxz, hne_xz⟩ := (PlanarIntervals.posetLt_iff le x z).mp hxz_lt
      have hxm : le x m = true := hm.2.2 x hxy hxz
      obtain ⟨cx, hcx⟩ := hS_ne x hx_S
      have hm_ne : ∃ c, PlanarIntervals.intentAt A m c = true :=
        ⟨cx, (PlanarIntervals.intentPosetLe_iff A x m).mp hxm cx hcx⟩
      have hm_S' : S' m = true := hmeet_S' y z m
        (Bool.and_eq_true_iff.mpr ⟨hyS, decide_eq_true hne_xy.symm⟩)
        (Bool.and_eq_true_iff.mpr ⟨hzS, decide_eq_true hne_xz.symm⟩) hm hm_ne
      obtain ⟨hmS, hne_mx_b⟩ := Bool.and_eq_true_iff.mp hm_S'
      exact Bool.and_eq_true_iff.mpr ⟨hmS,
        (PlanarIntervals.posetLt_iff le x m).mpr ⟨hxm, (of_decide_eq_true hne_mx_b).symm⟩⟩
    obtain ⟨M, hM_U, hM_min⟩ := exists_min_of_meetClosed A U_above ⟨top, htop_above⟩ hU_closed
    obtain ⟨hMS, hxM_lt⟩ := Bool.and_eq_true_iff.mp hM_U
    refine hasPEOSandwichOn_cons_coordMin hp (fun c _ _ hle => armCoord_mono A D c hle)
      hx_S hMS hxM_lt
      (hcoordMin_below x hx_S (hp.refl x))
      (fun c hck => ?_)
      (fun u huS hux_lt => hcoordMin_below u huS ((PlanarIntervals.posetLt_iff le u x).mp hux_lt).1)
      (fun u huS hxu_lt => hM_min u (Bool.and_eq_true_iff.mpr ⟨huS, hxu_lt⟩))
      hPEO_S'
    cases hcm : isCoordMin le S (armCoord A D c) x
    · rfl
    · exfalso
      have hle_w₀ := ((isCoordMin_iff le S (armCoord A D c) x).mp hcm).2 w₀ hw₀_S
        (by change setArmMaxDist D c (PlanarIntervals.intentAt A x) ≤ _; rw [hx_other_zero c hck]; exact Nat.zero_le _)
      rw [hle_w₀] at hw₀_nle; cases hw₀_nle

/-- **Branch 2 Peeling Step (`hub_peel_step`)**:
    When every intent in `S` contains `D.hub`, `2 ≤ |S|`, and `¬ HasHubCrown A D`, either the
    minimum `b = min S` is strictly minimal on some coordinate (peeled via
    `hasPEOSandwichOn_snoc_coordMin`), or crown-freeness yields a 1-axis maximal ray above `b`
    whose tip `x` peels via `hasPEOSandwichOn_cons_coordMin`. -/
private theorem hub_peel_step {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t) (hconv : IsRowTreeConvex A t)
    (hnocrown : ¬ HasHubCrown A D)
    {top : PlanarIntervals.IntentIdx A}
    (htop_eq : PlanarIntervals.intentAt A top = fun _ => true)
    {S : PlanarIntervals.IntentIdx A → Bool}
    (hhub_all : ∀ u, S u = true → PlanarIntervals.intentAt A u D.hub = true)
    (htop_S : S top = true)
    (hlen2 : 2 ≤ ((PlanarIntervals.finList _).filter S).length)
    (hmeet : ∀ y z m, S y = true → S z = true →
      PlanarIntervals.IsMeetOf (PlanarIntervals.intentPosetLe A) y z m →
      (∃ c : Fin nC, PlanarIntervals.intentAt A m c = true) → S m = true)
    (hIH : ∀ S' : PlanarIntervals.IntentIdx A → Bool,
      ((PlanarIntervals.finList _).filter S').length <
        ((PlanarIntervals.finList _).filter S).length →
      (∀ u, S' u = true → ∃ c : Fin nC, PlanarIntervals.intentAt A u c = true) →
      S' top = true →
      (∀ y z m, S' y = true → S' z = true →
        PlanarIntervals.IsMeetOf (PlanarIntervals.intentPosetLe A) y z m →
        (∃ c : Fin nC, PlanarIntervals.intentAt A m c = true) → S' m = true) →
      HasPEOSandwichOn S'
        (coordMinEnv (PlanarIntervals.intentPosetLe A) (armCoord A D) S')
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) :
    HasPEOSandwichOn S
      (coordMinEnv (PlanarIntervals.intentPosetLe A) (armCoord A D) S)
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) := by
  let le := PlanarIntervals.intentPosetLe A
  have hp := PlanarIntervals.intentPoset_isPoset A
  have htop_le : ∀ u, le u top = true := fun u =>
    (PlanarIntervals.intentPosetLe_iff A u top).mpr (fun c _ => by rw [htop_eq])
  have hle_hub_iff : ∀ u w, S u = true → S w = true →
      (le u w = true ↔ ∀ c : Fin 3, armCoord A D c u ≤ armCoord A D c w) := by
    intro u w huS hwS
    rw [PlanarIntervals.intentPosetLe_iff A u w]
    exact hub_convex_sub_iff D (intentAt_isTreeConvexSet hconv u) (intentAt_isTreeConvexSet hconv w)
      (hhub_all u huS) (hhub_all w hwS)
  have heq_hub_iff : ∀ u w, S u = true → S w = true →
      (u = w ↔ ∀ c : Fin 3, armCoord A D c u = armCoord A D c w) := by
    intro u w huS hwS
    constructor
    · rintro rfl; exact fun _ => rfl
    · intro hall
      exact hp.antisymm u w
        ((hle_hub_iff u w huS hwS).mpr (fun c => Nat.le_of_eq (hall c)))
        ((hle_hub_iff w u hwS huS).mpr (fun c => Nat.le_of_eq (hall c).symm))
  have hmeet_uncond : ∀ y z m, S y = true → S z = true →
      PlanarIntervals.IsMeetOf le y z m → S m = true ∧
      (∀ c : Fin 3, armCoord A D c m = Nat.min (armCoord A D c y) (armCoord A D c z)) := by
    intro y z m hyS hzS hm
    obtain ⟨m', hm'_eq, hm'_meet⟩ := exists_intent_rowAnd A y z
    have hmm' : m = m' := isMeetOf_unique hp hm hm'_meet
    have hm_hub : PlanarIntervals.intentAt A m D.hub = true := by
      rw [hmm', hm'_eq]
      exact Bool.and_eq_true_iff.mpr ⟨hhub_all y hyS, hhub_all z hzS⟩
    have hmS : S m = true := hmeet y z m hyS hzS hm ⟨D.hub, hm_hub⟩
    refine ⟨hmS, fun c => ?_⟩
    rw [hmm']; unfold armCoord; rw [hm'_eq]
    exact hub_convex_rowAnd_armMaxDist D
      (intentAt_isTreeConvexSet hconv y) (intentAt_isTreeConvexSet hconv z)
      (hhub_all y hyS) (hhub_all z hzS) c
  obtain ⟨b, hbS, hb_min⟩ := exists_min_of_meetClosed A S ⟨top, htop_S⟩
    (fun y z m hyS hzS hm => (hmeet_uncond y z m hyS hzS hm).1)
  have hb_coord_le : ∀ w, S w = true → ∀ c : Fin 3, armCoord A D c b ≤ armCoord A D c w :=
    fun w hwS c => (hle_hub_iff b w hbS hwS).mp (hb_min w hwS) c
  obtain ⟨u₁, hu₁_S, hu₁_ne_b⟩ := exists_ne_of_filter_ge_two S b hlen2
  have hb_ne_top : b ≠ top := fun hbt => by
    subst hbt
    exact hu₁_ne_b (hp.antisymm u₁ b (htop_le u₁) (hb_min u₁ hu₁_S))
  -- Subcase 2a: `b` is strictly minimal on at least one coordinate `c`:
  by_cases hstrict_b : ∃ c : Fin 3, ∀ z, S z = true → z ≠ b → armCoord A D c b < armCoord A D c z
  · obtain ⟨c, hc_strict⟩ := hstrict_b
    let S' (u : PlanarIntervals.IntentIdx A) : Bool := S u && decide (u ≠ b)
    have hlen_lt : ((PlanarIntervals.finList _).filter S').length <
        ((PlanarIntervals.finList _).filter S).length :=
      PlanarIntervals.filter_length_lt_of_strict
        (fun u hu => (Bool.and_eq_true_iff.mp hu).1)
        (PlanarIntervals.mem_finList b) (by dsimp [S']; simp) hbS
    have hPEO_S' := hIH S' hlen_lt
      (fun u hu => ⟨D.hub, hhub_all u (Bool.and_eq_true_iff.mp hu).1⟩)
      (Bool.and_eq_true_iff.mpr ⟨htop_S, decide_eq_true hb_ne_top.symm⟩)
      (fun y z m hyS' hzS' hm _ => by
        obtain ⟨hyS, hy_ne⟩ := Bool.and_eq_true_iff.mp hyS'
        obtain ⟨hzS, hz_ne⟩ := Bool.and_eq_true_iff.mp hzS'
        obtain ⟨hmS, hm_coord⟩ := hmeet_uncond y z m hyS hzS hm
        have hy_gt := hc_strict y hyS (of_decide_eq_true hy_ne)
        have hz_gt := hc_strict z hzS (of_decide_eq_true hz_ne)
        have hm_gt : armCoord A D c b < armCoord A D c m := by
          rw [hm_coord c]; simp only [Nat.min_def]; split <;> omega
        exact Bool.and_eq_true_iff.mpr ⟨hmS, decide_eq_true (fun heq => by subst heq; omega)⟩)
    refine hasPEOSandwichOn_snoc_coordMin hbS ?_ hPEO_S'
    intro w hwS hne
    unfold PlanarIntervals.posetComp
    exact Bool.or_eq_true_iff.mpr
      (Or.inl ((PlanarIntervals.posetLt_iff le b w).mpr ⟨hb_min w hwS, hne.symm⟩))
  · -- Subcase 2b: on every coordinate `c`, there exists `y_c ∈ S \ {b}` with `armCoord c y_c = armCoord c b`:
    have hex_eq_b : ∀ c : Fin 3, ∃ y, S y = true ∧ y ≠ b ∧ armCoord A D c y = armCoord A D c b := by
      intro c
      apply Classical.byContradiction
      intro hno
      refine hstrict_b ⟨c, fun z hzS hzne => ?_⟩
      have hle := hb_coord_le z hzS c
      by_cases heq : armCoord A D c z = armCoord A D c b
      · exact False.elim (hno ⟨z, hzS, hzne, heq⟩)
      · omega
    let HasFace (c₀ c₁ c₂ : Fin 3) : Prop :=
      ∃ w, S w = true ∧ armCoord A D c₀ w = armCoord A D c₀ b ∧
        armCoord A D c₁ b < armCoord A D c₁ w ∧ armCoord A D c₂ b < armCoord A D c₂ w
    have hnot_all_faces : ¬ (HasFace arm0 arm1 arm2 ∧ HasFace arm1 arm2 arm0 ∧ HasFace arm2 arm0 arm1) := by
      rintro ⟨⟨w₀, hw₀S, h00, h01, h02⟩, ⟨w₁, hw₁S, h11, h12, h10⟩, ⟨w₂, hw₂S, h22, h20, h21⟩⟩
      exact hnocrown ⟨w₀, w₁, w₂,
        hhub_all w₀ hw₀S, hhub_all w₁ hw₁S, hhub_all w₂ hw₂S,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hex_perm : ∃ c₀ c₁' c₂' : Fin 3,
        (∀ c : Fin 3, c = c₀ ∨ c = c₁' ∨ c = c₂') ∧
        c₀ ≠ c₁' ∧ c₀ ≠ c₂' ∧ c₁' ≠ c₂' ∧ ¬ HasFace c₀ c₁' c₂' := by
      by_cases hf0 : HasFace arm0 arm1 arm2
      · by_cases hf1 : HasFace arm1 arm2 arm0
        · have hf2 : ¬ HasFace arm2 arm0 arm1 := fun h => hnot_all_faces ⟨hf0, hf1, h⟩
          refine ⟨arm2, arm0, arm1, fun c => ?_, by decide, by decide, by decide, hf2⟩
          rcases fin3_cases c with rfl | rfl | rfl <;> simp
        · refine ⟨arm1, arm2, arm0, fun c => ?_, by decide, by decide, by decide, hf1⟩
          rcases fin3_cases c with rfl | rfl | rfl <;> simp
      · refine ⟨arm0, arm1, arm2, fin3_cases, by decide, by decide, by decide, hf0⟩
    obtain ⟨c₀, c₁', c₂', hcov3', hc01', hc02', hc12', hnoFace'⟩ := hex_perm
    obtain ⟨y₀, hy₀_S, hy₀_ne_b, hy₀_c₀⟩ := hex_eq_b c₀
    -- Orient `(c₁, c₂)` from `(c₁', c₂')` so `y₀` moves strictly along `c₁` and stays at `b` on `c₂`:
    have hex_orient : ∃ c₁ c₂ : Fin 3,
        (∀ c : Fin 3, c = c₀ ∨ c = c₁ ∨ c = c₂) ∧
        c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧ ¬ HasFace c₀ c₁ c₂ ∧
        armCoord A D c₁ b < armCoord A D c₁ y₀ ∧ armCoord A D c₂ y₀ = armCoord A D c₂ b := by
      have hy₀_ge1 := hb_coord_le y₀ hy₀_S c₁'
      have hy₀_ge2 := hb_coord_le y₀ hy₀_S c₂'
      by_cases hgt1 : armCoord A D c₁' b < armCoord A D c₁' y₀
      · have heq2 : armCoord A D c₂' y₀ = armCoord A D c₂' b := by
          by_cases hgt2 : armCoord A D c₂' b < armCoord A D c₂' y₀
          · exact False.elim (hnoFace' ⟨y₀, hy₀_S, hy₀_c₀, hgt1, hgt2⟩)
          · omega
        exact ⟨c₁', c₂', hcov3', hc01', hc02', hc12', hnoFace', hgt1, heq2⟩
      · have heq1 : armCoord A D c₁' y₀ = armCoord A D c₁' b := by omega
        have hgt2 : armCoord A D c₂' b < armCoord A D c₂' y₀ := by
          apply Classical.byContradiction
          intro hngt2
          have heq2 : armCoord A D c₂' y₀ = armCoord A D c₂' b := by omega
          refine hy₀_ne_b ((heq_hub_iff y₀ b hy₀_S hbS).mpr (fun c => ?_))
          rcases hcov3' c with rfl | rfl | rfl
          · exact hy₀_c₀
          · exact heq1
          · exact heq2
        refine ⟨c₂', c₁', fun c => ?_, hc02', hc01', hc12'.symm,
          fun ⟨w, hwS, hw0, hw2, hw1⟩ => hnoFace' ⟨w, hwS, hw0, hw1, hw2⟩, hgt2, heq1⟩
        rcases hcov3' c with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    obtain ⟨c₁, c₂, hcov3, hc01, hc02, hc12, hnoFace, hy₀_c₁, hy₀_c₂⟩ := hex_orient
    -- Pick `x` maximizing `armCoord c₁` on the ray `{w ∈ S : r_{c₀} = r_{c₀}(b) ∧ r_{c₂} = r_{c₂}(b) ∧ r_{c₁} > r_{c₁}(b)}`:
    let P_ray (w : PlanarIntervals.IntentIdx A) : Bool :=
      S w && decide (armCoord A D c₀ w = armCoord A D c₀ b) &&
      decide (armCoord A D c₂ w = armCoord A D c₂ b) &&
      decide (armCoord A D c₁ b < armCoord A D c₁ w)
    let L_ray := (PlanarIntervals.finList _).filter P_ray
    have hy₀_ray : P_ray y₀ = true := by
      dsimp only [P_ray]
      rw [hy₀_S, decide_eq_true hy₀_c₀, decide_eq_true hy₀_c₂, decide_eq_true hy₀_c₁]; rfl
    have hLray_ne : L_ray ≠ [] := by
      intro hemp
      have hm : y₀ ∈ L_ray := List.mem_filter.mpr ⟨PlanarIntervals.mem_finList y₀, hy₀_ray⟩
      rw [hemp] at hm; nomatch hm
    obtain ⟨x, hx_mem, hx_max⟩ := PlanarIntervals.exists_argmax_list (armCoord A D c₁) hLray_ne
    have hx_ray : P_ray x = true := (List.mem_filter.mp hx_mem).2
    simp only [P_ray, Bool.and_eq_true, decide_eq_true_eq] at hx_ray
    obtain ⟨⟨⟨hx_S, hx_c₀⟩, hx_c₂⟩, hx_c₁⟩ := hx_ray
    -- Witness `y₁ ∈ S \ {b}` with `armCoord c₁ y₁ = armCoord c₁ b`:
    obtain ⟨y₁, hy₁_S, hy₁_ne_b, hy₁_c₁⟩ := hex_eq_b c₁
    have hx_nle_y₁ : le x y₁ = false := by
      cases h : le x y₁
      · rfl
      · exfalso
        have hle1 := (hle_hub_iff x y₁ hx_S hy₁_S).mp h c₁
        omega
    have hx_ne_top : x ≠ top := fun hxt => by
      have hle_top : le y₁ x = true := hxt ▸ htop_le y₁
      have hy₁_le_x := (hle_hub_iff y₁ x hy₁_S hx_S).mp hle_top
      refine hy₁_ne_b ((heq_hub_iff y₁ b hy₁_S hbS).mpr (fun c => ?_))
      have hge := hb_coord_le y₁ hy₁_S c
      have hle := hy₁_le_x c
      rcases hcov3 c with rfl | rfl | rfl
      · omega
      · exact hy₁_c₁
      · omega
    let S' (u : PlanarIntervals.IntentIdx A) : Bool := S u && decide (u ≠ x)
    have hlen_lt : ((PlanarIntervals.finList _).filter S').length <
        ((PlanarIntervals.finList _).filter S).length :=
      PlanarIntervals.filter_length_lt_of_strict
        (fun u hu => (Bool.and_eq_true_iff.mp hu).1)
        (PlanarIntervals.mem_finList x) (by dsimp [S']; simp) hx_S
    -- Meet-closure of `S'`:
    have hmeet_S' : ∀ y z m, S' y = true → S' z = true →
        PlanarIntervals.IsMeetOf le y z m → S' m = true := by
      intro y z m hyS' hzS' hm
      obtain ⟨hyS, hy_ne_b⟩ := Bool.and_eq_true_iff.mp hyS'
      obtain ⟨hzS, hz_ne_b⟩ := Bool.and_eq_true_iff.mp hzS'
      obtain ⟨hmS, hm_coord⟩ := hmeet_uncond y z m hyS hzS hm
      refine Bool.and_eq_true_iff.mpr ⟨hmS, decide_eq_true ?_⟩
      intro hmx
      rw [hmx] at hm hm_coord
      have hray_contradiction : ∀ u, S u = true → u ≠ x → le x u = true →
          armCoord A D c₀ u = armCoord A D c₀ b → False := by
        intro u huS hu_ne hxu hu_c₀
        have hu_c₁ : armCoord A D c₁ b < armCoord A D c₁ u :=
          Nat.lt_of_lt_of_le hx_c₁ ((hle_hub_iff x u hx_S huS).mp hxu c₁)
        have hu_c₂ : armCoord A D c₂ u = armCoord A D c₂ b := by
          have hge2 := hb_coord_le u huS c₂
          by_cases hgt2 : armCoord A D c₂ b < armCoord A D c₂ u
          · exact False.elim (hnoFace ⟨u, huS, hu_c₀, hu_c₁, hgt2⟩)
          · omega
        have hu_ray : P_ray u = true := by
          dsimp only [P_ray]
          rw [huS, decide_eq_true hu_c₀, decide_eq_true hu_c₂, decide_eq_true hu_c₁]; rfl
        have hle_max : armCoord A D c₁ u ≤ armCoord A D c₁ x :=
          hx_max u (List.mem_filter.mpr ⟨PlanarIntervals.mem_finList u, hu_ray⟩)
        have hge_max : armCoord A D c₁ x ≤ armCoord A D c₁ u :=
          (hle_hub_iff x u hx_S huS).mp hxu c₁
        refine hu_ne ((heq_hub_iff u x huS hx_S).mpr (fun c => ?_))
        rcases hcov3 c with rfl | rfl | rfl
        · omega
        · omega
        · omega
      have hmin_c₀ := hm_coord c₀
      rw [hx_c₀] at hmin_c₀
      have hy_ge0 := hb_coord_le y hyS c₀
      have hz_ge0 := hb_coord_le z hzS c₀
      by_cases hy0 : armCoord A D c₀ y = armCoord A D c₀ b
      · exact hray_contradiction y hyS (of_decide_eq_true hy_ne_b) hm.1 hy0
      · have hz0 : armCoord A D c₀ z = armCoord A D c₀ b := by
          simp only [Nat.min_def] at hmin_c₀; split at hmin_c₀ <;> omega
        exact hray_contradiction z hzS (of_decide_eq_true hz_ne_b) hm.2.1 hz0
    have hPEO_S' := hIH S' hlen_lt
      (fun u hu => ⟨D.hub, hhub_all u (Bool.and_eq_true_iff.mp hu).1⟩)
      (Bool.and_eq_true_iff.mpr ⟨htop_S, decide_eq_true hx_ne_top.symm⟩)
      (fun y z m hyS' hzS' hm _ => hmeet_S' y z m hyS' hzS' hm)
    -- `isCoordMin le S (armCoord A D c₁) u = true` for `x` and all `u ≤ x` in `S`:
    have hcoordMin_below : ∀ u, S u = true → le u x = true →
        isCoordMin le S (armCoord A D c₁) u = true := by
      intro u huS hux
      have hu_c₀ : armCoord A D c₀ u ≤ armCoord A D c₀ b := by
        rw [← hx_c₀]; exact (hle_hub_iff u x huS hx_S).mp hux c₀
      have hu_c₂ : armCoord A D c₂ u ≤ armCoord A D c₂ b := by
        rw [← hx_c₂]; exact (hle_hub_iff u x huS hx_S).mp hux c₂
      refine (isCoordMin_iff le S (armCoord A D c₁) u).mpr ⟨huS, fun w hwS h1w => ?_⟩
      refine (hle_hub_iff u w huS hwS).mpr (fun c => ?_)
      rcases hcov3 c with heq | heq | heq
      · rw [heq]; exact Nat.le_trans hu_c₀ (hb_coord_le w hwS c₀)
      · rw [heq]; exact h1w
      · rw [heq]; exact Nat.le_trans hu_c₂ (hb_coord_le w hwS c₂)
    -- Minimum of `{u ∈ S : posetLt le x u = true}`:
    let U_above (u : PlanarIntervals.IntentIdx A) : Bool := S u && PlanarIntervals.posetLt le x u
    have htop_above : U_above top = true :=
      Bool.and_eq_true_iff.mpr ⟨htop_S,
        (PlanarIntervals.posetLt_iff le x top).mpr ⟨htop_le x, hx_ne_top⟩⟩
    have hU_closed : ∀ y z m, U_above y = true → U_above z = true →
        PlanarIntervals.IsMeetOf le y z m → U_above m = true := by
      intro y z m hyU hzU hm
      obtain ⟨hyS, hxy_lt⟩ := Bool.and_eq_true_iff.mp hyU
      obtain ⟨hzS, hxz_lt⟩ := Bool.and_eq_true_iff.mp hzU
      obtain ⟨hxy, hne_xy⟩ := (PlanarIntervals.posetLt_iff le x y).mp hxy_lt
      obtain ⟨hxz, hne_xz⟩ := (PlanarIntervals.posetLt_iff le x z).mp hxz_lt
      have hxm : le x m = true := hm.2.2 x hxy hxz
      have hm_S' : S' m = true := hmeet_S' y z m
        (Bool.and_eq_true_iff.mpr ⟨hyS, decide_eq_true hne_xy.symm⟩)
        (Bool.and_eq_true_iff.mpr ⟨hzS, decide_eq_true hne_xz.symm⟩) hm
      obtain ⟨hmS, hne_mx_b⟩ := Bool.and_eq_true_iff.mp hm_S'
      exact Bool.and_eq_true_iff.mpr ⟨hmS,
        (PlanarIntervals.posetLt_iff le x m).mpr ⟨hxm, (of_decide_eq_true hne_mx_b).symm⟩⟩
    obtain ⟨M, hM_U, hM_min⟩ := exists_min_of_meetClosed A U_above ⟨top, htop_above⟩ hU_closed
    obtain ⟨hMS, hxM_lt⟩ := Bool.and_eq_true_iff.mp hM_U
    refine hasPEOSandwichOn_cons_coordMin hp (fun c _ _ hle => armCoord_mono A D c hle)
      hx_S hMS hxM_lt
      (hcoordMin_below x hx_S (hp.refl x))
      (fun c hcc₁ => ?_)
      (fun u huS hux_lt => hcoordMin_below u huS ((PlanarIntervals.posetLt_iff le u x).mp hux_lt).1)
      (fun u huS hxu_lt => hM_min u (Bool.and_eq_true_iff.mpr ⟨huS, hxu_lt⟩))
      hPEO_S'
    cases hcm : isCoordMin le S (armCoord A D c) x
    · rfl
    · exfalso
      have hxc_le_y₁ : armCoord A D c x ≤ armCoord A D c y₁ := by
        rcases hcov3 c with heq | heq | heq
        · rw [heq, hx_c₀]; exact hb_coord_le y₁ hy₁_S c₀
        · exact absurd heq hcc₁
        · rw [heq, hx_c₂]; exact hb_coord_le y₁ hy₁_S c₂
      have hle_y₁ := ((isCoordMin_iff le S (armCoord A D c) x).mp hcm).2 y₁ hy₁_S hxc_le_y₁
      rw [hle_y₁] at hx_nle_y₁; cases hx_nle_y₁

/-- **Crown-Free implies PEO Sandwich (`crownFree_hasPEOSandwich`)**:
    Every row-tree-convex matrix `A` on a 3-leaf tree `D : ThreeLeafDecomp t` without an intent
    hub-crown admits a PEO chordal sandwich of its concept-intent poset `(IntentIdx A, intentPosetLe A)`. -/
theorem crownFree_hasPEOSandwich {nR nC : Nat} {t : NPCompleteness.FinRootedTree nC}
    (A : Fin nR → Fin nC → Bool) (D : ThreeLeafDecomp t)
    (hconv : IsRowTreeConvex A t) (hnocrown : ¬ HasHubCrown A D) :
    PlanarIntervals.HasPEOSandwich
      (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) := by
  let le := PlanarIntervals.intentPosetLe A
  have hp := PlanarIntervals.intentPoset_isPoset A
  have htop_int : PlanarIntervals.IsIntentOf A (fun _ => true) :=
    ⟨[], (fun _ hr => by cases hr), rfl⟩
  obtain ⟨top, htop_eq⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf A htop_int
  have htop_hub : PlanarIntervals.intentAt A top D.hub = true := by rw [htop_eq]
  -- Strong induction on `((finList _).filter S).length` for nonempty-intent meet-closed subsets:
  have main_ind : ∀ (N : Nat) (S : PlanarIntervals.IntentIdx A → Bool),
      ((PlanarIntervals.finList _).filter S).length ≤ N →
      (∀ u, S u = true → ∃ c : Fin nC, PlanarIntervals.intentAt A u c = true) →
      S top = true →
      (∀ y z m, S y = true → S z = true → PlanarIntervals.IsMeetOf le y z m →
        (∃ c : Fin nC, PlanarIntervals.intentAt A m c = true) → S m = true) →
      HasPEOSandwichOn S
        (coordMinEnv le (armCoord A D) S) (PlanarIntervals.posetComp le) := by
    intro N
    induction N with
    | zero =>
      intro S hlen _ _ _
      exact hasPEOSandwichOn_of_card_le_one S _ _ (Nat.le_trans hlen (Nat.zero_le 1))
    | succ N' ih =>
      intro S hlen hS_ne htop_S hmeet
      by_cases hle1 : ((PlanarIntervals.finList _).filter S).length ≤ 1
      · exact hasPEOSandwichOn_of_card_le_one S _ _ hle1
      · have hlen2 : 2 ≤ ((PlanarIntervals.finList _).filter S).length := by omega
        have hIH_step : ∀ S' : PlanarIntervals.IntentIdx A → Bool,
            ((PlanarIntervals.finList _).filter S').length <
              ((PlanarIntervals.finList _).filter S).length →
            (∀ u, S' u = true → ∃ c : Fin nC, PlanarIntervals.intentAt A u c = true) →
            S' top = true →
            (∀ y z m, S' y = true → S' z = true → PlanarIntervals.IsMeetOf le y z m →
              (∃ c : Fin nC, PlanarIntervals.intentAt A m c = true) → S' m = true) →
            HasPEOSandwichOn S'
              (coordMinEnv le (armCoord A D) S') (PlanarIntervals.posetComp le) :=
          fun S' hlt => ih S' (by omega)
        by_cases hex_nhub : ∃ u₀, S u₀ = true ∧ PlanarIntervals.intentAt A u₀ D.hub = false
        · obtain ⟨u₀, hu₀_S, hu₀_nhub⟩ := hex_nhub
          exact openArm_peel_step A D hconv htop_eq hS_ne htop_S hmeet hu₀_S hu₀_nhub hIH_step
        · have hhub_all : ∀ u, S u = true → PlanarIntervals.intentAt A u D.hub = true := by
            intro u huS
            cases h : PlanarIntervals.intentAt A u D.hub
            · exact False.elim (hex_nhub ⟨u, huS, h⟩)
            · rfl
          exact hub_peel_step A D hconv hnocrown htop_eq hhub_all htop_S hlen2 hmeet hIH_step
  -- Apply `main_ind` to `S₀ u := (finList nC).any (intentAt A u)` and peel `bot` if present:
  let S₀ (u : PlanarIntervals.IntentIdx A) : Bool :=
    (PlanarIntervals.finList nC).any (PlanarIntervals.intentAt A u)
  have hS₀_iff : ∀ u, S₀ u = true ↔ ∃ c : Fin nC, PlanarIntervals.intentAt A u c = true := by
    intro u; dsimp only [S₀]; rw [List.any_eq_true]
    exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨c, PlanarIntervals.mem_finList c, hc⟩⟩
  have hS₀_coord : HasPEOSandwichOn S₀
      (coordMinEnv le (armCoord A D) S₀) (PlanarIntervals.posetComp le) :=
    main_ind ((PlanarIntervals.finList _).filter S₀).length S₀ (Nat.le_refl _)
      (fun u hu => (hS₀_iff u).mp hu)
      ((hS₀_iff top).mpr ⟨D.hub, htop_hub⟩)
      (fun _ _ m _ _ _ hm_ne => (hS₀_iff m).mpr hm_ne)
  have hS₀_cover : HasPEOSandwichOn S₀
      (PlanarIntervals.posetCover le) (PlanarIntervals.posetComp le) :=
    hasPEOSandwichOn_mono
      (fun u v hu hv hne hcov =>
        (coordMinEnv_iff le (armCoord A D) S₀ u v).mpr
          ⟨hu, hv, hne, Or.inl (posetCover_imp_subCover hu hv hcov)⟩)
      hS₀_coord
  apply hasPEOSandwich_of_on_all
  by_cases hex_bot : ∃ bot : PlanarIntervals.IntentIdx A, S₀ bot = false
  · obtain ⟨bot, hbot_S₀⟩ := hex_bot
    have hbot_empty : ∀ c : Fin nC, PlanarIntervals.intentAt A bot c = false := by
      intro c
      cases h : PlanarIntervals.intentAt A bot c
      · rfl
      · have htrue : S₀ bot = true := (hS₀_iff bot).mpr ⟨c, h⟩
        rw [htrue] at hbot_S₀; cases hbot_S₀
    have hbot_min : ∀ u, le bot u = true := fun u =>
      (PlanarIntervals.intentPosetLe_iff A bot u).mpr
        (fun c hc => by rw [hbot_empty c] at hc; cases hc)
    have hS₀_eq : (fun u => (fun _ => true) u && decide (u ≠ bot)) = S₀ := by
      funext u
      apply Bool.eq_iff_iff.mpr
      rw [Bool.true_and, decide_eq_true_eq, hS₀_iff]
      constructor
      · intro hne
        apply Classical.byContradiction
        intro hno
        have hu_empty : ∀ c, PlanarIntervals.intentAt A u c = false := by
          intro c; cases h : PlanarIntervals.intentAt A u c
          · rfl
          · exact False.elim (hno ⟨c, h⟩)
        have hubot : le u bot = true :=
          (PlanarIntervals.intentPosetLe_iff A u bot).mpr
            (fun c hc => by rw [hu_empty c] at hc; cases hc)
        exact hne (hp.antisymm u bot hubot (hbot_min u))
      · rintro ⟨c, hc⟩ rfl
        rw [hbot_empty c] at hc; cases hc
    refine hasPEOSandwichOn_snoc_universal
      (S := fun _ => true) (b := bot) rfl (PlanarIntervals.posetComp_symm le)
      ?_ (by rw [hS₀_eq]; exact hS₀_cover)
    intro w _ hne
    unfold PlanarIntervals.posetComp
    exact Bool.or_eq_true_iff.mpr
      (Or.inl ((PlanarIntervals.posetLt_iff le bot w).mpr ⟨hbot_min w, hne.symm⟩))
  · have hall_S₀ : (fun _ : PlanarIntervals.IntentIdx A => true) = S₀ := by
      funext u
      cases h : S₀ u
      · exact False.elim (hex_bot ⟨u, h⟩)
      · rfl
    rw [hall_S₀]; exact hS₀_cover

/-! ### Part 3: Unconditional Small-Dimension Base Case & Chordal-Sandwich Transpose Duality -/

/-- Every matrix with at most `2` columns is vacuously row-interval (`π = Fin.val`), hence admits
    `MatrixChainBags` with no side-condition on row or column count. -/
theorem matrixChainBags_of_cols_le_two {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (hnC : nC ≤ 2) : NPCompleteness.MatrixChainBags A := by
  rw [npMatrixChainBags_iff_piMatrixChainBags]
  exact PlanarIntervals.rowInterval_hasChainBags
    ⟨Fin.val, fun _ _ h => Fin.ext h, fun _ _ _ j₃ h12 h23 _ _ => by
      have := j₃.isLt; omega⟩

/-- Dimension-free strengthening of `twoLeaf_rowTreeConvex_hasChainBags`: every row-tree-convex
    matrix on a host tree with `leafCount t ≤ 2` admits `MatrixChainBags` for ALL `(nR, nC)`. -/
theorem twoLeaf_rowTreeConvex_hasChainBags_any {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC)
    (hconv : IsRowTreeConvex A t) (hleaves : leafCount t ≤ 2) :
    NPCompleteness.MatrixChainBags A := by
  by_cases hnC : 2 ≤ nC
  · exact twoLeaf_rowTreeConvex_hasChainBags A t hnC hconv hleaves
  · exact matrixChainBags_of_cols_le_two A (by omega)

/-- Dimension-free strengthening of `twoLeaf_colTreeConvex_hasChainBags`: every column-tree-convex
    matrix on a host tree with `leafCount t ≤ 2` admits `MatrixChainBags` for ALL `(nR, nC)`. -/
theorem twoLeaf_colTreeConvex_hasChainBags_any {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nR)
    (hconv : IsColTreeConvex A t) (hleaves : leafCount t ≤ 2) :
    NPCompleteness.MatrixChainBags A := by
  rw [npMatrixChainBags_iff_piMatrixChainBags, ← PlanarIntervals.matrixChainBags_transpose_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags]
  exact twoLeaf_rowTreeConvex_hasChainBags_any (PlanarIntervals.transposeMatrix A) t hconv hleaves

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨b, hb, hfb⟩ => h.1 (hinj b a hfb ▸ hb), nodup_map_of_inj hinj h.2⟩

/-- Pulling back a chordal sandwich along an injective vertex map that preserves `G₁`-edges
    forward and reflects `G₂'`-edges backward preserves `HasChordalSandwich`. -/
theorem hasChordalSandwich_of_inj {n₁ n₂ : Nat}
    {G₁ G₂ : Fin n₁ → Fin n₁ → Bool} {G₁' G₂' : Fin n₂ → Fin n₂ → Bool}
    (φ : Fin n₁ → Fin n₂) (hinj : ∀ u v, φ u = φ v → u = v)
    (hG₁ : ∀ u v, u ≠ v → G₁ u v = true → G₁' (φ u) (φ v) = true)
    (hG₂ : ∀ u v, u ≠ v → G₂' (φ u) (φ v) = true → G₂ u v = true)
    (hsand : PlanarIntervals.HasChordalSandwich G₁' G₂') :
    PlanarIntervals.HasChordalSandwich G₁ G₂ := by
  obtain ⟨D', hirr', hsym', hch', hsub₁', hsub₂'⟩ := hsand
  refine ⟨fun u v => D' (φ u) (φ v),
    fun u => hirr' (φ u),
    fun u v => hsym' (φ u) (φ v),
    ?_,
    fun u v hne he => hsub₁' (φ u) (φ v) (fun h => hne (hinj u v h)) (hG₁ u v hne he),
    fun u v hne he => hG₂ u v hne (hsub₂' (φ u) (φ v) (fun h => hne (hinj u v h)) he)⟩
  intro cyc ⟨hlen, hnd, hedge⟩
  have hsc' : PlanarIntervals.SimpleCycle (fun u v => D' u v = true) (cyc.map φ) := by
    refine ⟨by rw [List.length_map]; exact hlen, nodup_map_of_inj hinj hnd, ?_⟩
    intro i hi
    have hi₀ : i < cyc.length := by rw [List.length_map] at hi; exact hi
    have hnx : PlanarIntervals.cycNext (cyc.map φ).length i =
        PlanarIntervals.cycNext cyc.length i := by rw [List.length_map]
    simp only [List.getElem_map, hnx]
    exact hedge i hi₀
  obtain ⟨i, j, hi', hj', hnc', hchord'⟩ := hch' (cyc.map φ) hsc'
  have hi : i < cyc.length := by rw [List.length_map] at hi'; exact hi'
  have hj : j < cyc.length := by rw [List.length_map] at hj'; exact hj'
  have hnc : PlanarIntervals.NonConsec cyc.length i j := by
    rw [List.length_map] at hnc'; exact hnc'
  simp only [List.getElem_map] at hchord'
  exact ⟨i, j, hi, hj, hnc, hchord'⟩

/-- Galois anti-isomorphism transfers `HasChordalSandwich` on the intent poset from `A` to `Aᵀ`. -/
theorem intentPoset_chordalSandwich_imp_transpose {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) :
    PlanarIntervals.HasChordalSandwich
      (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) →
    PlanarIntervals.HasChordalSandwich
      (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe (PlanarIntervals.transposeMatrix A)))
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe (PlanarIntervals.transposeMatrix A))) := by
  let AT := PlanarIntervals.transposeMatrix A
  have hATT : PlanarIntervals.transposeMatrix AT = A := rfl
  have hex : ∀ u : PlanarIntervals.IntentIdx AT,
      ∃ w : PlanarIntervals.IntentIdx A,
        PlanarIntervals.intentAt A w =
          PlanarIntervals.extentOf AT (PlanarIntervals.intentAt AT u) := by
    intro u
    have hI : PlanarIntervals.IsIntentOf A
        (PlanarIntervals.extentOf AT (PlanarIntervals.intentAt AT u)) := by
      rw [← hATT]
      exact PlanarIntervals.isIntentOf_transpose_extent AT (PlanarIntervals.intentAt AT u)
    obtain ⟨w, hw⟩ := PlanarIntervals.exists_intentIdx_of_isIntentOf A hI
    exact ⟨w, hw⟩
  let φ : PlanarIntervals.IntentIdx AT → PlanarIntervals.IntentIdx A :=
    fun u => Classical.choose (hex u)
  have hφ : ∀ u, PlanarIntervals.intentAt A (φ u) =
      PlanarIntervals.extentOf AT (PlanarIntervals.intentAt AT u) :=
    fun u => Classical.choose_spec (hex u)
  have hinj : ∀ u v, φ u = φ v → u = v := by
    intro u v heq
    have h1 := congrArg (PlanarIntervals.extentOf A)
      (by rw [← hφ u, heq, hφ v] :
        PlanarIntervals.extentOf AT (PlanarIntervals.intentAt AT u) =
          PlanarIntervals.extentOf AT (PlanarIntervals.intentAt AT v))
    change PlanarIntervals.extentOf (PlanarIntervals.transposeMatrix AT)
        (PlanarIntervals.extentOf AT (PlanarIntervals.intentAt AT u)) =
      PlanarIntervals.extentOf (PlanarIntervals.transposeMatrix AT)
        (PlanarIntervals.extentOf AT (PlanarIntervals.intentAt AT v)) at h1
    rw [PlanarIntervals.extentOf_transpose_extent AT (PlanarIntervals.intentAt_isIntentOf AT u),
        PlanarIntervals.extentOf_transpose_extent AT (PlanarIntervals.intentAt_isIntentOf AT v)] at h1
    exact PlanarIntervals.intentAt_inj AT h1
  refine hasChordalSandwich_of_inj φ hinj ?_ ?_
  · intro u v _ hcov
    unfold PlanarIntervals.posetCover at hcov ⊢
    rcases Bool.or_eq_true_iff.mp hcov with hdir | hdir
    · have hic : PlanarIntervals.IsIntentCover AT
          (PlanarIntervals.intentAt AT u) (PlanarIntervals.intentAt AT v) :=
        (PlanarIntervals.posetDirCover_intentPoset_iff AT u v).mp hdir
      have hic' : PlanarIntervals.IsIntentCover A
          (PlanarIntervals.intentAt A (φ v)) (PlanarIntervals.intentAt A (φ u)) := by
        rw [hφ v, hφ u]
        exact PlanarIntervals.isIntentCover_transpose_extent A hic
      exact Bool.or_eq_true_iff.mpr
        (Or.inr ((PlanarIntervals.posetDirCover_intentPoset_iff A (φ v) (φ u)).mpr hic'))
    · have hic : PlanarIntervals.IsIntentCover AT
          (PlanarIntervals.intentAt AT v) (PlanarIntervals.intentAt AT u) :=
        (PlanarIntervals.posetDirCover_intentPoset_iff AT v u).mp hdir
      have hic' : PlanarIntervals.IsIntentCover A
          (PlanarIntervals.intentAt A (φ u)) (PlanarIntervals.intentAt A (φ v)) := by
        rw [hφ u, hφ v]
        exact PlanarIntervals.isIntentCover_transpose_extent A hic
      exact Bool.or_eq_true_iff.mpr
        (Or.inl ((PlanarIntervals.posetDirCover_intentPoset_iff A (φ u) (φ v)).mpr hic'))
  · intro u v hne hcomp
    unfold PlanarIntervals.posetComp at hcomp ⊢
    rcases Bool.or_eq_true_iff.mp hcomp with hlt | hlt
    · obtain ⟨hle, _⟩ := (PlanarIntervals.posetLt_iff (PlanarIntervals.intentPosetLe A)
        (φ u) (φ v)).mp hlt
      have hsub : PlanarIntervals.BoolSub (PlanarIntervals.intentAt A (φ u))
          (PlanarIntervals.intentAt A (φ v)) :=
        (PlanarIntervals.intentPosetLe_iff A (φ u) (φ v)).mp hle
      rw [hφ u, hφ v] at hsub
      have hsubT : PlanarIntervals.BoolSub (PlanarIntervals.intentAt AT v)
          (PlanarIntervals.intentAt AT u) :=
        (PlanarIntervals.extentOf_sub_iff AT
          (PlanarIntervals.intentAt_isIntentOf AT v)
          (PlanarIntervals.intentAt_isIntentOf AT u)).mpr hsub
      have hleT : PlanarIntervals.intentPosetLe AT v u = true :=
        (PlanarIntervals.intentPosetLe_iff AT v u).mpr hsubT
      exact Bool.or_eq_true_iff.mpr
        (Or.inr ((PlanarIntervals.posetLt_iff (PlanarIntervals.intentPosetLe AT) v u).mpr
          ⟨hleT, hne.symm⟩))
    · obtain ⟨hle, _⟩ := (PlanarIntervals.posetLt_iff (PlanarIntervals.intentPosetLe A)
        (φ v) (φ u)).mp hlt
      have hsub : PlanarIntervals.BoolSub (PlanarIntervals.intentAt A (φ v))
          (PlanarIntervals.intentAt A (φ u)) :=
        (PlanarIntervals.intentPosetLe_iff A (φ v) (φ u)).mp hle
      rw [hφ v, hφ u] at hsub
      have hsubT : PlanarIntervals.BoolSub (PlanarIntervals.intentAt AT u)
          (PlanarIntervals.intentAt AT v) :=
        (PlanarIntervals.extentOf_sub_iff AT
          (PlanarIntervals.intentAt_isIntentOf AT u)
          (PlanarIntervals.intentAt_isIntentOf AT v)).mpr hsub
      have hleT : PlanarIntervals.intentPosetLe AT u v = true :=
        (PlanarIntervals.intentPosetLe_iff AT u v).mpr hsubT
      exact Bool.or_eq_true_iff.mpr
        (Or.inl ((PlanarIntervals.posetLt_iff (PlanarIntervals.intentPosetLe AT) u v).mpr
          ⟨hleT, hne⟩))

/-- `HasChordalSandwich` between `posetCover (intentPosetLe A)` and `posetComp (intentPosetLe A)`
    is invariant under matrix transposition. -/
theorem intentPoset_chordalSandwich_transpose_iff {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) :
    PlanarIntervals.HasChordalSandwich
      (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe (PlanarIntervals.transposeMatrix A)))
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe (PlanarIntervals.transposeMatrix A))) ↔
    PlanarIntervals.HasChordalSandwich
      (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) :=
  ⟨intentPoset_chordalSandwich_imp_transpose (PlanarIntervals.transposeMatrix A),
   intentPoset_chordalSandwich_imp_transpose A⟩

/-! ### Part 4: Exact 3-Leaf Dichotomy, Subdivided-Claw Sharpness, & Frontier Trilogy -/

/-- **Theorem 4c (Exact 5-Way Dichotomy on Any 3-Leaf Tree Decomposition)**:
    For every Boolean matrix `A : Fin nR → Fin nC → Bool` that is row-tree-convex on `t` with
    structural 3-leaf decomposition `D : ThreeLeafDecomp t`, the following five conditions are
    equivalent:
    1. `NPCompleteness.MatrixChainBags A`
    2. `PlanarIntervals.HasPEOSandwich (posetCover (intentPosetLe A)) (posetComp (intentPosetLe A))`
    3. `PlanarIntervals.HasChordalSandwich (posetCover (intentPosetLe A)) (posetComp (intentPosetLe A))`
    4. `¬ HasHubCrown A D`
    5. `¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c` -/
theorem threeLeafDecomp_rowTreeConvex_dichotomy {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) {t : NPCompleteness.FinRootedTree nC}
    (D : ThreeLeafDecomp t) (hconv : IsRowTreeConvex A t) :
    (NPCompleteness.MatrixChainBags A ↔
      PlanarIntervals.HasPEOSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) ∧
    (PlanarIntervals.HasPEOSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) ↔
      PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) ∧
    (PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) ↔
      ¬ HasHubCrown A D) ∧
    (¬ HasHubCrown A D ↔
      ¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c) := by
  have h12 : NPCompleteness.MatrixChainBags A ↔
      PlanarIntervals.HasPEOSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) := by
    rw [npMatrixChainBags_iff_piMatrixChainBags,
        PlanarIntervals.matrixChainBags_iff_intentPosetChainBags,
        PlanarIntervals.posetChainBags_iff_peo]
  have hpeo_imp_ch : PlanarIntervals.HasPEOSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) →
      PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) :=
    PlanarIntervals.hasPEOSandwich_imp_hasChordalSandwich
  have hch_imp_nc : PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) →
      ¬ HasHubCrown A D :=
    fun hch hcr => hubCrown_not_chordalSandwich A D hconv hcr hch
  have hnc_imp_peo : ¬ HasHubCrown A D →
      PlanarIntervals.HasPEOSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) :=
    crownFree_hasPEOSandwich A D hconv
  have h45 : ¬ HasHubCrown A D ↔
      ¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c :=
    not_congr (sixHole_iff_hubCrown A D hconv).symm
  exact ⟨h12,
    ⟨hpeo_imp_ch, fun hch => hnc_imp_peo (hch_imp_nc hch)⟩,
    ⟨hch_imp_nc, fun hnc => hpeo_imp_ch (hnc_imp_peo hnc)⟩,
    h45⟩

/-- **Main Theorem 1 (`leThreeLeaf_rowTreeConvex_dichotomy`)**:
    For EVERY host tree `t : FinRootedTree nC` with `leafCount t ≤ 3` and EVERY row-tree-convex
    matrix `A : Fin nR → Fin nC → Bool` on `t` (with NO dimension restrictions on `nR` or `nC`),
    the following four conditions are equivalent:
    1. `NPCompleteness.MatrixChainBags A`
    2. `PlanarIntervals.HasChordalSandwich (posetCover (intentPosetLe A)) (posetComp (intentPosetLe A))`
    3. `NPCompleteness.ChordalBipartite A`
    4. `¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c` (`C₆`-free) -/
theorem leThreeLeaf_rowTreeConvex_dichotomy {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC)
    (hconv : IsRowTreeConvex A t) (hleaves : leafCount t ≤ 3) :
    (NPCompleteness.MatrixChainBags A ↔
      PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) ∧
    (PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) ↔
      NPCompleteness.ChordalBipartite A) ∧
    (NPCompleteness.ChordalBipartite A ↔
      ¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c) := by
  have hcb_iff_no6 : NPCompleteness.ChordalBipartite A ↔
      ¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c :=
    threeLeaf_rowTreeConvex_chordalBipartite_iff_no_sixHole A t hconv hleaves
  by_cases hle2 : leafCount t ≤ 2
  · have hMCB : NPCompleteness.MatrixChainBags A :=
      twoLeaf_rowTreeConvex_hasChainBags_any A t hconv hle2
    have hCB : NPCompleteness.ChordalBipartite A :=
      twoLeaf_rowTreeConvex_chordalBipartite A t hconv hle2
    have hCS : PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) := by
      have hpeo : PlanarIntervals.HasPEOSandwich
          (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
          (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) := by
        rw [← PlanarIntervals.posetChainBags_iff_peo,
            ← PlanarIntervals.matrixChainBags_iff_intentPosetChainBags,
            ← npMatrixChainBags_iff_piMatrixChainBags]
        exact hMCB
      exact PlanarIntervals.hasPEOSandwich_imp_hasChordalSandwich hpeo
    exact ⟨⟨fun _ => hCS, fun _ => hMCB⟩, ⟨fun _ => hCB, fun _ => hCS⟩, hcb_iff_no6⟩
  · have heq3 : leafCount t = 3 := by omega
    obtain ⟨D⟩ := exists_threeLeafDecomp t heq3
    obtain ⟨h12, h23, h34, h45⟩ := threeLeafDecomp_rowTreeConvex_dichotomy A D hconv
    have hMCB_CS : NPCompleteness.MatrixChainBags A ↔
        PlanarIntervals.HasChordalSandwich
          (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
          (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) :=
      h12.trans h23
    have hCS_no6 : PlanarIntervals.HasChordalSandwich
          (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
          (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) ↔
        ¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c :=
      h34.trans h45
    exact ⟨hMCB_CS, hCS_no6.trans hcb_iff_no6.symm, hcb_iff_no6⟩

/-- **Main Theorem 2 (`leThreeLeaf_colTreeConvex_dichotomy`)**:
    Transpose-dual exact dichotomy for EVERY column-tree-convex matrix `A : Fin nR → Fin nC → Bool`
    on a row host tree `t : FinRootedTree nR` with `leafCount t ≤ 3`. -/
theorem leThreeLeaf_colTreeConvex_dichotomy {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nR)
    (hconv : IsColTreeConvex A t) (hleaves : leafCount t ≤ 3) :
    (NPCompleteness.MatrixChainBags A ↔
      PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) ∧
    (PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) ↔
      NPCompleteness.ChordalBipartite A) ∧
    (NPCompleteness.ChordalBipartite A ↔
      ¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c) := by
  let AT := PlanarIntervals.transposeMatrix A
  obtain ⟨h1T, h2T, _⟩ := leThreeLeaf_rowTreeConvex_dichotomy AT t hconv hleaves
  have hMCB_iff : NPCompleteness.MatrixChainBags AT ↔ NPCompleteness.MatrixChainBags A := by
    rw [npMatrixChainBags_iff_piMatrixChainBags, npMatrixChainBags_iff_piMatrixChainBags]
    exact PlanarIntervals.matrixChainBags_transpose_iff A
  have hCS_iff := intentPoset_chordalSandwich_transpose_iff A
  have hCB_iff := chordalBipartite_transpose_iff A
  have hcb_no6 := threeLeaf_colTreeConvex_chordalBipartite_iff_no_sixHole A t hconv hleaves
  exact ⟨hMCB_iff.symm.trans (h1T.trans hCS_iff),
    hCS_iff.symm.trans (h2T.trans hCB_iff),
    hcb_no6⟩

/-- **Corollary 4d (`subdividedClaw_rowTreeConvex_dichotomy`)**:
    Exact `MatrixChainBags ↔ HasChordalSandwich ↔ ChordalBipartite ↔ C₆-free` dichotomy on every
    canonical subdivided claw `S(a, b, c) = subdividedClawTree a b c` (`a, b, c ≥ 1`). -/
theorem subdividedClaw_rowTreeConvex_dichotomy {nR a b c : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (A : Fin nR → Fin (1 + a + b + c) → Bool)
    (hconv : IsRowTreeConvex A (subdividedClawTree a b c)) :
    (NPCompleteness.MatrixChainBags A ↔
      PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) ∧
    (PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
        (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) ↔
      NPCompleteness.ChordalBipartite A) ∧
    (NPCompleteness.ChordalBipartite A ↔
      ¬ ∃ (r : Nat → Fin nR) (col : Nat → Fin (1 + a + b + c)),
        NPCompleteness.BipartiteHole A 3 r col) := by
  have hlc : leafCount (subdividedClawTree a b c) ≤ 3 := by
    rw [subdividedClawTree_leafCount a b c ha hb hc]
    exact Nat.le_refl 3
  exact leThreeLeaf_rowTreeConvex_dichotomy A (subdividedClawTree a b c) hconv hlc

/-- Upward-closure subtree criterion: any subset `S` containing `t.root` and closed under
    `t.parent` forms a connected rooted subtree (`IsTreeConvexSet t S`). -/
theorem isTreeConvexSet_of_root_parentClosed {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (S : Fin n → Bool) (hroot : S t.root = true)
    (hpar : ∀ v : Fin n, S v = true → S (t.parent v) = true) :
    IsTreeConvexSet t S := by
  have hiter : ∀ (k : Nat) (v : Fin n), S v = true → S (NPCompleteness.iterParent t k v) = true := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih => intro v hv; exact ih (t.parent v) (hpar v hv)
  refine Or.inr ⟨t.root, ⟨hroot, fun _ => NPCompleteness.anc_root t _, fun hx _ hyx => ?_⟩⟩
  rw [← hyx.2]
  exact hiter (t.depth _ - t.depth _) _ hx

/-- Canonical `4 × (1 + a + b + c)` bitree-convex 3-crown obstruction matrix on every subdivided
    claw `S(a, b, c)` (`a, b, c ≥ 1`):
    - Row `0` covers the entire tree `S(a, b, c)` (so every column contains the root `0` of
      `S(1, 1, 1) = K_{1,3}`, making every column automatically connected on `S(1, 1, 1)`).
    - Row `1` covers root `0` + arms `1` and `2` (missing arm `0` `[1..a]`).
    - Row `2` covers root `0` + arms `0` and `2` (missing arm `1` `[a+1..a+b]`).
    - Row `3` covers root `0` + arms `0` and `1` (missing arm `2` `[a+b+1..a+b+c]`). -/
def subdividedClawBitreeCrownMatrix (a b c : Nat) :
    Fin (1 + 1 + 1 + 1) → Fin (1 + a + b + c) → Bool :=
  fun i v =>
    if i.val = 0 then true
    else if i.val = 1 then decide (v.val = 0 ∨ a < v.val)
    else if i.val = 2 then decide (v.val ≤ a ∨ a + b < v.val)
    else decide (v.val ≤ a + b)

/-- **Theorem 4e (Sharp Bitree-Convex Obstruction on Every Subdivided Claw `S(a, b, c)`)**:
    For every `a, b, c ≥ 1`, `subdividedClawBitreeCrownMatrix a b c` is simultaneously
    row-tree-convex on `S(a, b, c)` (`leafCount = 3`) and column-tree-convex on `S(1, 1, 1)`
    (`leafCount = 3`), contains an explicit induced `6`-hole (`BipartiteHole _ 3`), and fails
    `ChordalBipartite`, `HasChordalSandwich`, and `MatrixChainBags`. -/
theorem subdividedClawBitreeCrownMatrix_spec {a b c : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsBitreeConvex (subdividedClawBitreeCrownMatrix a b c)
      (subdividedClawTree a b c) (subdividedClawTree 1 1 1) ∧
    leafCount (subdividedClawTree a b c) = 3 ∧
    leafCount (subdividedClawTree 1 1 1) = 3 ∧
    (∃ (r : Nat → Fin (1 + 1 + 1 + 1)) (col : Nat → Fin (1 + a + b + c)),
      NPCompleteness.BipartiteHole (subdividedClawBitreeCrownMatrix a b c) 3 r col) ∧
    ¬ NPCompleteness.ChordalBipartite (subdividedClawBitreeCrownMatrix a b c) ∧
    ¬ PlanarIntervals.HasChordalSandwich
        (PlanarIntervals.posetCover
          (PlanarIntervals.intentPosetLe (subdividedClawBitreeCrownMatrix a b c)))
        (PlanarIntervals.posetComp
          (PlanarIntervals.intentPosetLe (subdividedClawBitreeCrownMatrix a b c))) ∧
    ¬ NPCompleteness.MatrixChainBags (subdividedClawBitreeCrownMatrix a b c) := by
  let M := subdividedClawBitreeCrownMatrix a b c
  let tCol := subdividedClawTree a b c
  let tRow := subdividedClawTree 1 1 1
  have hroot_true : ∀ i : Fin (1 + 1 + 1 + 1), M i ⟨0, by omega⟩ = true := by
    intro i
    dsimp only [M, subdividedClawBitreeCrownMatrix]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · by_cases hi1 : i.val = 1
      · simp [hi0, hi1]
      · by_cases hi2 : i.val = 2
        · simp [hi0, hi1, hi2]
        · simp [hi0, hi1, hi2]
  have hrow : IsRowTreeConvex M tCol := by
    intro i
    refine isTreeConvexSet_of_root_parentClosed tCol (M i) (hroot_true i) ?_
    intro v hv
    change M i (if v.val = 0 then ⟨0, by omega⟩
      else if v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1 then ⟨0, by omega⟩
      else ⟨v.val - 1, by omega⟩) = true
    split
    · exact hroot_true i
    · rename_i hv0
      split
      · exact hroot_true i
      · rename_i hneck
        change subdividedClawBitreeCrownMatrix a b c i v = true at hv
        change subdividedClawBitreeCrownMatrix a b c i ⟨v.val - 1, _⟩ = true
        by_cases hi0 : i.val = 0
        · simp [subdividedClawBitreeCrownMatrix, hi0]
        · by_cases hi1 : i.val = 1
          · simp [subdividedClawBitreeCrownMatrix, hi0, hi1] at hv ⊢
            omega
          · by_cases hi2 : i.val = 2
            · simp [subdividedClawBitreeCrownMatrix, hi0, hi1, hi2] at hv ⊢
              omega
            · simp [subdividedClawBitreeCrownMatrix, hi0, hi1, hi2] at hv ⊢
              omega
  have hcol : IsColTreeConvex M tRow := by
    intro j
    refine isTreeConvexSet_of_root_parentClosed tRow (fun i => M i j) rfl ?_
    intro i _
    have hpar0 : ∀ w : Fin (1 + 1 + 1 + 1),
        (subdividedClawTree 1 1 1).parent w = ⟨0, by decide⟩ := by decide
    rw [hpar0 i]
    rfl
  have hHole : ∃ (r : Nat → Fin (1 + 1 + 1 + 1)) (col : Nat → Fin (1 + a + b + c)),
      NPCompleteness.BipartiteHole M 3 r col := by
    let r : Nat → Fin (1 + 1 + 1 + 1) := fun k =>
      if k = 0 then ⟨2, by omega⟩
      else if k = 1 then ⟨3, by omega⟩
      else ⟨1, by omega⟩
    let col : Nat → Fin (1 + a + b + c) := fun k =>
      if k = 0 then ⟨1, by omega⟩
      else if k = 1 then ⟨a + 1, by omega⟩
      else ⟨a + b + 1, by omega⟩
    refine ⟨r, col, ?_, ?_⟩
    · intro i j hij hj3
      have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · have hval := congrArg Fin.val heq
          dsimp [r] at hval
          omega
        · have hval := congrArg Fin.val heq
          dsimp [col] at hval
          omega
    · intro i j hi3 hj3
      have h3 : ((3 : Fin (1 + 1 + 1 + 1)) : Nat) = 3 := rfl
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl
      all_goals
        simp [M, subdividedClawBitreeCrownMatrix, r, col, NPCompleteness.cycNext, h3]
        try omega
  obtain ⟨hMCB_CS, hCS_CB, hCB_no6⟩ :=
    subdividedClaw_rowTreeConvex_dichotomy ha hb hc M hrow
  have hnotCB : ¬ NPCompleteness.ChordalBipartite M :=
    fun hCB => (hCB_no6.mp hCB) hHole
  have hnotCS : ¬ PlanarIntervals.HasChordalSandwich
      (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe M))
      (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe M)) :=
    fun hCS => hnotCB (hCS_CB.mp hCS)
  have hnotMCB : ¬ NPCompleteness.MatrixChainBags M :=
    fun hMCB => hnotCS (hMCB_CS.mp hMCB)
  exact ⟨⟨hrow, hcol⟩,
    subdividedClawTree_leafCount a b c ha hb hc,
    subdividedClawTree_leafCount 1 1 1 (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1),
    hHole, hnotCB, hnotCS, hnotMCB⟩

/-- **Crown Jewel Trilogy (`leafCount_chainBag_frontier_trilogy`)**:
    Complete three-tier characterization of the `MatrixChainBags` tractability frontier across
    host-tree leaf count `leafCount t`:
    1. **`leafCount t ≤ 2` (Paths — Unconditional Tractability)**:
       Every row-tree-convex matrix on a `≤ 2`-leaf tree unconditionally satisfies BOTH
       `ChordalBipartite` and `MatrixChainBags`.
    2. **`leafCount t ≤ 3` (Subdivided Claws — Exact `C₆` / Chordal-Bipartite Dichotomy + Sharpness)**:
       Every row-tree-convex matrix on a `≤ 3`-leaf tree satisfies
       `MatrixChainBags ↔ HasChordalSandwich ↔ ChordalBipartite ↔ C₆-free`; and on EVERY
       3-leaf subdivided claw `S(a, b, c)` (`a, b, c ≥ 1`), `subdividedClawBitreeCrownMatrix a b c`
       is bitree-convex with `leafCount = 3` on both trees yet violates `ChordalBipartite` and
       `MatrixChainBags`.
    3. **`leafCount = 4` (4-Leaf Trees — Breakdown of `ChordalBipartite → MatrixChainBags`)**:
       `PlanarIntervals.gammaFreeWitness6` is bitree-convex on 4-leaf subcubic trees on both sides,
       `Γ`-free, and `ChordalBipartite`, yet FAILS `MatrixChainBags`. -/
theorem leafCount_chainBag_frontier_trilogy :
    (∀ {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC),
      IsRowTreeConvex A t → leafCount t ≤ 2 →
        NPCompleteness.MatrixChainBags A ∧ NPCompleteness.ChordalBipartite A) ∧
    (∀ {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (t : NPCompleteness.FinRootedTree nC),
      IsRowTreeConvex A t → leafCount t ≤ 3 →
        (NPCompleteness.MatrixChainBags A ↔
          PlanarIntervals.HasChordalSandwich
            (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
            (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A))) ∧
        (PlanarIntervals.HasChordalSandwich
            (PlanarIntervals.posetCover (PlanarIntervals.intentPosetLe A))
            (PlanarIntervals.posetComp (PlanarIntervals.intentPosetLe A)) ↔
          NPCompleteness.ChordalBipartite A) ∧
        (NPCompleteness.ChordalBipartite A ↔
          ¬ ∃ (r : Nat → Fin nR) (c : Nat → Fin nC), NPCompleteness.BipartiteHole A 3 r c)) ∧
    (∀ {a b c : Nat}, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      IsBitreeConvex (subdividedClawBitreeCrownMatrix a b c)
        (subdividedClawTree a b c) (subdividedClawTree 1 1 1) ∧
      leafCount (subdividedClawTree a b c) = 3 ∧
      leafCount (subdividedClawTree 1 1 1) = 3 ∧
      ¬ NPCompleteness.ChordalBipartite (subdividedClawBitreeCrownMatrix a b c) ∧
      ¬ NPCompleteness.MatrixChainBags (subdividedClawBitreeCrownMatrix a b c)) ∧
    (IsBitreeConvex PlanarIntervals.gammaFreeWitness6 w6ColTree w6RowTree ∧
      leafCount w6ColTree = 4 ∧
      leafCount w6RowTree = 4 ∧
      NPCompleteness.IsGammaFree PlanarIntervals.gammaFreeWitness6 Fin.val Fin.val ∧
      NPCompleteness.ChordalBipartite PlanarIntervals.gammaFreeWitness6 ∧
      ¬ NPCompleteness.MatrixChainBags PlanarIntervals.gammaFreeWitness6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ A t hconv hle2
    exact ⟨twoLeaf_rowTreeConvex_hasChainBags_any A t hconv hle2,
      twoLeaf_rowTreeConvex_chordalBipartite A t hconv hle2⟩
  · intro _ _ A t hconv hle3
    exact leThreeLeaf_rowTreeConvex_dichotomy A t hconv hle3
  · intro a b c ha hb hc
    obtain ⟨hbt, hlc1, hlc2, _, hnotCB, _, hnotMCB⟩ :=
      subdividedClawBitreeCrownMatrix_spec ha hb hc
    exact ⟨hbt, hlc1, hlc2, hnotCB, hnotMCB⟩
  · obtain ⟨hbt, hlc1, hlc2, _, hgf, hCB, hnotMCB, _, _⟩ :=
      gammaFreeWitness6_fourLeaf_bitree_obstruction
    exact ⟨hbt, hlc1, hlc2, hgf, hCB, hnotMCB⟩

end ThreeLeafDichotomy

/-! ## Section 5: Axiom Footprint Verification -/

#print axioms ChainBags.ThreeLeafTrees.rowTreeConvex_no_bipartiteHole_gt_leafCount
#print axioms ChainBags.ThreeLeafTrees.colTreeConvex_no_bipartiteHole_gt_leafCount
#print axioms ChainBags.ThreeLeafTrees.threeLeaf_rowTreeConvex_chordalBipartite_iff_no_sixHole
#print axioms ChainBags.ThreeLeafTrees.threeLeaf_colTreeConvex_chordalBipartite_iff_no_sixHole
#print axioms ChainBags.ThreeLeafTrees.starHoleMatrix_hasHole
#print axioms ChainBags.ThreeLeafTrees.exists_threeLeafDecomp
#print axioms ChainBags.ThreeLeafTrees.subdividedClawTree_leafCount
#print axioms ChainBags.ThreeLeafTrees.threeCrownSignature_not_chordalSandwich
#print axioms ChainBags.ThreeLeafTrees.hasPEOSandwichOn_snoc_coordMin
#print axioms ChainBags.ThreeLeafTrees.hasPEOSandwichOn_cons_coordMin
#print axioms ChainBags.ThreeLeafTrees.sixHole_iff_hubCrown
#print axioms ChainBags.ThreeLeafTrees.hubCrown_not_chordalSandwich
#print axioms ChainBags.ThreeLeafTrees.crownFree_hasPEOSandwich
#print axioms ChainBags.ThreeLeafTrees.threeLeafDecomp_rowTreeConvex_dichotomy
#print axioms ChainBags.ThreeLeafTrees.leThreeLeaf_rowTreeConvex_dichotomy
#print axioms ChainBags.ThreeLeafTrees.leThreeLeaf_colTreeConvex_dichotomy
#print axioms ChainBags.ThreeLeafTrees.subdividedClaw_rowTreeConvex_dichotomy
#print axioms ChainBags.ThreeLeafTrees.subdividedClawBitreeCrownMatrix_spec
#print axioms ChainBags.ThreeLeafTrees.leafCount_chainBag_frontier_trilogy

end ChainBags.ThreeLeafTrees
