/-
Copyright (c) 2026 Math Research Contributors. All rights reserved.
 Scoped formalization of treewidth equivalence on height-five Gamma-free bitree-convex matrices.
 Sections 1–3 of the original ParameterizedWidth.lean, with only their axiom reports.
 Self-contained in Lean 4.19.0 core (`Std` only, importing `AntichainWidth`);
 zero `sorry`, zero `native_decide`.
-/
import AntichainWidth

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace ChainBags.ParameterizedWidth

open ChainBags.PlanarIntervals
open ChainBags.TreeConvex
open ChainBags.ThreeLeafTrees
open ChainBags.AntichainWidth

/-! ## Section 1: Graph Treewidth Foundations, Rooted-Tree Helly, and Exact Benchmarks

We formalize ordinary undirected graph treewidth `GraphTreewidthLe G k` (`|B| ≤ k + 1`) on finite
simple graphs `SimpleGraph n` using the same finite rooted bag-tree structure `FinRootedTree m` and
`Root` subtree witness used throughout `Chain-Bag-Obstructions`.

We establish:
1. **Subtree Intersection & Rooted-Tree Helly (`root_inter_of_meet`, `rootedTree_helly`)**:
   Two intersecting rooted subtrees intersect in a rooted subtree rooted at the deeper of their two
   roots, and any finite non-empty family of pairwise-intersecting rooted subtrees shares a common
   vertex (specifically, the deepest subtree root in the family).
2. **Minimum-Degree Treewidth Lower Bound (`graphTreewidth_ge_minDegree`)**:
   In any finite graph `G`, maximizing `t.depth (rootOf v)` across `v : Fin n` exhibits a bag
   containing `v*` together with its entire neighborhood `N_G(v*)`, proving `tw(G) ≥ δ(G)`.
3. **Exact Apex-Graph Treewidth Shift (`apexGraph_treewidth_succ_iff`)**:
   Adding a universal apex vertex shifts treewidth by `+1` in both directions:
   `GraphTreewidthLe (apexGraph G) (k + 1) ↔ GraphTreewidthLe G k` (`1 ≤ n`).
4. **Canonical Exact Benchmarks**:
   - `completeGraph_treewidth_exact`: `tw(K_n) = n - 1` (`2 ≤ n`).
   - `treeGraph_treewidth_exact_one`: `tw(T) = 1` for every rooted tree `T` on `n ≥ 2` vertices.
   - `cycleGraph_treewidth_exact_two`: `tw(C_n) = 2` for every cycle `C_n` on `n ≥ 3` vertices. -/

section GraphTreewidthFoundations

/-- Finite simple undirected loopless graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ u : Fin n, adj u u = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Every vertex of `G` has at least one incident edge. -/
def NoGraphIsolates {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u : Fin n, ∃ v : Fin n, G.adj u v = true

/-- Degree of vertex `v` in `G`. -/
def graphDeg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((finList n).filter (fun u => G.adj v u)).length

/-- Ordinary graph treewidth `tw(G) ≤ k`: existence of a finite rooted bag-tree `(t, bag, rootOf)`
in which every vertex induces a rooted subtree, every edge shares a bag, and every bag has
cardinality at most `k + 1`. -/
def GraphTreewidthLe {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m) (bag : Fin m → Fin n → Bool) (rootOf : Fin n → Fin m),
    (∀ v : Fin n, Root t (fun b => bag b v = true) (rootOf v)) ∧
    (∀ u v : Fin n, G.adj u v = true → ∃ b : Fin m, bag b u = true ∧ bag b v = true) ∧
    (∀ b : Fin m, ((finList n).filter (bag b)).length ≤ k + 1)

theorem graphTreewidthLe_mono {n : Nat} {G : SimpleGraph n} {k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) (htw : GraphTreewidthLe G k₁) : GraphTreewidthLe G k₂ := by
  obtain ⟨m, t, bag, rootOf, hroot, hedge, hcard⟩ := htw
  exact ⟨m, t, bag, rootOf, hroot, hedge, fun b => Nat.le_trans (hcard b) (by omega)⟩

theorem graphTreewidthLe_subgraph {n : Nat} {H G : SimpleGraph n} {k : Nat}
    (hsub : ∀ u v : Fin n, H.adj u v = true → G.adj u v = true)
    (htw : GraphTreewidthLe G k) : GraphTreewidthLe H k := by
  obtain ⟨m, t, bag, rootOf, hroot, hedge, hcard⟩ := htw
  exact ⟨m, t, bag, rootOf, hroot, fun u v huv => hedge u v (hsub u v huv), hcard⟩

/-- `t.root` is an ancestor of every vertex in `t : FinRootedTree m`. -/
theorem planar_anc_root {m : Nat} (t : FinRootedTree m) (x : Fin m) : anc t t.root x := by
  refine ⟨by rw [t.depth_root]; exact Nat.zero_le _, ?_⟩
  apply eq_root_of_depth_zero t
  rw [depth_iterParent, t.depth_root]
  omega

/-- The full tree `fun _ => True` is a `Root`ed subtree at `t.root`. -/
theorem root_univ {m : Nat} (t : FinRootedTree m) :
    Root t (fun _ : Fin m => True) t.root :=
  ⟨trivial, fun _ => planar_anc_root t _, fun _ _ _ => trivial⟩

/-- Two intersecting rooted subtrees intersect in a rooted subtree rooted at the deeper root. -/
theorem root_inter_of_meet {m : Nat} {t : FinRootedTree m}
    {P Q : Fin m → Prop} {a b : Fin m}
    (hp : Root t P a) (hq : Root t Q b) (hmeet : ∃ x : Fin m, P x ∧ Q x) :
    Root t (fun v => P v ∧ Q v) (if t.depth a ≤ t.depth b then b else a) := by
  by_cases hd : t.depth a ≤ t.depth b
  · rw [if_pos hd]
    obtain ⟨hab, hPb⟩ := enter hp hq hmeet hd
    refine ⟨⟨hPb, hq.mem⟩, fun hx => hq.above hx.2, fun hx hby hyx => ?_⟩
    exact ⟨hp.path hx.1 (anc_trans t hab hby) hyx, hq.path hx.2 hby hyx⟩
  · rw [if_neg hd]
    have hd' : t.depth b ≤ t.depth a := by omega
    obtain ⟨hba, hQa⟩ := enter hq hp (let ⟨x, hx, hy⟩ := hmeet; ⟨x, hy, hx⟩) hd'
    refine ⟨⟨hp.mem, hQa⟩, fun hx => hp.above hx.1, fun hx hay hyx => ?_⟩
    exact ⟨hp.path hx.1 hay hyx, hq.path hx.2 (anc_trans t hba hay) hyx⟩

/-- **Rooted-Tree Helly Property (`rootedTree_helly`)**:
Any non-empty finite family `P : Fin r → Fin m → Prop` (`1 ≤ r`) of pairwise-intersecting rooted
subtrees of `t` has a common vertex (specifically, `a i*` for `i*` maximizing `t.depth (a i)`). -/
theorem rootedTree_helly {r m : Nat} (hr : 1 ≤ r) {t : FinRootedTree m}
    {P : Fin r → Fin m → Prop} {a : Fin r → Fin m}
    (hroot : ∀ i : Fin r, Root t (P i) (a i))
    (hpair : ∀ i j : Fin r, ∃ x : Fin m, P i x ∧ P j x) :
    ∃ b : Fin m, ∀ i : Fin r, P i b := by
  have hne : finList r ≠ [] := by
    intro hnil
    have hm := mem_finList (⟨0, hr⟩ : Fin r)
    rw [hnil] at hm
    nomatch hm
  obtain ⟨iStar, _, hmax⟩ := exists_argmax_list (fun i : Fin r => t.depth (a i)) hne
  refine ⟨a iStar, fun i => ?_⟩
  have hd : t.depth (a i) ≤ t.depth (a iStar) := hmax i (mem_finList i)
  exact (enter (hroot i) (hroot iStar) (hpair i iStar) hd).2

private theorem nodup_filter_of_nodup_aux {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter]
    cases p x with
    | false => exact nodup_filter_of_nodup_aux p h.2
    | true =>
      rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter_of_nodup_aux p h.2⟩

private theorem nodup_filter_finList {n : Nat} (p : Fin n → Bool) :
    ((finList n).filter p).Nodup :=
  nodup_filter_of_nodup_aux p (nodup_finList n)

/-- **Minimum-Degree Treewidth Lower Bound (`graphTreewidth_ge_minDegree`)**:
If `1 ≤ n`, every vertex of `G` has degree at least `d`, and `GraphTreewidthLe G k`, then `d ≤ k`. -/
theorem graphTreewidth_ge_minDegree {n d k : Nat} (hn : 1 ≤ n) {G : SimpleGraph n}
    (hdeg : ∀ v : Fin n, d ≤ graphDeg G v)
    (htw : GraphTreewidthLe G k) : d ≤ k := by
  obtain ⟨m, t, bag, rootOf, hroot, hedge, hcard⟩ := htw
  have hne : finList n ≠ [] := by
    intro hnil
    have hm := mem_finList (⟨0, hn⟩ : Fin n)
    rw [hnil] at hm
    nomatch hm
  obtain ⟨vStar, _, hmax⟩ := exists_argmax_list (fun v : Fin n => t.depth (rootOf v)) hne
  let bStar : Fin m := rootOf vStar
  let nbrs : List (Fin n) := (finList n).filter (fun u => G.adj vStar u)
  have hnd : (vStar :: nbrs).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_filter_finList _⟩
    have hadj := (List.mem_filter.mp hm).2
    rw [G.irrefl vStar] at hadj
    exact Bool.false_ne_true hadj
  have hsub : ∀ u ∈ (vStar :: nbrs), u ∈ (finList n).filter (bag bStar) := by
    intro u hu
    rw [List.mem_filter]
    refine ⟨mem_finList u, ?_⟩
    rcases List.mem_cons.mp hu with heq | hu_nbr
    · rw [heq]; exact (hroot vStar).mem
    · have hadj : G.adj vStar u = true := (List.mem_filter.mp hu_nbr).2
      obtain ⟨x, hxv, hxu⟩ := hedge vStar u hadj
      have hd : t.depth (rootOf u) ≤ t.depth (rootOf vStar) := hmax u (mem_finList u)
      exact (enter (hroot u) (hroot vStar) ⟨x, hxu, hxv⟩ hd).2
  have hlen : (vStar :: nbrs).length ≤ ((finList n).filter (bag bStar)).length :=
    NPCompleteness.nodup_length_le_of_subset hnd hsub
  have hdeg_v : d ≤ nbrs.length := hdeg vStar
  have hbag_b : ((finList n).filter (bag bStar)).length ≤ k + 1 := hcard bStar
  simp only [List.length_cons] at hlen
  omega

/-- Complete graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := decide (u ≠ v)
  irrefl u := by simp
  symm u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨Ne.symm, Ne.symm⟩

private theorem filter_ne_length {α : Type} [DecidableEq α] (v : α) :
    ∀ {l : List α}, l.Nodup →
      (l.filter (fun u => decide (v ≠ u))).length + (if v ∈ l then 1 else 0) = l.length
  | [], _ => rfl
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := filter_ne_length v hnd.2
    by_cases hvx : v = x
    · rw [← hvx] at hnd ⊢
      have hv_not : v ∉ xs := hnd.1
      have hf : (v :: xs).filter (fun u => decide (v ≠ u)) = xs.filter (fun u => decide (v ≠ u)) := by
        simp [List.filter]
      rw [hf, if_pos List.mem_cons_self]
      rw [if_neg hv_not] at ih
      simp only [List.length_cons]
      omega
    · have hf : ((x :: xs).filter (fun u => decide (v ≠ u))).length =
          (xs.filter (fun u => decide (v ≠ u))).length + 1 := by
        simp [List.filter, hvx]
      have hv_mem : (v ∈ x :: xs) ↔ (v ∈ xs) := by
        simp [List.mem_cons, hvx]
      rw [hf]
      by_cases hvs : v ∈ xs
      · rw [if_pos (hv_mem.mpr hvs)]
        rw [if_pos hvs] at ih
        simp only [List.length_cons]
        omega
      · rw [if_neg (fun hm => hvs (hv_mem.mp hm))]
        rw [if_neg hvs] at ih
        simp only [List.length_cons]
        omega

/-- **Exact Treewidth of `K_n` (`completeGraph_treewidth_exact`)**:
For every `n ≥ 2`, `tw(K_n) = n - 1` (`GraphTreewidthLe (completeGraph n) (n - 1)` and
`¬ GraphTreewidthLe (completeGraph n) (n - 2)`). -/
theorem completeGraph_treewidth_exact {n : Nat} (hn : 2 ≤ n) :
    GraphTreewidthLe (completeGraph n) (n - 1) ∧
    ¬ GraphTreewidthLe (completeGraph n) (n - 2) := by
  constructor
  · let t1 : FinRootedTree 1 := {
      root := ⟨0, Nat.zero_lt_one⟩
      parent := fun _ => ⟨0, Nat.zero_lt_one⟩
      depth := fun _ => 0
      depth_root := rfl
      parent_root := rfl
      depth_parent := fun ⟨x, hx⟩ hne => False.elim (hne (Fin.ext (by omega)))
    }
    refine ⟨1, t1, fun _ _ => true, fun _ => ⟨0, Nat.zero_lt_one⟩, ?_, ?_, ?_⟩
    · intro _
      have hpred : (fun _ : Fin 1 => (true : Bool) = true) = (fun _ : Fin 1 => True) := by
        funext _; simp
      dsimp only
      rw [hpred]
      exact root_univ t1
    · intro _ _ _
      exact ⟨⟨0, Nat.zero_lt_one⟩, rfl, rfl⟩
    · intro _
      dsimp only
      have hle : ((finList n).filter (fun _ => true)).length ≤ (finList n).length :=
        List.length_filter_le _ _
      rw [length_finList] at hle
      omega
  · intro htw
    have hdeg : ∀ v : Fin n, n - 1 ≤ graphDeg (completeGraph n) v := by
      intro v
      have htot := filter_ne_length v (nodup_finList n)
      rw [if_pos (mem_finList v), length_finList] at htot
      unfold graphDeg completeGraph
      dsimp only
      omega
    have hge := graphTreewidth_ge_minDegree (by omega) hdeg htw
    omega

/-- Apex graph `apexGraph G` on `Fin (n + 1)`: vertex `0` is adjacent to all `1 .. n`, and
`u.succ` is adjacent to `v.succ` iff `G.adj u v = true`. -/
def apexGraph {n : Nat} (G : SimpleGraph n) : SimpleGraph (n + 1) where
  adj a b :=
    if ha : a.val = 0 then decide (b.val ≠ 0)
    else if hb : b.val = 0 then true
    else G.adj ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
  irrefl a := by
    by_cases ha : a.val = 0
    · simp [ha]
    · simp [ha, G.irrefl]
  symm a b := by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · rw [dif_neg ha, dif_neg hb, dif_neg hb, dif_neg ha]
      exact G.symm _ _

/-- **Exact Apex-Graph Treewidth Shift (`apexGraph_treewidth_succ_iff`)**:
For every `n ≥ 1`, `G : SimpleGraph n`, and `k : Nat`,
`GraphTreewidthLe (apexGraph G) (k + 1) ↔ GraphTreewidthLe G k`. -/
theorem apexGraph_treewidth_succ_iff {n : Nat} (_hn : 1 ≤ n) (G : SimpleGraph n) (k : Nat) :
    GraphTreewidthLe (apexGraph G) (k + 1) ↔ GraphTreewidthLe G k := by
  let v0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hedge, hcard⟩
    let bag' (b : Fin m) (u : Fin n) : Bool := bag b v0 && bag b u.succ
    have hmeet0 : ∀ u : Fin n, ∃ x : Fin m, bag x v0 = true ∧ bag x u.succ = true := by
      intro u
      apply hedge v0 u.succ
      simp [apexGraph, v0]
    let rootOf' (u : Fin n) : Fin m :=
      if t.depth (rootOf v0) ≤ t.depth (rootOf u.succ) then rootOf u.succ else rootOf v0
    refine ⟨m, t, bag', rootOf', ?_, ?_, ?_⟩
    · intro u
      have hr := root_inter_of_meet (hroot v0) (hroot u.succ) (hmeet0 u)
      have hpred : (fun b => bag' b u = true) = (fun b => bag b v0 = true ∧ bag b u.succ = true) := by
        funext b
        simp [bag', Bool.and_eq_true]
      rw [hpred]
      exact hr
    · intro u v huv
      let famP : Fin 3 → Fin m → Prop
        | ⟨0, _⟩ => fun b => bag b v0 = true
        | ⟨1, _⟩ => fun b => bag b u.succ = true
        | ⟨2, _⟩ => fun b => bag b v.succ = true
      let famA : Fin 3 → Fin m
        | ⟨0, _⟩ => rootOf v0
        | ⟨1, _⟩ => rootOf u.succ
        | ⟨2, _⟩ => rootOf v.succ
      have hfamRoot : ∀ i : Fin 3, Root t (famP i) (famA i) := by
        intro ⟨i, hi⟩
        match i, hi with
        | 0, _ => exact hroot v0
        | 1, _ => exact hroot u.succ
        | 2, _ => exact hroot v.succ
      have hedge_uv : ∃ x : Fin m, bag x u.succ = true ∧ bag x v.succ = true := by
        apply hedge u.succ v.succ
        simp [apexGraph, huv]
      have hfamPair : ∀ i j : Fin 3, ∃ x : Fin m, famP i x ∧ famP j x := by
        intro ⟨i, hi⟩ ⟨j, hj⟩
        match i, hi, j, hj with
        | 0, _, 0, _ => exact ⟨rootOf v0, (hroot v0).mem, (hroot v0).mem⟩
        | 0, _, 1, _ => exact hmeet0 u
        | 0, _, 2, _ => exact hmeet0 v
        | 1, _, 0, _ => obtain ⟨x, h1, h2⟩ := hmeet0 u; exact ⟨x, h2, h1⟩
        | 1, _, 1, _ => exact ⟨rootOf u.succ, (hroot u.succ).mem, (hroot u.succ).mem⟩
        | 1, _, 2, _ => exact hedge_uv
        | 2, _, 0, _ => obtain ⟨x, h1, h2⟩ := hmeet0 v; exact ⟨x, h2, h1⟩
        | 2, _, 1, _ => obtain ⟨x, h1, h2⟩ := hedge_uv; exact ⟨x, h2, h1⟩
        | 2, _, 2, _ => exact ⟨rootOf v.succ, (hroot v.succ).mem, (hroot v.succ).mem⟩
      obtain ⟨b, hb⟩ := rootedTree_helly (by decide) hfamRoot hfamPair
      have hb0 : bag b v0 = true := hb ⟨0, by decide⟩
      have hb1 : bag b u.succ = true := hb ⟨1, by decide⟩
      have hb2 : bag b v.succ = true := hb ⟨2, by decide⟩
      exact ⟨b, by simp [bag', hb0, hb1], by simp [bag', hb0, hb2]⟩
    · intro b
      cases hb0 : bag b v0 with
      | false =>
        have hfalse : bag' b = fun _ => false := by
          funext u; simp [bag', hb0]
        rw [hfalse]
        have : (finList n).filter (fun _ => false) = [] := by
          induction (finList n) with
          | nil => rfl
          | cons _ _ ih => exact ih
        rw [this]
        exact Nat.zero_le _
      | true =>
        have hbeq : bag' b = fun u => bag b u.succ := by
          funext u; simp [bag', hb0]
        rw [hbeq]
        have hcb := hcard b
        simp only [finList, List.filter, v0] at hcb
        rw [hb0] at hcb
        simp only [List.length_cons, List.filter_map, Function.comp_def, List.length_map] at hcb
        omega
  · rintro ⟨m, t, bag, rootOf, hroot, hedge, hcard⟩
    let bag' (b : Fin m) (a : Fin (n + 1)) : Bool :=
      if ha : a.val = 0 then true else bag b ⟨a.val - 1, by omega⟩
    let rootOf' (a : Fin (n + 1)) : Fin m :=
      if ha : a.val = 0 then t.root else rootOf ⟨a.val - 1, by omega⟩
    refine ⟨m, t, bag', rootOf', ?_, ?_, ?_⟩
    · intro a
      by_cases ha : a.val = 0
      · dsimp only [rootOf', bag']
        rw [dif_pos ha]
        have hpred : (fun b : Fin m => (if _ : a.val = 0 then true else bag b ⟨a.val - 1, by omega⟩) = true) =
            (fun _ : Fin m => True) := by
          funext b; rw [dif_pos ha]; simp
        rw [hpred]
        exact root_univ t
      · dsimp only [rootOf', bag']
        rw [dif_neg ha]
        have hpred : (fun b : Fin m => (if _ : a.val = 0 then true else bag b ⟨a.val - 1, by omega⟩) = true) =
            (fun b : Fin m => bag b ⟨a.val - 1, by omega⟩ = true) := by
          funext b; rw [dif_neg ha]
        rw [hpred]
        exact hroot ⟨a.val - 1, by omega⟩
    · intro a b hab
      dsimp only [apexGraph] at hab
      by_cases ha : a.val = 0
      · rw [dif_pos ha] at hab
        have hb : b.val ≠ 0 := of_decide_eq_true hab
        refine ⟨rootOf ⟨b.val - 1, by omega⟩, ?_, ?_⟩
        · dsimp only [bag']; rw [dif_pos ha]
        · dsimp only [bag']; rw [dif_neg hb]; exact (hroot _).mem
      · rw [dif_neg ha] at hab
        by_cases hb : b.val = 0
        · refine ⟨rootOf ⟨a.val - 1, by omega⟩, ?_, ?_⟩
          · dsimp only [bag']; rw [dif_neg ha]; exact (hroot _).mem
          · dsimp only [bag']; rw [dif_pos hb]
        · rw [dif_neg hb] at hab
          obtain ⟨x, hxa, hxb⟩ := hedge ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ hab
          refine ⟨x, ?_, ?_⟩
          · dsimp only [bag']; rw [dif_neg ha]; exact hxa
          · dsimp only [bag']; rw [dif_neg hb]; exact hxb
    · intro b
      have hcb := hcard b
      simp only [finList, List.filter]
      have h0 : bag' b ⟨0, Nat.zero_lt_succ n⟩ = true := by simp [bag']
      rw [h0, List.length_cons, List.filter_map]
      have hcomp : (bag' b ∘ Fin.succ) = bag b := by
        funext u
        dsimp only [Function.comp_def, bag', Fin.succ]
        rw [dif_neg (Nat.succ_ne_zero u.val)]
        exact congrArg (bag b) (Fin.ext (Nat.add_sub_cancel u.val 1))
      rw [hcomp, List.length_map]
      omega

/-- Undirected simple graph underlying a finite rooted tree `t : FinRootedTree n`. -/
def treeGraph {n : Nat} (t : FinRootedTree n) : SimpleGraph n where
  adj u v := decide (u ≠ v ∧ (t.parent u = v ∨ t.parent v = u))
  irrefl u := by simp
  symm u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨hne, hp⟩ => ⟨hne.symm, hp.symm⟩, fun ⟨hne, hp⟩ => ⟨hne.symm, hp.symm⟩⟩

/-- **Exact Treewidth `1` of Every Non-Trivial Tree (`treeGraph_treewidth_exact_one`)**:
For every rooted tree `t : FinRootedTree n` on `n ≥ 2` vertices, `tw(treeGraph t) = 1`. -/
theorem treeGraph_treewidth_exact_one {n : Nat} (hn : 2 ≤ n) (t : FinRootedTree n) :
    GraphTreewidthLe (treeGraph t) 1 ∧ ¬ GraphTreewidthLe (treeGraph t) 0 := by
  constructor
  · let bag (b v : Fin n) : Bool := decide (v = b ∨ v = t.parent b)
    refine ⟨n, t, bag, (fun v => v), ?_, ?_, ?_⟩
    · intro v
      refine ⟨by simp [bag], ?_, ?_⟩
      · intro x hx
        rcases of_decide_eq_true hx with rfl | rfl
        · exact anc_refl t v
        · exact anc_parent t x
      · intro x y hx hvy hyx
        dsimp only at hvy
        rcases of_decide_eq_true hx with hvx_eq | hpx
        · subst hvx_eq
          have hd1 := hvy.1
          have hd2 := hyx.1
          have hdy : t.depth y = t.depth v := by omega
          have heq := hvy.2
          rw [hdy, Nat.sub_self] at heq
          change y = v at heq
          exact decide_eq_true (Or.inl heq.symm)
        · by_cases hxr : x = t.root
          · have hvx : v = x := by rw [hpx, hxr, t.parent_root]
            subst hvx
            have hd1 := hvy.1
            have hd2 := hyx.1
            have hdy : t.depth y = t.depth v := by omega
            have heq := hvy.2
            rw [hdy, Nat.sub_self] at heq
            change y = v at heq
            exact decide_eq_true (Or.inl heq.symm)
          · have hdx : t.depth v + 1 = t.depth x := by
              rw [hpx]; exact t.depth_parent x hxr
            have hd1 := hvy.1
            have hd2 := hyx.1
            by_cases hdy : t.depth y = t.depth v
            · have heq := hvy.2
              rw [hdy, Nat.sub_self] at heq
              change y = v at heq
              exact decide_eq_true (Or.inl heq.symm)
            · have hdyx : t.depth y = t.depth x := by omega
              have heq := hyx.2
              rw [hdyx, Nat.sub_self] at heq
              change x = y at heq
              exact decide_eq_true (Or.inr (heq ▸ hpx))
    · intro u v huv
      obtain ⟨_, hp⟩ := of_decide_eq_true huv
      rcases hp with rfl | rfl
      · exact ⟨u, by simp [bag], by simp [bag]⟩
      · exact ⟨v, by simp [bag], by simp [bag]⟩
    · intro b
      by_cases hbp : b = t.parent b
      · have hnd : ([b] : List (Fin n)).Nodup :=
          List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩
        have hsub : ∀ v ∈ (finList n).filter (bag b), v ∈ ([b] : List (Fin n)) := by
          intro v hv
          rcases of_decide_eq_true (List.mem_filter.mp hv).2 with rfl | rfl
          · exact List.mem_cons_self
          · rw [← hbp]; exact List.mem_cons_self
        have hle := NPCompleteness.nodup_length_le_of_subset (nodup_filter_finList (bag b)) hsub
        simp only [List.length_cons, List.length_nil] at hle
        omega
      · have hnd : ([b, t.parent b] : List (Fin n)).Nodup := by
          rw [List.nodup_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, List.not_mem_nil, List.Pairwise.nil⟩
          rcases List.mem_cons.mp hm with heq | hnil
          · exact hbp heq
          · nomatch hnil
        have hsub : ∀ v ∈ (finList n).filter (bag b), v ∈ ([b, t.parent b] : List (Fin n)) := by
          intro v hv
          rcases of_decide_eq_true (List.mem_filter.mp hv).2 with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        have hle := NPCompleteness.nodup_length_le_of_subset (nodup_filter_finList (bag b)) hsub
        simp only [List.length_cons, List.length_nil] at hle
        omega
  · rintro ⟨m, tB, bag, _, _, hedge, hcard⟩
    let x : Fin n := if t.root.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hxr : x ≠ t.root := by
      dsimp only [x]
      split
      · rename_i hr0
        intro heq
        have hv : (1 : Nat) = t.root.val := congrArg Fin.val heq
        omega
      · rename_i hr0
        intro heq
        have hv : (0 : Nat) = t.root.val := congrArg Fin.val heq
        exact hr0 hv.symm
    have hdp := t.depth_parent x hxr
    have hpx_ne : x ≠ t.parent x := fun heq => by
      rw [← heq] at hdp; omega
    have hadj : (treeGraph t).adj x (t.parent x) = true :=
      decide_eq_true ⟨hpx_ne, Or.inl rfl⟩
    obtain ⟨b, hbx, hbpx⟩ := hedge x (t.parent x) hadj
    have hnd : ([x, t.parent x] : List (Fin n)).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, List.not_mem_nil, List.Pairwise.nil⟩
      rcases List.mem_cons.mp hm with heq | hnil
      · exact hpx_ne heq
      · nomatch hnil
    have hsub : ∀ v ∈ ([x, t.parent x] : List (Fin n)), v ∈ (finList n).filter (bag b) := by
      intro v hv
      rw [List.mem_filter]
      refine ⟨mem_finList v, ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hbx
      · rcases List.mem_cons.mp hv' with rfl | hnil
        · exact hbpx
        · nomatch hnil
    have hle := NPCompleteness.nodup_length_le_of_subset hnd hsub
    have hcb := hcard b
    simp only [List.length_cons, List.length_nil] at hle
    omega

/-- Path rooted tree `0 → 1 → ⋯ → m - 1` on `Fin m` (`1 ≤ m`). -/
def pathRootedTree {m : Nat} (hm : 1 ≤ m) : FinRootedTree m where
  root := ⟨0, hm⟩
  parent x := if x.val = 0 then ⟨0, hm⟩ else ⟨x.val - 1, by omega⟩
  depth x := x.val
  depth_root := rfl
  parent_root := rfl
  depth_parent x hne := by
    have hx0 : x.val ≠ 0 := fun h => hne (Fin.ext h)
    rw [if_neg hx0]
    dsimp only
    omega

/-- Cycle graph `C_n` on `Fin n`. -/
def cycleGraph (n : Nat) : SimpleGraph n where
  adj u v := decide (u ≠ v ∧ (v.val = cycNext n u.val ∨ u.val = cycNext n v.val))
  irrefl u := by simp
  symm u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨hne, hc⟩ => ⟨hne.symm, hc.symm⟩, fun ⟨hne, hc⟩ => ⟨hne.symm, hc.symm⟩⟩

/-- **Exact Treewidth `2` of Every Cycle `C_n` (`cycleGraph_treewidth_exact_two`)**:
For every `n ≥ 3`, `tw(C_n) = 2` (`GraphTreewidthLe (cycleGraph n) 2` and
`¬ GraphTreewidthLe (cycleGraph n) 1`). -/
theorem cycleGraph_treewidth_exact_two {n : Nat} (hn : 3 ≤ n) :
    GraphTreewidthLe (cycleGraph n) 2 ∧ ¬ GraphTreewidthLe (cycleGraph n) 1 := by
  constructor
  · cases n with
    | zero => omega
    | succ m =>
      have hm2 : 2 ≤ m := by omega
      have hp_tw : GraphTreewidthLe (treeGraph (pathRootedTree (by omega : 1 ≤ m))) 1 :=
        (treeGraph_treewidth_exact_one hm2 (pathRootedTree (by omega))).1
      have hapex_tw : GraphTreewidthLe (apexGraph (treeGraph (pathRootedTree (by omega : 1 ≤ m)))) 2 :=
        (apexGraph_treewidth_succ_iff (by omega) _ 1).mpr hp_tw
      refine graphTreewidthLe_subgraph ?_ hapex_tw
      intro u v huv
      obtain ⟨hne, hcyc⟩ := of_decide_eq_true huv
      dsimp only [apexGraph]
      by_cases hu0 : u.val = 0
      · rw [dif_pos hu0]
        exact decide_eq_true (fun hv0 => hne (Fin.ext (hu0.trans hv0.symm)))
      · rw [dif_neg hu0]
        by_cases hv0 : v.val = 0
        · rw [dif_pos hv0]
        · rw [dif_neg hv0]
          dsimp only [treeGraph, pathRootedTree]
          refine decide_eq_true ⟨fun heq => hne (Fin.ext (by
            have := congrArg Fin.val heq; dsimp only at this; omega)), ?_⟩
          rcases hcyc with hv_next | hu_next
          · unfold cycNext at hv_next
            have := u.isLt; have := v.isLt
            split at hv_next
            · omega
            · refine Or.inr ?_
              dsimp only
              rw [if_neg (by omega)]
              exact Fin.ext (by dsimp only; omega)
          · unfold cycNext at hu_next
            have := u.isLt; have := v.isLt
            split at hu_next
            · omega
            · refine Or.inl ?_
              dsimp only
              rw [if_neg (by omega)]
              exact Fin.ext (by dsimp only; omega)
  · intro htw
    have hdeg : ∀ v : Fin n, 2 ≤ graphDeg (cycleGraph n) v := by
      intro v
      let uPrev : Fin n := ⟨cycPrev n v.val, cycPrev_lt v.isLt⟩
      let uNext : Fin n := ⟨cycNext n v.val, cycNext_lt v.isLt⟩
      have hnd : ([uPrev, uNext] : List (Fin n)).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, List.not_mem_nil, List.Pairwise.nil⟩
        rcases List.mem_cons.mp hm with heq | hnil
        · have hv := congrArg Fin.val heq
          dsimp only [uPrev, uNext] at hv
          unfold cycPrev cycNext at hv
          have := v.isLt
          split at hv <;> split at hv <;> omega
        · nomatch hnil
      have hsub : ∀ u ∈ ([uPrev, uNext] : List (Fin n)),
          u ∈ (finList n).filter (fun w => (cycleGraph n).adj v w) := by
        intro u hu
        rw [List.mem_filter]
        refine ⟨mem_finList u, ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · dsimp only [cycleGraph]
          refine decide_eq_true ⟨fun heq => ?_, Or.inr (cycNext_prev v.isLt).symm⟩
          have hv := congrArg Fin.val heq
          dsimp only [uPrev] at hv
          unfold cycPrev at hv
          have := v.isLt
          split at hv <;> omega
        · rcases List.mem_cons.mp hu' with rfl | hnil
          · dsimp only [cycleGraph]
            refine decide_eq_true ⟨fun heq => ?_, Or.inl rfl⟩
            have hv := congrArg Fin.val heq
            dsimp only [uNext] at hv
            unfold cycNext at hv
            have := v.isLt
            split at hv <;> omega
          · nomatch hnil
      exact NPCompleteness.nodup_length_le_of_subset hnd hsub
    have hge := graphTreewidth_ge_minDegree (by omega) hdeg htw
    omega

end GraphTreewidthFoundations

/-! ## Section 2: Universal Total-Balancedness, Bitree-Convexity, and Exact Height 5 of `bipartiteEncode`

In Step 8 (`AntichainWidth.lean`), `bipartiteEncode E` (`A(F)`) was shown to be chordal bipartite
with exact bag-width `w(bipartiteEncode E) = b(E)`. Here we prove three sharp structural properties
of `bipartiteEncode E` that hold **universally for EVERY finite bipartite graph `E`** without any
girth or acyclicity restriction:

1. **Universal $\Gamma$-Freeness (`bipartiteEncode_isGammaFree`)**:
   Ordering private rows `rowPriv E e` before high rows `rowHigh E y` and private tag columns
   `colTag E e` before part-`X` columns `colX E x` eliminates all $2 \times 2$ $\Gamma$-submatrices
   `[[1, 1], [1, 0]]`, strengthening `bipartiteEncode_chordalBipartite` to full total-balancedness!
2. **Universal Caterpillar Bitree-Convexity (`bipartiteEncode_isBitreeConvex`)**:
   Every `bipartiteEncode E` (`1 ≤ p`, `1 ≤ q`) is simultaneously row-tree-convex on an explicit
   caterpillar column tree `bipColTree` and column-tree-convex on an explicit caterpillar row tree
   `bipRowTree`!
3. **Universal Exact Lattice Height `5` and Exact Linear Intent Count
   (`bipartiteEncode_exact_height_five`, `bipartiteEncode_exact_intent_list`)**:
   For every isolate-free bipartite graph `E` (`2 ≤ p`, `2 ≤ q`), the concept-intent lattice of
   `bipartiteEncode E` has exact maximum strict chain length `5` (independent of `p, q, |E|`) and
   exact cardinality `3 + p + numEdges E + q`. -/

section BipartiteEncodeStructure

/-- Row ordering key for `bipartiteEncode E`: private rows `rowPriv E e` receive keys
`0 .. numEdges E - 1`, and high rows `rowHigh E y` receive keys `numEdges E .. numEdges E + q - 1`. -/
def bipRowKey {p q : Nat} (E : Fin p → Fin q → Bool) (i : Fin (q + numEdges E)) : Nat :=
  if i.val < q then numEdges E + i.val else i.val - q

/-- Column ordering key for `bipartiteEncode E`: tag columns `colTag E e` receive keys
`0 .. numEdges E - 1`, and `X`-columns `colX E x` receive keys `numEdges E .. numEdges E + p - 1`. -/
def bipColKey {p q : Nat} (E : Fin p → Fin q → Bool) (j : Fin (p + numEdges E)) : Nat :=
  if j.val < p then numEdges E + j.val else j.val - p

theorem bipRowKey_rowHigh {p q : Nat} (E : Fin p → Fin q → Bool) (y : Fin q) :
    bipRowKey E (rowHigh E y) = numEdges E + y.val := by
  dsimp only [bipRowKey, rowHigh]
  rw [if_pos y.isLt]

theorem bipRowKey_rowPriv {p q : Nat} (E : Fin p → Fin q → Bool) (e : Fin (numEdges E)) :
    bipRowKey E (rowPriv E e) = e.val := by
  dsimp only [bipRowKey, rowPriv]
  rw [if_neg (by omega)]
  omega

theorem bipColKey_colX {p q : Nat} (E : Fin p → Fin q → Bool) (x : Fin p) :
    bipColKey E (colX E x) = numEdges E + x.val := by
  dsimp only [bipColKey, colX]
  rw [if_pos x.isLt]

theorem bipColKey_colTag {p q : Nat} (E : Fin p → Fin q → Bool) (e : Fin (numEdges E)) :
    bipColKey E (colTag E e) = e.val := by
  dsimp only [bipColKey, colTag]
  rw [if_neg (by omega)]
  omega

/-- **Universal $\Gamma$-Freeness (Total-Balancedness) of `bipartiteEncode E`
(`bipartiteEncode_isGammaFree`)**:
For EVERY finite bipartite graph `E : Fin p → Fin q → Bool`, `(bipRowKey E, bipColKey E)` is a
total-balanced ($\Gamma$-free) ordering of `bipartiteEncode E`. -/
theorem bipartiteEncode_isGammaFree {p q : Nat} (E : Fin p → Fin q → Bool) :
    IsGammaFree (bipartiteEncode E) (bipRowKey E) (bipColKey E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ heq
    dsimp only [bipRowKey] at heq
    have := r₁.isLt
    have := r₂.isLt
    split at heq <;> split at heq <;> exact Fin.ext (by omega)
  · intro c₁ c₂ heq
    dsimp only [bipColKey] at heq
    have := c₁.isLt
    have := c₂.isLt
    split at heq <;> split at heq <;> exact Fin.ext (by omega)
  · intro r₁ r₂ c₁ c₂ hr_lt hc_lt h11 h12 h21
    rcases col_dichotomy E c₂ with ⟨x₂, rfl⟩ | ⟨e₂, rfl⟩
    · rcases row_dichotomy E r₂ with ⟨y₂, rfl⟩ | ⟨e_r₂, rfl⟩
      · exact bipartiteEncode_rowHigh_colX E y₂ x₂
      · rw [bipRowKey_rowPriv] at hr_lt
        rcases row_dichotomy E r₁ with ⟨y₁, rfl⟩ | ⟨e_r₁, rfl⟩
        · rw [bipRowKey_rowHigh] at hr_lt
          have := e_r₂.isLt
          omega
        · rw [bipRowKey_rowPriv] at hr_lt
          have he_ne : e_r₁ ≠ e_r₂ := fun h => by subst h; omega
          rcases col_dichotomy E c₁ with ⟨x₁, rfl⟩ | ⟨e₁, rfl⟩
          · rw [bipColKey_colX, bipColKey_colX] at hc_lt
            have hx1 : x₁ = edgeEndX E e_r₁ := by
              rw [bipartiteEncode_rowPriv_colX] at h11; exact of_decide_eq_true h11
            have hx2 : x₂ = edgeEndX E e_r₁ := by
              rw [bipartiteEncode_rowPriv_colX] at h12; exact of_decide_eq_true h12
            have hxeq : x₁.val = x₂.val := congrArg Fin.val (hx1.trans hx2.symm)
            omega
          · rw [bipartiteEncode_rowPriv_colTag] at h11 h21
            have h1 : e₁ = e_r₁ := of_decide_eq_true h11
            have h2 : e₁ = e_r₂ := of_decide_eq_true h21
            exact False.elim (he_ne (h1.symm.trans h2))
    · rw [bipColKey_colTag] at hc_lt
      rcases col_dichotomy E c₁ with ⟨x₁, rfl⟩ | ⟨e₁, rfl⟩
      · rw [bipColKey_colX] at hc_lt
        have := e₂.isLt
        omega
      · rw [bipColKey_colTag] at hc_lt
        have he_ne : e₁ ≠ e₂ := fun h => by subst h; omega
        rcases row_dichotomy E r₁ with ⟨y₁, rfl⟩ | ⟨e_r₁, rfl⟩
        · rw [bipRowKey_rowHigh] at hr_lt
          rcases row_dichotomy E r₂ with ⟨y₂, rfl⟩ | ⟨e_r₂, rfl⟩
          · rw [bipRowKey_rowHigh] at hr_lt
            have hy_ne : y₁ ≠ y₂ := fun h => by subst h; omega
            rw [bipartiteEncode_rowHigh_colTag] at h11 h21
            have hy1 : edgeEndY E e₁ = y₁ := of_decide_eq_true h11
            have hy2 : edgeEndY E e₁ = y₂ := of_decide_eq_true h21
            exact False.elim (hy_ne (hy1.symm.trans hy2))
          · rw [bipRowKey_rowPriv] at hr_lt
            have := e_r₂.isLt
            omega
        · rw [bipartiteEncode_rowPriv_colTag] at h11 h12
          have h1 : e₁ = e_r₁ := of_decide_eq_true h11
          have h2 : e₂ = e_r₁ := of_decide_eq_true h12
          exact False.elim (he_ne (h1.trans h2.symm))

/-- Caterpillar column tree on `Fin (p + numEdges E)` (`1 ≤ p`):
spine `0 → 1 → ⋯ → p - 1` on `X`, with each private tag leaf `colTag E e` attached as a child of
`colX E (edgeEndX E e)`. -/
def bipColTree {p q : Nat} (hp : 1 ≤ p) (E : Fin p → Fin q → Bool) :
    NPCompleteness.FinRootedTree (p + numEdges E) where
  root := ⟨0, by omega⟩
  parent j :=
    if hj0 : j.val = 0 then ⟨0, by omega⟩
    else if hjp : j.val < p then ⟨j.val - 1, by omega⟩
    else colX E (edgeEndX E ⟨j.val - p, by omega⟩)
  depth j :=
    if hjp : j.val < p then j.val
    else (edgeEndX E ⟨j.val - p, by omega⟩).val + 1
  depth_root := by dsimp only; rw [dif_pos (by omega)]
  parent_root := by simp
  depth_parent j hne := by
    have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
    by_cases hjp : j.val < p
    · rw [dif_neg hj0, dif_pos hjp, dif_pos hjp]
      dsimp only
      rw [dif_pos (by omega)]
      omega
    · rw [dif_neg hj0, dif_neg hjp, dif_neg hjp]
      dsimp only [colX]
      rw [dif_pos (edgeEndX E ⟨j.val - p, by omega⟩).isLt]

/-- Caterpillar row tree on `Fin (q + numEdges E)` (`1 ≤ q`):
spine `0 → 1 → ⋯ → q - 1` on `Y`, with each private edge row `rowPriv E e` attached as a child of
`rowHigh E (edgeEndY E e)`. -/
def bipRowTree {p q : Nat} (hq : 1 ≤ q) (E : Fin p → Fin q → Bool) :
    NPCompleteness.FinRootedTree (q + numEdges E) where
  root := ⟨0, by omega⟩
  parent i :=
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else if hiq : i.val < q then ⟨i.val - 1, by omega⟩
    else rowHigh E (edgeEndY E ⟨i.val - q, by omega⟩)
  depth i :=
    if hiq : i.val < q then i.val
    else (edgeEndY E ⟨i.val - q, by omega⟩).val + 1
  depth_root := by dsimp only; rw [dif_pos (by omega)]
  parent_root := by simp
  depth_parent i hne := by
    have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
    by_cases hiq : i.val < q
    · rw [dif_neg hi0, dif_pos hiq, dif_pos hiq]
      dsimp only
      rw [dif_pos (by omega)]
      omega
    · rw [dif_neg hi0, dif_neg hiq, dif_neg hiq]
      dsimp only [rowHigh]
      rw [dif_pos (edgeEndY E ⟨i.val - q, by omega⟩).isLt]

/-- A two-element parent-child edge `{a, b}` (`b ≠ t.root`, `t.parent b = a`) is a `Root`ed
subtree of `t : NPCompleteness.FinRootedTree n` rooted at `a`. -/
private theorem npc_root_pair_parent {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {a b : Fin n} (hb_ne : b ≠ t.root) (hpar : t.parent b = a) :
    NPCompleteness.Root t (fun v => v = a ∨ v = b) a := by
  have hdb : t.depth a + 1 = t.depth b := by
    rw [← hpar]; exact t.depth_parent b hb_ne
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro x hx
    rcases hx with hxa | hxb
    · rw [hxa]; exact NPCompleteness.anc_refl t a
    · rw [hxb, ← hpar]; exact NPCompleteness.anc_parent t b
  · intro x y hx hay hyx
    have hd1 := hay.1
    have hd2 := hyx.1
    rcases hx with hxa | hxb
    · rw [hxa] at hyx hd2
      have hdy : t.depth y = t.depth a := by omega
      have heq := hay.2
      rw [hdy, Nat.sub_self] at heq
      change y = a at heq
      exact Or.inl heq
    · rw [hxb] at hyx hd2
      by_cases hdy : t.depth y = t.depth a
      · have heq := hay.2
        rw [hdy, Nat.sub_self] at heq
        change y = a at heq
        exact Or.inl heq
      · have hdyb : t.depth y = t.depth b := by omega
        have heq := hyx.2
        rw [hdyb, Nat.sub_self] at heq
        change b = y at heq
        exact Or.inr heq.symm

/-- **Universal Caterpillar Bitree-Convexity of `bipartiteEncode E`
(`bipartiteEncode_isBitreeConvex`)**:
For every `p ≥ 1`, `q ≥ 1`, and `E : Fin p → Fin q → Bool`, `bipartiteEncode E` is bitree-convex on
`(bipColTree hp E, bipRowTree hq E)`. -/
theorem bipartiteEncode_isBitreeConvex {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (E : Fin p → Fin q → Bool) :
    IsBitreeConvex (bipartiteEncode E) (bipColTree hp E) (bipRowTree hq E) := by
  let tCol := bipColTree hp E
  let tRow := bipRowTree hq E
  constructor
  · intro i
    rcases row_dichotomy E i with ⟨y, rfl⟩ | ⟨e, rfl⟩
    · refine isTreeConvexSet_of_root_parentClosed tCol (bipartiteEncode E (rowHigh E y)) ?_ ?_
      · change bipartiteEncode E (rowHigh E y) (colX E ⟨0, hp⟩) = true
        exact bipartiteEncode_rowHigh_colX E y ⟨0, hp⟩
      · intro j _
        dsimp only [tCol, bipColTree]
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]
          exact bipartiteEncode_rowHigh_colX E y ⟨0, hp⟩
        · rw [dif_neg hj0]
          by_cases hjp : j.val < p
          · rw [dif_pos hjp]
            exact bipartiteEncode_rowHigh_colX E y ⟨j.val - 1, by omega⟩
          · rw [dif_neg hjp]
            exact bipartiteEncode_rowHigh_colX E y (edgeEndX E ⟨j.val - p, by omega⟩)
    · refine Or.inr ⟨colX E (edgeEndX E e), ?_⟩
      have hpred : (fun j => bipartiteEncode E (rowPriv E e) j = true) =
          (fun j => j = colX E (edgeEndX E e) ∨ j = colTag E e) := by
        funext j
        apply propext
        rcases col_dichotomy E j with ⟨x, rfl⟩ | ⟨e', rfl⟩
        · rw [bipartiteEncode_rowPriv_colX]
          constructor
          · intro h; exact Or.inl (congrArg (colX E) (of_decide_eq_true h))
          · rintro (h | h)
            · have hv := congrArg Fin.val h; dsimp [colX] at hv
              exact decide_eq_true (Fin.ext hv)
            · have hv := congrArg Fin.val h; dsimp [colX, colTag] at hv; omega
        · rw [bipartiteEncode_rowPriv_colTag]
          constructor
          · intro h; exact Or.inr (congrArg (colTag E) (of_decide_eq_true h))
          · rintro (h | h)
            · have hv := congrArg Fin.val h; dsimp [colX, colTag] at hv; omega
            · have hv := congrArg Fin.val h; dsimp [colTag] at hv
              exact decide_eq_true (Fin.ext (by omega))
      rw [hpred]
      refine npc_root_pair_parent tCol ?_ ?_
      · intro heq
        have hv := congrArg Fin.val heq
        dsimp [colTag, tCol, bipColTree] at hv
        omega
      · dsimp only [tCol, bipColTree, colTag]
        rw [dif_neg (by omega), dif_neg (by omega)]
        exact congrArg (fun k => colX E (edgeEndX E k)) (Fin.ext (by dsimp only; omega))
  · intro j
    rcases col_dichotomy E j with ⟨x, rfl⟩ | ⟨e, rfl⟩
    · refine isTreeConvexSet_of_root_parentClosed tRow (fun i => bipartiteEncode E i (colX E x)) ?_ ?_
      · change bipartiteEncode E (rowHigh E ⟨0, hq⟩) (colX E x) = true
        exact bipartiteEncode_rowHigh_colX E ⟨0, hq⟩ x
      · intro i _
        dsimp only [tRow, bipRowTree]
        by_cases hi0 : i.val = 0
        · rw [dif_pos hi0]
          exact bipartiteEncode_rowHigh_colX E ⟨0, hq⟩ x
        · rw [dif_neg hi0]
          by_cases hiq : i.val < q
          · rw [dif_pos hiq]
            exact bipartiteEncode_rowHigh_colX E ⟨i.val - 1, by omega⟩ x
          · rw [dif_neg hiq]
            exact bipartiteEncode_rowHigh_colX E (edgeEndY E ⟨i.val - q, by omega⟩) x
    · refine Or.inr ⟨rowHigh E (edgeEndY E e), ?_⟩
      have hpred : (fun i => bipartiteEncode E i (colTag E e) = true) =
          (fun i => i = rowHigh E (edgeEndY E e) ∨ i = rowPriv E e) := by
        funext i
        apply propext
        rcases row_dichotomy E i with ⟨y, rfl⟩ | ⟨e', rfl⟩
        · rw [bipartiteEncode_rowHigh_colTag]
          constructor
          · intro h; exact Or.inl (congrArg (rowHigh E) (of_decide_eq_true h).symm)
          · rintro (h | h)
            · have hv := congrArg Fin.val h; dsimp [rowHigh] at hv
              exact decide_eq_true (Fin.ext hv.symm)
            · have hv := congrArg Fin.val h; dsimp [rowHigh, rowPriv] at hv; omega
        · rw [bipartiteEncode_rowPriv_colTag]
          constructor
          · intro h; exact Or.inr (congrArg (rowPriv E) (of_decide_eq_true h).symm)
          · rintro (h | h)
            · have hv := congrArg Fin.val h; dsimp [rowHigh, rowPriv] at hv; omega
            · have hv := congrArg Fin.val h; dsimp [rowPriv] at hv
              exact decide_eq_true (Fin.ext (by omega))
      rw [hpred]
      refine npc_root_pair_parent tRow ?_ ?_
      · intro heq
        have hv := congrArg Fin.val heq
        dsimp [rowPriv, tRow, bipRowTree] at hv
        omega
      · dsimp only [tRow, bipRowTree, rowPriv]
        rw [dif_neg (by omega), dif_neg (by omega)]
        exact congrArg (fun k => rowHigh E (edgeEndY E k)) (Fin.ext (by dsimp only; omega))

/-- Five-layer rank (`0 .. 4`) on `BipIntentCode E`:
`⊥ ↦ 0`, `{x} ↦ 1`, `X, S_e ↦ 2`, `R_y ↦ 3`, `⊤ ↦ 4`. -/
def bipCodeRank {p q : Nat} {E : Fin p → Fin q → Bool} : BipIntentCode E → Nat
  | .bot => 0
  | .single _ => 1
  | .partX => 2
  | .priv _ => 2
  | .high _ => 3
  | .top => 4

theorem bipCodeRank_le_four {p q : Nat} {E : Fin p → Fin q → Bool} (c : BipIntentCode E) :
    bipCodeRank c ≤ 4 := by
  cases c <;> simp [bipCodeRank]

theorem bipCodeRank_strict_mono {p q : Nat} {E : Fin p → Fin q → Bool}
    {c₁ c₂ : BipIntentCode E} (hle : bipCodeLe c₁ c₂ = true) (hne : c₁ ≠ c₂) :
    bipCodeRank c₁ < bipCodeRank c₂ := by
  cases c₁ <;> cases c₂ <;> dsimp only [bipCodeLe, bipCodeRank] at hle ⊢ <;>
    (try exact False.elim (Bool.false_ne_true hle)) <;>
    (try omega)
  · exact absurd rfl hne
  · exact absurd (congrArg BipIntentCode.single (of_decide_eq_true hle)) hne
  · exact absurd rfl hne
  · exact absurd (congrArg BipIntentCode.priv (of_decide_eq_true hle)) hne
  · exact absurd (congrArg BipIntentCode.high (of_decide_eq_true hle)) hne
  · exact absurd rfl hne

/-- Strict chain of concept intents of `A : Fin nR → Fin nC → Bool` under strict inclusion. -/
def IsStrictIntentChain {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    List (Fin nC → Bool) → Prop
  | [] => True
  | [x] => IsIntentOf A x
  | x :: y :: rest =>
      IsIntentOf A x ∧ (BoolSub x y ∧ x ≠ y) ∧ IsStrictIntentChain A (y :: rest)

/-- Strictly increasing `Nat` list (`Std`-only replacement for `List.Chain' (· < ·)`). -/
private def IsStrictNatChain : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ IsStrictNatChain (y :: rest)

private theorem isStrictNatChain_head_lt :
    ∀ {ws : List Nat} {u : Nat}, IsStrictNatChain (u :: ws) → ∀ w ∈ ws, u < w
  | [], _, _, _, hw => nomatch hw
  | w₀ :: ws', _, hc, w, hw => by
    obtain ⟨h1, h2⟩ := hc
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact h1
    · exact Nat.lt_trans h1 (isStrictNatChain_head_lt h2 w hw')

/-- Length bound for any strictly increasing `Nat` list bounded by `[lo, M]`:
if `IsStrictNatChain xs` and `∀ x ∈ xs, lo ≤ x ∧ x ≤ M`, then `xs.length ≤ M + 1 - lo`. -/
private theorem chain_lt_length_le :
    ∀ (xs : List Nat) (lo M : Nat),
      IsStrictNatChain xs → (∀ x ∈ xs, lo ≤ x ∧ x ≤ M) → xs.length ≤ M + 1 - lo
  | [], _, _, _, _ => Nat.zero_le _
  | [x], lo, M, _, hbd => by
    obtain ⟨h1, h2⟩ := hbd x List.mem_cons_self
    simp only [List.length_cons, List.length_nil]
    omega
  | x :: y :: rest, lo, M, ⟨hxy, hch2⟩, hbd => by
    have hx := hbd x List.mem_cons_self
    have hbd_tail : ∀ z ∈ (y :: rest), x + 1 ≤ z ∧ z ≤ M := by
      intro z hz
      have hzM := (hbd z (List.mem_cons_of_mem _ hz)).2
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact ⟨by omega, hzM⟩
      · have := isStrictNatChain_head_lt hch2 z hrest
        exact ⟨by omega, hzM⟩
    have ih := chain_lt_length_le (y :: rest) (x + 1) M hch2 hbd_tail
    simp only [List.length_cons] at ih ⊢
    omega

/-- **Universal Exact Concept-Lattice Height `5` of `bipartiteEncode E`
(`bipartiteEncode_exact_height_five`)**:
For EVERY isolate-free bipartite graph `E : Fin p → Fin q → Bool` (`2 ≤ p`, `2 ≤ q`):
1. Every strict chain of concept intents of `bipartiteEncode E` has length at most `5`;
2. There exists an explicit strict chain `⊥ ⊂ {x₀} ⊂ X ⊂ R_{y₀} ⊂ ⊤` of length `5`. -/
theorem bipartiteEncode_exact_height_five {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E) :
    (∀ L : List (Fin (p + numEdges E) → Bool),
      IsStrictIntentChain (bipartiteEncode E) L → L.length ≤ 5) ∧
    (∃ L : List (Fin (p + numEdges E) → Bool),
      IsStrictIntentChain (bipartiteEncode E) L ∧ L.length = 5) := by
  let rankZ (z : Fin (p + numEdges E) → Bool) : Nat :=
    @dite _ (∃ c : BipIntentCode E, evalBipCode c = z) (Classical.propDecidable _)
      (fun h => bipCodeRank (Classical.choose h)) (fun _ => 0)
  have hrank_eval : ∀ c : BipIntentCode E, rankZ (evalBipCode c) = bipCodeRank c := by
    intro c
    have hex : ∃ c' : BipIntentCode E, evalBipCode c' = evalBipCode c := ⟨c, rfl⟩
    dsimp only [rankZ]
    rw [dif_pos hex]
    exact congrArg bipCodeRank (evalBipCode_inj hp hq hiso (Classical.choose_spec hex))
  constructor
  · intro L hL
    have hmap : IsStrictNatChain (L.map rankZ) ∧ ∀ r ∈ L.map rankZ, 0 ≤ r ∧ r ≤ 4 := by
      induction L with
      | nil => exact ⟨trivial, fun _ hr => nomatch hr⟩
      | cons z rest ih =>
        cases rest with
        | nil =>
          obtain ⟨c, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z).mp hL
          simp only [List.map_cons, List.map_nil, List.mem_singleton]
          refine ⟨trivial, fun r hr => ?_⟩
          rw [hr, hrank_eval c]
          exact ⟨Nat.zero_le _, bipCodeRank_le_four c⟩
        | cons w tl =>
          obtain ⟨hz, ⟨hsub, hne⟩, hrest⟩ := hL
          obtain ⟨cz, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z).mp hz
          have hw : IsIntentOf (bipartiteEncode E) w := by
            cases tl with
            | nil => exact hrest
            | cons _ _ => exact hrest.1
          obtain ⟨cw, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso w).mp hw
          obtain ⟨hch_rest, hbd_rest⟩ := ih hrest
          have hlt_zw : rankZ (evalBipCode cz) < rankZ (evalBipCode cw) := by
            rw [hrank_eval cz, hrank_eval cw]
            exact bipCodeRank_strict_mono
              ((evalBipCode_sub_iff hp hq hiso cz cw).mp hsub)
              (fun hc => hne (congrArg evalBipCode hc))
          simp only [List.map_cons]
          exact ⟨⟨hlt_zw, hch_rest⟩, fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · rw [hrank_eval cz]
              exact ⟨Nat.zero_le _, bipCodeRank_le_four cz⟩
            · exact hbd_rest r hr'⟩
    have hlen := chain_lt_length_le (L.map rankZ) 0 4 hmap.1 hmap.2
    rw [List.length_map] at hlen
    exact hlen
  · let x₀ : Fin p := ⟨0, by omega⟩
    let y₀ : Fin q := ⟨0, by omega⟩
    let codes : List (BipIntentCode E) := [.bot, .single x₀, .partX, .high y₀, .top]
    refine ⟨codes.map evalBipCode, ?_, by simp [codes]⟩
    have hstep : ∀ (c₁ c₂ : BipIntentCode E),
        bipCodeLe c₁ c₂ = true → c₁ ≠ c₂ →
        BoolSub (evalBipCode c₁) (evalBipCode c₂) ∧ evalBipCode c₁ ≠ evalBipCode c₂ := by
      intro c₁ c₂ hle hne
      exact ⟨(evalBipCode_sub_iff hp hq hiso c₁ c₂).mpr hle,
        fun heq => hne (evalBipCode_inj hp hq hiso heq)⟩
    dsimp only [codes, List.map, IsStrictIntentChain]
    refine ⟨evalBipCode_isIntentOf hp hq hiso .bot,
      hstep .bot (.single x₀) rfl (by simp),
      evalBipCode_isIntentOf hp hq hiso (.single x₀),
      hstep (.single x₀) .partX rfl (by simp),
      evalBipCode_isIntentOf hp hq hiso .partX,
      hstep .partX (.high y₀) rfl (by simp),
      evalBipCode_isIntentOf hp hq hiso (.high y₀),
      hstep (.high y₀) .top rfl (by simp),
      evalBipCode_isIntentOf hp hq hiso .top⟩

/-- Duplicate-free enumeration of all `3 + p + numEdges E + q` codes in `BipIntentCode E`. -/
def allBipCodes {p q : Nat} (E : Fin p → Fin q → Bool) : List (BipIntentCode E) :=
  ([BipIntentCode.bot, BipIntentCode.partX, BipIntentCode.top] ++
    (finList p).map BipIntentCode.single) ++
    ((finList (numEdges E)).map BipIntentCode.priv ++
      (finList q).map BipIntentCode.high)

theorem mem_allBipCodes {p q : Nat} (E : Fin p → Fin q → Bool) (c : BipIntentCode E) :
    c ∈ allBipCodes E := by
  unfold allBipCodes
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  cases c with
  | bot => exact Or.inl (Or.inl (Or.inl rfl))
  | partX => exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  | top => exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
  | single x => exact Or.inl (Or.inr ⟨x, mem_finList x, rfl⟩)
  | priv e => exact Or.inr (Or.inl ⟨e, mem_finList e, rfl⟩)
  | high y => exact Or.inr (Or.inr ⟨y, mem_finList y, rfl⟩)

private theorem nodup_append_disj {α : Type} :
    ∀ {A B : List α}, A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) → (A ++ B).Nodup
  | [], _, _, hB, _ => hB
  | a :: as, B, hA, hB, hd => by
    rw [List.nodup_cons] at hA
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    exact ⟨fun hm => hm.elim hA.1 (hd a List.mem_cons_self),
      nodup_append_disj hA.2 hB (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩

private theorem nodup_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨b, hb, hfb⟩ => h.1 (hinj b a hfb ▸ hb), nodup_map_inj hinj h.2⟩

theorem nodup_allBipCodes {p q : Nat} (E : Fin p → Fin q → Bool) :
    (allBipCodes E).Nodup := by
  unfold allBipCodes
  have h3 : ([BipIntentCode.bot, BipIntentCode.partX, BipIntentCode.top] : List (BipIntentCode E)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    simp
  have hS : ((finList p).map (BipIntentCode.single : Fin p → BipIntentCode E)).Nodup :=
    nodup_map_inj (fun _ _ h => by injection h) (nodup_finList p)
  have hP : ((finList (numEdges E)).map (BipIntentCode.priv : Fin (numEdges E) → BipIntentCode E)).Nodup :=
    nodup_map_inj (fun _ _ h => by injection h) (nodup_finList (numEdges E))
  have hH : ((finList q).map (BipIntentCode.high : Fin q → BipIntentCode E)).Nodup :=
    nodup_map_inj (fun _ _ h => by injection h) (nodup_finList q)
  have hL : (([BipIntentCode.bot, BipIntentCode.partX, BipIntentCode.top] : List (BipIntentCode E)) ++
      (finList p).map BipIntentCode.single).Nodup := by
    refine nodup_append_disj h3 hS ?_
    intro c hc hm
    rw [List.mem_map] at hm
    obtain ⟨_, _, rfl⟩ := hm
    simp at hc
  have hR : (((finList (numEdges E)).map (BipIntentCode.priv : Fin (numEdges E) → BipIntentCode E)) ++
      (finList q).map BipIntentCode.high).Nodup := by
    refine nodup_append_disj hP hH ?_
    intro c hc hm
    rw [List.mem_map] at hc hm
    obtain ⟨_, _, rfl⟩ := hc
    obtain ⟨_, _, heq⟩ := hm
    cases heq
  refine nodup_append_disj hL hR ?_
  intro c hc hm
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc hm
  rcases hm with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
  · rcases hc with (h | h | h) | ⟨_, _, h⟩ <;> cases h

/-- **Exact Linear Concept-Intent Enumeration (`bipartiteEncode_exact_intent_list`)**:
For every isolate-free bipartite graph `E : Fin p → Fin q → Bool` (`2 ≤ p`, `2 ≤ q`),
`(allBipCodes E).map evalBipCode` is a duplicate-free list of exact length
`3 + p + numEdges E + q` enumerating ALL concept intents of `bipartiteEncode E`. -/
theorem bipartiteEncode_exact_intent_list {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E) :
    let intents := (allBipCodes E).map (evalBipCode (E := E))
    intents.Nodup ∧
    intents.length = 3 + p + numEdges E + q ∧
    (∀ z : Fin (p + numEdges E) → Bool, z ∈ intents ↔ IsIntentOf (bipartiteEncode E) z) := by
  dsimp only
  refine ⟨nodup_map_inj (fun _ _ h => evalBipCode_inj hp hq hiso h) (nodup_allBipCodes E), ?_, ?_⟩
  · unfold allBipCodes
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil, length_finList]
    omega
  · intro z
    rw [List.mem_map, bipartiteEncode_isIntentOf_iff hp hq hiso z]
    exact ⟨fun ⟨c, _, hz⟩ => ⟨c, hz⟩, fun ⟨c, hz⟩ => ⟨c, mem_allBipCodes E c, hz⟩⟩

end BipartiteEncodeStructure

/-! ## Section 3: Exact Reduction from Graph Treewidth to Height-5 `Γ`-Free Bag Width -/

section TreewidthToHeightFiveWidth

/-- Strict upper-triangular adjacency matrix of `G`, orienting each undirected edge `{u, v}` with
`u < v`. -/
def upperAdj {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Bool :=
  fun u v => decide (u.val < v.val) && G.adj u v

/-- Number of undirected edges of `G`. -/
abbrev numGraphEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  numEdges (upperAdj G)

/-- Smaller endpoint `u_e` of undirected edge `e : Fin (numGraphEdges G)`. -/
def graphEdgeU {n : Nat} (G : SimpleGraph n) (e : Fin (numGraphEdges G)) : Fin n :=
  edgeEndX (upperAdj G) e

/-- Larger endpoint `v_e` of undirected edge `e : Fin (numGraphEdges G)`. -/
def graphEdgeV {n : Nat} (G : SimpleGraph n) (e : Fin (numGraphEdges G)) : Fin n :=
  edgeEndY (upperAdj G) e

theorem graphEdge_lt {n : Nat} (G : SimpleGraph n) (e : Fin (numGraphEdges G)) :
    (graphEdgeU G e).val < (graphEdgeV G e).val := by
  have hv := edge_valid (upperAdj G) e
  dsimp only [upperAdj] at hv
  rw [Bool.and_eq_true] at hv
  exact of_decide_eq_true hv.1

theorem graphEdge_ne {n : Nat} (G : SimpleGraph n) (e : Fin (numGraphEdges G)) :
    graphEdgeU G e ≠ graphEdgeV G e := by
  have hlt := graphEdge_lt G e
  exact fun heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt

theorem graphEdge_adj {n : Nat} (G : SimpleGraph n) (e : Fin (numGraphEdges G)) :
    G.adj (graphEdgeU G e) (graphEdgeV G e) = true := by
  have hv := edge_valid (upperAdj G) e
  dsimp only [upperAdj] at hv
  rw [Bool.and_eq_true] at hv
  exact hv.2

theorem exists_graphEdge_of_adj {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (hadj : G.adj u v = true) :
    ∃ e : Fin (numGraphEdges G),
      (graphEdgeU G e = u ∧ graphEdgeV G e = v) ∨
      (graphEdgeU G e = v ∧ graphEdgeV G e = u) := by
  have hne : u ≠ v := fun heq => by
    rw [heq, G.irrefl v] at hadj
    exact Bool.false_ne_true hadj
  by_cases hlt : u.val < v.val
  · have hup : upperAdj G u v = true := by
      dsimp only [upperAdj]
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true hlt, hadj⟩
    obtain ⟨e, hu, hv⟩ := exists_edge_of_adj hup
    exact ⟨e, Or.inl ⟨hu, hv⟩⟩
  · have hgt : v.val < u.val := by
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    have hup : upperAdj G v u = true := by
      dsimp only [upperAdj]
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true hgt, G.symm v u ▸ hadj⟩
    obtain ⟨e, hv, hu⟩ := exists_edge_of_adj hup
    exact ⟨e, Or.inr ⟨hv, hu⟩⟩

theorem numGraphEdges_pos {n : Nat} {G : SimpleGraph n} (hn : 2 ≤ n)
    (hiso : NoGraphIsolates G) : 1 ≤ numGraphEdges G := by
  obtain ⟨v, hadj⟩ := hiso ⟨0, by omega⟩
  obtain ⟨e, _⟩ := exists_graphEdge_of_adj hadj
  have := e.isLt
  omega

/-- Number of subdivided edge-copy vertices `(w + 1)` per edge of `G`. -/
abbrev thickYCount {n : Nat} (G : SimpleGraph n) (w : Nat) : Nat :=
  numGraphEdges G * (w + 1)

theorem thickYCount_ge_two {n : Nat} {G : SimpleGraph n} (hn : 2 ≤ n)
    (hiso : NoGraphIsolates G) {w : Nat} (hw : 1 ≤ w) :
    2 ≤ thickYCount G w := by
  dsimp only [thickYCount]
  have hm : 1 ≤ numGraphEdges G := numGraphEdges_pos hn hiso
  have hw1 : 2 ≤ w + 1 := by omega
  have hmul : 1 * 2 ≤ numGraphEdges G * (w + 1) := Nat.mul_le_mul hm hw1
  omega

/-- Underlying graph edge `e : Fin (numGraphEdges G)` of thickened copy `y`. -/
def yEdge {n : Nat} (G : SimpleGraph n) (w : Nat) (y : Fin (thickYCount G w)) :
    Fin (numGraphEdges G) :=
  ⟨y.val / (w + 1), by
    have hlt : y.val < (w + 1) * numGraphEdges G := by
      rw [Nat.mul_comm]
      exact y.isLt
    exact Nat.div_lt_of_lt_mul hlt⟩

/-- `k`-th parallel copy (`k : Fin (w + 1)`) of undirected edge `e : Fin (numGraphEdges G)`. -/
def mkThickY {n : Nat} (G : SimpleGraph n) (w : Nat)
    (e : Fin (numGraphEdges G)) (k : Fin (w + 1)) : Fin (thickYCount G w) :=
  ⟨(w + 1) * e.val + k.val, by
    dsimp only [thickYCount]
    have he1 : (w + 1) * (e.val + 1) ≤ (w + 1) * numGraphEdges G :=
      Nat.mul_le_mul_left (w + 1) e.isLt
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (w + 1) (numGraphEdges G)] at he1
    have hk := k.isLt
    omega⟩

theorem yEdge_mkThickY {n : Nat} (G : SimpleGraph n) (w : Nat)
    (e : Fin (numGraphEdges G)) (k : Fin (w + 1)) :
    yEdge G w (mkThickY G w e k) = e := by
  apply Fin.ext
  dsimp only [yEdge, mkThickY]
  have hcomm : (w + 1) * e.val + k.val = k.val + (w + 1) * e.val := Nat.add_comm _ _
  rw [hcomm, Nat.add_mul_div_left k.val e.val (by omega), Nat.div_eq_of_lt k.isLt, Nat.zero_add]

theorem mkThickY_inj {n : Nat} (G : SimpleGraph n) (w : Nat)
    (e : Fin (numGraphEdges G)) {k₁ k₂ : Fin (w + 1)}
    (heq : mkThickY G w e k₁ = mkThickY G w e k₂) : k₁ = k₂ := by
  have hv := congrArg Fin.val heq
  dsimp only [mkThickY] at hv
  exact Fin.ext (Nat.add_left_cancel hv)

/-- `(w + 1)`-thickened vertex-edge incidence bipartite graph `I_{w+1}(G)` on
`X = Fin n` and `Y = Fin (numGraphEdges G * (w + 1))`. Each undirected edge `e = {u_e, v_e}`
of `G` is replaced by `w + 1` parallel degree-2 vertices in `Y` adjacent to `u_e` and `v_e`. -/
def thickenedIncidence {n : Nat} (G : SimpleGraph n) (w : Nat) :
    Fin n → Fin (thickYCount G w) → Bool :=
  fun x y =>
    let e := yEdge G w y
    decide (x = graphEdgeU G e ∨ x = graphEdgeV G e)

theorem thickenedIncidence_noIsolates {n : Nat} {G : SimpleGraph n}
    (hiso : NoGraphIsolates G) (w : Nat) :
    NoIsolates (thickenedIncidence G w) := by
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨v, hadj⟩ := hiso x
    obtain ⟨e, huv⟩ := exists_graphEdge_of_adj hadj
    let y := mkThickY G w e ⟨0, by omega⟩
    refine ⟨y, ?_⟩
    dsimp only [thickenedIncidence]
    rw [yEdge_mkThickY]
    rcases huv with ⟨hu, _⟩ | ⟨_, hu⟩
    · exact decide_eq_true (Or.inl hu.symm)
    · exact decide_eq_true (Or.inr hu.symm)
  · intro y
    refine ⟨graphEdgeU G (yEdge G w y), ?_⟩
    dsimp only [thickenedIncidence]
    exact decide_eq_true (Or.inl rfl)

/-- Attach `q` pendant leaf nodes `m + y` (`y : Fin q`) to existing tree nodes `attach y : Fin m`. -/
private def addPendantLeaves {m q : Nat} (t : FinRootedTree m) (attach : Fin q → Fin m) :
    FinRootedTree (m + q) where
  root := ⟨t.root.val, by have := t.root.isLt; omega⟩
  parent v :=
    if hv : v.val < m then
      ⟨(t.parent ⟨v.val, hv⟩).val, by have := (t.parent ⟨v.val, hv⟩).isLt; omega⟩
    else
      ⟨(attach ⟨v.val - m, by omega⟩).val, by have := (attach ⟨v.val - m, by omega⟩).isLt; omega⟩
  depth v :=
    if hv : v.val < m then
      t.depth ⟨v.val, hv⟩
    else
      t.depth (attach ⟨v.val - m, by omega⟩) + 1
  depth_root := by
    dsimp only
    rw [dif_pos t.root.isLt]
    exact t.depth_root
  parent_root := by
    apply Fin.ext
    dsimp only
    rw [dif_pos t.root.isLt]
    exact congrArg Fin.val t.parent_root
  depth_parent x hx := by
    dsimp only
    by_cases hxm : x.val < m
    · simp only [dif_pos hxm]
      have hp_lt : (t.parent ⟨x.val, hxm⟩).val < m := (t.parent ⟨x.val, hxm⟩).isLt
      rw [dif_pos hp_lt]
      have h_eta : (⟨(t.parent ⟨x.val, hxm⟩).val, hp_lt⟩ : Fin m) = t.parent ⟨x.val, hxm⟩ :=
        Fin.ext rfl
      rw [h_eta]
      have hx_ne : (⟨x.val, hxm⟩ : Fin m) ≠ t.root := fun heq =>
        hx (Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
      exact t.depth_parent ⟨x.val, hxm⟩ hx_ne
    · simp only [dif_neg hxm]
      have ha_lt : (attach ⟨x.val - m, by omega⟩).val < m := (attach ⟨x.val - m, by omega⟩).isLt
      rw [dif_pos ha_lt]

private theorem addPendantLeaves_iterParent_old {m q : Nat} (t : FinRootedTree m)
    (attach : Fin q → Fin m) :
    ∀ (k : Nat) (u : Fin m),
      iterParent (addPendantLeaves t attach) k ⟨u.val, by have := u.isLt; omega⟩ =
        ⟨(iterParent t k u).val, by have := (iterParent t k u).isLt; omega⟩
  | 0, _ => rfl
  | k + 1, u => by
    simp only [iterParent]
    have hp : (addPendantLeaves t attach).parent ⟨u.val, by have := u.isLt; omega⟩ =
        ⟨(t.parent u).val, by have := (t.parent u).isLt; omega⟩ := by
      apply Fin.ext
      dsimp only [addPendantLeaves]
      rw [dif_pos u.isLt]
    rw [hp]
    exact addPendantLeaves_iterParent_old t attach k (t.parent u)

private theorem addPendantLeaves_parent_lt {m q : Nat} (t : FinRootedTree m)
    (attach : Fin q → Fin m) (x : Fin (m + q)) :
    ((addPendantLeaves t attach).parent x).val < m := by
  dsimp only [addPendantLeaves]
  split
  · exact (t.parent _).isLt
  · exact (attach _).isLt

private theorem addPendantLeaves_iterParent_succ_lt {m q : Nat} (t : FinRootedTree m)
    (attach : Fin q → Fin m) (k : Nat) (x : Fin (m + q)) :
    (iterParent (addPendantLeaves t attach) (k + 1) x).val < m := by
  simp only [iterParent]
  have hp_lt : ((addPendantLeaves t attach).parent x).val < m :=
    addPendantLeaves_parent_lt t attach x
  let pOld : Fin m := ⟨((addPendantLeaves t attach).parent x).val, hp_lt⟩
  have hp_eq : (addPendantLeaves t attach).parent x =
      ⟨pOld.val, by have := pOld.isLt; omega⟩ := Fin.ext rfl
  rw [hp_eq, addPendantLeaves_iterParent_old]
  exact (iterParent t k pOld).isLt

private theorem addPendantLeaves_anc_old_iff {m q : Nat} (t : FinRootedTree m)
    (attach : Fin q → Fin m) (u v : Fin m) :
    anc (addPendantLeaves t attach)
      ⟨u.val, by have := u.isLt; omega⟩
      ⟨v.val, by have := v.isLt; omega⟩ ↔ anc t u v := by
  let t' := addPendantLeaves t attach
  have hdu : t'.depth ⟨u.val, by have := u.isLt; omega⟩ = t.depth u := by
    dsimp only [t', addPendantLeaves]; rw [dif_pos u.isLt]
  have hdv : t'.depth ⟨v.val, by have := v.isLt; omega⟩ = t.depth v := by
    dsimp only [t', addPendantLeaves]; rw [dif_pos v.isLt]
  unfold anc
  rw [hdu, hdv, addPendantLeaves_iterParent_old]
  constructor
  · rintro ⟨hd, hi⟩
    exact ⟨hd, Fin.ext (by have hv := congrArg Fin.val hi; exact hv)⟩
  · rintro ⟨hd, hi⟩
    exact ⟨hd, Fin.ext (by have hv := congrArg Fin.val hi; exact hv)⟩

private theorem root_singleton {m : Nat} (t : FinRootedTree m) (u : Fin m) :
    Root t (fun b => decide (b = u) = true) u := by
  refine ⟨decide_eq_true rfl, ?_, ?_⟩
  · intro x hx
    rw [of_decide_eq_true hx]
    exact anc_refl t u
  · intro x y hx huy hyx
    have hxu : x = u := of_decide_eq_true hx
    rw [hxu] at hyx
    have hd1 := huy.1
    have hd2 := hyx.1
    have hzero : t.depth u - t.depth y = 0 := by omega
    have heq := hyx.2
    rw [hzero] at heq
    change u = y at heq
    exact decide_eq_true heq.symm

private theorem root_addPendantLeaves {m q : Nat} (t : FinRootedTree m)
    (attach : Fin q → Fin m) {P : Fin m → Prop} {r : Fin m}
    (hr : Root t P r) (L : Fin q → Prop)
    (hL : ∀ y : Fin q, L y → P (attach y)) :
    Root (addPendantLeaves t attach)
      (fun v => if hv : v.val < m then P ⟨v.val, hv⟩ else L ⟨v.val - m, by omega⟩)
      ⟨r.val, by have := r.isLt; omega⟩ := by
  let t' := addPendantLeaves t attach
  let r' : Fin (m + q) := ⟨r.val, by have := r.isLt; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dif_pos r.isLt]
    exact hr.mem
  · intro x hx
    by_cases hxm : x.val < m
    · rw [dif_pos hxm] at hx
      exact (addPendantLeaves_anc_old_iff t attach r ⟨x.val, hxm⟩).mpr (hr.above hx)
    · rw [dif_neg hxm] at hx
      let y : Fin q := ⟨x.val - m, by omega⟩
      have hpa : P (attach y) := hL y hx
      have hanc_ra : anc t' r' ⟨(attach y).val, by have := (attach y).isLt; omega⟩ :=
        (addPendantLeaves_anc_old_iff t attach r (attach y)).mpr (hr.above hpa)
      have hpar_eq : t'.parent x = ⟨(attach y).val, by have := (attach y).isLt; omega⟩ := by
        apply Fin.ext; dsimp only [t', addPendantLeaves]; rw [dif_neg hxm]
      rw [← hpar_eq] at hanc_ra
      exact anc_trans t' hanc_ra (anc_parent t' x)
  · intro x z hx hrz hzx
    by_cases hzm : z.val < m
    · rw [dif_pos hzm]
      have hrz_old : anc t r ⟨z.val, hzm⟩ :=
        (addPendantLeaves_anc_old_iff t attach r ⟨z.val, hzm⟩).mp hrz
      by_cases hxm : x.val < m
      · rw [dif_pos hxm] at hx
        exact hr.path hx hrz_old ((addPendantLeaves_anc_old_iff t attach ⟨z.val, hzm⟩ ⟨x.val, hxm⟩).mp hzx)
      · rw [dif_neg hxm] at hx
        let y : Fin q := ⟨x.val - m, by omega⟩
        have hpa : P (attach y) := hL y hx
        have hpar_eq : t'.parent x = ⟨(attach y).val, by have := (attach y).isLt; omega⟩ := by
          apply Fin.ext; dsimp only [t', addPendantLeaves]; rw [dif_neg hxm]
        -- Since `z.val < m ≤ x.val`, `z ≠ x`, so `t'.depth z < t'.depth x`, hence `anc t' z (t'.parent x)`
        have hdiff_ne : t'.depth x - t'.depth z ≠ 0 := by
          intro h0
          have heq := hzx.2
          rw [h0] at heq
          change x = z at heq
          have hval := congrArg Fin.val heq
          omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdiff_ne
        have hx_ne_root : x ≠ t'.root := by
          intro hr_eq
          have hval := congrArg Fin.val hr_eq
          dsimp only [t', addPendantLeaves] at hval
          have := t.root.isLt
          omega
        have hdp : t'.depth (t'.parent x) + 1 = t'.depth x := t'.depth_parent x hx_ne_root
        have hzx_par : anc t' z (t'.parent x) := by
          refine ⟨by have := hzx.1; omega, ?_⟩
          have hk_eq : t'.depth (t'.parent x) - t'.depth z = k := by omega
          rw [hk_eq]
          have hi := hzx.2
          rw [hk] at hi
          exact hi
        rw [hpar_eq] at hzx_par
        have hza_old : anc t ⟨z.val, hzm⟩ (attach y) :=
          (addPendantLeaves_anc_old_iff t attach ⟨z.val, hzm⟩ (attach y)).mp hzx_par
        exact hr.path hpa hrz_old hza_old
    · -- `z.val ≥ m`: since every `iterParent t' (k + 1) x` has `.val < m`, we must have `x = z`
      have hdiff_zero : t'.depth x - t'.depth z = 0 := by
        cases hdiff : t'.depth x - t'.depth z with
        | zero => rfl
        | succ k =>
          have hi := hzx.2
          rw [hdiff] at hi
          have hlt_m := addPendantLeaves_iterParent_succ_lt t attach k x
          rw [hi] at hlt_m
          exact False.elim (hzm hlt_m)
      have heq := hzx.2
      rw [hdiff_zero] at heq
      change x = z at heq
      rw [← heq]
      exact hx

/-- Helper for the backward direction of `thickenedIncidence_bipCharge_iff_treewidth`:
if `(a, c)` are the two endpoints of edge `e` ordered so `depth (rootX a) ≤ depth (rootX c)`,
their vertex subtrees in any width-`w` bipartite charge decomposition of `thickenedIncidence G w`
must intersect. -/
private theorem thickened_edge_subtrees_intersect {n m w : Nat} {G : SimpleGraph n}
    (t : FinRootedTree m)
    (bagX : Fin m → Fin n → Bool) (bagY : Fin m → Fin (thickYCount G w) → Bool)
    (rootX : Fin n → Fin m) (rootY : Fin (thickYCount G w) → Fin m)
    (hrootX : ∀ x : Fin n, Root t (fun b => bagX b x = true) (rootX x))
    (hrootY : ∀ y : Fin (thickYCount G w), Root t (fun b => bagY b y = true) (rootY y))
    (hcov : ∀ (x : Fin n) (y : Fin (thickYCount G w)), thickenedIncidence G w x y = true →
      ∃ b : Fin m, bagX b x = true ∧ bagY b y = true)
    (hcardY : ∀ b : Fin m, ((finList (thickYCount G w)).filter (bagY b)).length ≤ w)
    (e : Fin (numGraphEdges G)) {a c : Fin n}
    (ha_inc : a = graphEdgeU G e ∨ a = graphEdgeV G e)
    (hc_inc : c = graphEdgeU G e ∨ c = graphEdgeV G e)
    (hd_ac : t.depth (rootX a) ≤ t.depth (rootX c)) :
    ∃ b : Fin m, bagX b a = true ∧ bagX b c = true := by
  apply Classical.byContradiction
  intro hdisj
  have hallY : ∀ k : Fin (w + 1), bagY (rootX c) (mkThickY G w e k) = true := by
    intro k
    let yk := mkThickY G w e k
    have hay : thickenedIncidence G w a yk = true := by
      dsimp only [thickenedIncidence, yk]; rw [yEdge_mkThickY]; exact decide_eq_true ha_inc
    have hcy : thickenedIncidence G w c yk = true := by
      dsimp only [thickenedIncidence, yk]; rw [yEdge_mkThickY]; exact decide_eq_true hc_inc
    obtain ⟨b₁, hb₁a, hb₁y⟩ := hcov a yk hay
    obtain ⟨b₂, hb₂c, hb₂y⟩ := hcov c yk hcy
    have hdy : t.depth (rootY yk) ≤ t.depth (rootX c) := by
      apply Classical.byContradiction
      intro hnot_le
      have hd_cy : t.depth (rootX c) ≤ t.depth (rootY yk) := by omega
      have hanc_cy : anc t (rootX c) (rootY yk) :=
        (enter (hrootX c) (hrootY yk) ⟨b₂, hb₂c, hb₂y⟩ hd_cy).1
      have hanc_cb1 : anc t (rootX c) b₁ :=
        anc_trans t hanc_cy ((hrootY yk).above hb₁y)
      have hanc_ab1 : anc t (rootX a) b₁ := (hrootX a).above hb₁a
      have hanc_ac : anc t (rootX a) (rootX c) :=
        anc_along t hanc_ab1 hanc_cb1 hd_ac
      have ha_rc : bagX (rootX c) a = true :=
        (hrootX a).path hb₁a hanc_ac hanc_cb1
      exact hdisj ⟨rootX c, ha_rc, (hrootX c).mem⟩
    exact (enter (hrootY yk) (hrootX c) ⟨b₂, hb₂y, hb₂c⟩ hdy).2
  let copies : List (Fin (thickYCount G w)) := (finList (w + 1)).map (mkThickY G w e)
  have hnd : copies.Nodup :=
    nodup_map_inj (fun _ _ h => mkThickY_inj G w e h) (nodup_finList (w + 1))
  have hsub : ∀ y ∈ copies, y ∈ (finList (thickYCount G w)).filter (bagY (rootX c)) := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_filter]
    exact ⟨mem_finList _, hallY k⟩
  have hlen := NPCompleteness.nodup_length_le_of_subset hnd hsub
  have hclen : copies.length = w + 1 := by
    simp [copies, length_finList]
  have hbound := hcardY (rootX c)
  omega

/-- **Thickened Incidence Charge Equivalence (`thickenedIncidence_bipCharge_iff_treewidth`)**:
For every isolate-free simple graph `G` on `n ≥ 2` vertices and every `w ≥ 1`,
`GraphTreewidthLe G (w - 1) ↔ BipChargeLe (thickenedIncidence G w) w`. -/
theorem thickenedIncidence_bipCharge_iff_treewidth {n : Nat} {G : SimpleGraph n}
    (hn : 2 ≤ n) (hiso : NoGraphIsolates G) {w : Nat} (hw : 1 ≤ w) :
    GraphTreewidthLe G (w - 1) ↔ BipChargeLe (thickenedIncidence G w) w := by
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hedge, hcard⟩
    by_cases hw2 : 2 ≤ w
    · let q := thickYCount G w
      have hex_bag : ∀ e : Fin (numGraphEdges G),
          ∃ b : Fin m, bag b (graphEdgeU G e) = true ∧ bag b (graphEdgeV G e) = true :=
        fun e => hedge _ _ (graphEdge_adj G e)
      let edgeBag : Fin (numGraphEdges G) → Fin m := fun e => Classical.choose (hex_bag e)
      have hedgeBag : ∀ e : Fin (numGraphEdges G),
          bag (edgeBag e) (graphEdgeU G e) = true ∧ bag (edgeBag e) (graphEdgeV G e) = true :=
        fun e => Classical.choose_spec (hex_bag e)
      let attach : Fin q → Fin m := fun y => edgeBag (yEdge G w y)
      let t' := addPendantLeaves t attach
      let bagX' : Fin (m + q) → Fin n → Bool := fun b x =>
        if hb : b.val < m then bag ⟨b.val, hb⟩ x
        else thickenedIncidence G w x ⟨b.val - m, by omega⟩
      let bagY' : Fin (m + q) → Fin q → Bool := fun b y =>
        decide (b = ⟨m + y.val, by omega⟩)
      let rootX' : Fin n → Fin (m + q) := fun x =>
        ⟨(rootOf x).val, by have := (rootOf x).isLt; omega⟩
      let rootY' : Fin q → Fin (m + q) := fun y =>
        ⟨m + y.val, by omega⟩
      refine ⟨m + q, t', bagX', bagY', rootX', rootY', ?_, ?_, ?_, ?_⟩
      · intro x
        have hpred : (fun b : Fin (m + q) => bagX' b x = true) =
            (fun b : Fin (m + q) =>
              if hb : b.val < m then bag ⟨b.val, hb⟩ x = true
              else thickenedIncidence G w x ⟨b.val - m, by omega⟩ = true) := by
          funext b
          dsimp only [bagX']
          split <;> rfl
        rw [hpred]
        refine root_addPendantLeaves t attach (hroot x)
          (fun y => thickenedIncidence G w x y = true) ?_
        intro y hy
        dsimp only [thickenedIncidence] at hy
        rcases of_decide_eq_true hy with hxu | hxv
        · rw [hxu]; exact (hedgeBag (yEdge G w y)).1
        · rw [hxv]; exact (hedgeBag (yEdge G w y)).2
      · intro y
        exact root_singleton t' (rootY' y)
      · intro x y hxy
        refine ⟨rootY' y, ?_, decide_eq_true rfl⟩
        dsimp only [bagX', rootY']
        rw [dif_neg (by omega)]
        have hy_eq : (⟨m + y.val - m, by omega⟩ : Fin q) = y := Fin.ext (by dsimp only; omega)
        rw [hy_eq]
        exact hxy
      · intro b
        by_cases hbm : b.val < m
        · constructor
          · have hfx : (finList n).filter (bagX' b) = (finList n).filter (bag ⟨b.val, hbm⟩) := by
              apply List.filter_congr
              intro x _
              dsimp only [bagX']
              rw [dif_pos hbm]
            rw [hfx]
            have hc := hcard ⟨b.val, hbm⟩
            omega
          · have hfy : (finList q).filter (bagY' b) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y _ hby
              have heq := congrArg Fin.val (of_decide_eq_true hby)
              dsimp only at heq
              omega
            rw [hfy]
            simp
        · let y₀ : Fin q := ⟨b.val - m, by omega⟩
          let e₀ := yEdge G w y₀
          constructor
          · have hsubX : ∀ x ∈ (finList n).filter (bagX' b),
                x ∈ [graphEdgeU G e₀, graphEdgeV G e₀] := by
              intro x hx
              have hbx : bagX' b x = true := (List.mem_filter.mp hx).2
              dsimp only [bagX'] at hbx
              rw [dif_neg hbm] at hbx
              rcases of_decide_eq_true hbx with hxu | hxv
              · rw [hxu]; exact List.mem_cons_self
              · rw [hxv]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hlenX := NPCompleteness.nodup_length_le_of_subset (nodup_filter_finList _) hsubX
            simp only [List.length_cons, List.length_nil] at hlenX
            omega
          · have hsubY : ∀ y ∈ (finList q).filter (bagY' b), y ∈ [y₀] := by
              intro y hy
              have hby : bagY' b y = true := (List.mem_filter.mp hy).2
              have heq := congrArg Fin.val (of_decide_eq_true hby)
              dsimp only at heq
              have hy_eq : y = y₀ := Fin.ext (by dsimp only [y₀]; omega)
              rw [hy_eq]
              exact List.mem_cons_self
            have hlenY := NPCompleteness.nodup_length_le_of_subset (nodup_filter_finList _) hsubY
            simp only [List.length_cons, List.length_nil] at hlenY
            dsimp only [q] at hlenY ⊢
            omega
    · -- `w = 1`: `GraphTreewidthLe G 0` is impossible since `G` has at least one edge
      have hmE : 1 ≤ numGraphEdges G := numGraphEdges_pos hn hiso
      let e₀ : Fin (numGraphEdges G) := ⟨0, hmE⟩
      let u₀ := graphEdgeU G e₀
      let v₀ := graphEdgeV G e₀
      obtain ⟨b₀, hbu, hbv⟩ := hedge u₀ v₀ (graphEdge_adj G e₀)
      have hne : u₀ ≠ v₀ := graphEdge_ne G e₀
      have hnd : ([u₀, v₀] : List (Fin n)).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        exact ⟨fun hm => hne (by simp at hm; exact hm), List.not_mem_nil, List.Pairwise.nil⟩
      have hsub : ∀ x ∈ ([u₀, v₀] : List (Fin n)), x ∈ (finList n).filter (bag b₀) := by
        intro x hx
        rw [List.mem_filter]
        refine ⟨mem_finList x, ?_⟩
        rcases List.mem_cons.mp hx with hxu | hx2
        · rw [hxu]; exact hbu
        · rcases List.mem_cons.mp hx2 with hxv | hnil
          · rw [hxv]; exact hbv
          · cases hnil
      have hlen := NPCompleteness.nodup_length_le_of_subset hnd hsub
      have hc := hcard b₀
      simp only [List.length_cons, List.length_nil] at hlen
      exact False.elim (by omega)
  · rintro ⟨m, t, bagX, bagY, rootX, rootY, hrootX, hrootY, hcov, hcard⟩
    refine ⟨m, t, bagX, rootX, hrootX, ?_, ?_⟩
    · intro u v hadj
      obtain ⟨e, huv⟩ := exists_graphEdge_of_adj hadj
      have hu_inc : u = graphEdgeU G e ∨ u = graphEdgeV G e := by
        rcases huv with ⟨hu, _⟩ | ⟨_, hu⟩
        · exact Or.inl hu.symm
        · exact Or.inr hu.symm
      have hv_inc : v = graphEdgeU G e ∨ v = graphEdgeV G e := by
        rcases huv with ⟨_, hv⟩ | ⟨hv, _⟩
        · exact Or.inr hv.symm
        · exact Or.inl hv.symm
      by_cases hd : t.depth (rootX u) ≤ t.depth (rootX v)
      · exact thickened_edge_subtrees_intersect t bagX bagY rootX rootY
          hrootX hrootY hcov (fun b => (hcard b).2) e hu_inc hv_inc hd
      · obtain ⟨b, hbv, hbu⟩ := thickened_edge_subtrees_intersect t bagX bagY rootX rootY
          hrootX hrootY hcov (fun b => (hcard b).2) e hv_inc hu_inc (by omega)
        exact ⟨b, hbu, hbv⟩
    · intro b
      have hc := (hcard b).1
      omega

/-- Polynomial-size height-5 `Γ`-free matrix encoding of `(G, w)`:
`treewidthEncode G w := bipartiteEncode (thickenedIncidence G w)`. -/
def treewidthEncode {n : Nat} (G : SimpleGraph n) (w : Nat) :
    Fin (thickYCount G w + numEdges (thickenedIncidence G w)) →
    Fin (n + numEdges (thickenedIncidence G w)) → Bool :=
  bipartiteEncode (thickenedIncidence G w)

/-- **Exact Reduction from Graph Treewidth to Height-5 `Γ`-Free Concept-Lattice Bag Width
(`treewidth_to_heightFive_gammaFree_bagWidth`)**:
For every isolate-free simple graph `G` on `n ≥ 2` vertices and every parameter `w ≥ 1`,
`M := treewidthEncode G w` simultaneously satisfies:
1. **Exact Width Equivalence**: `GraphTreewidthLe G (w - 1) ↔ MatrixBagWidthLe M w`.
2. **Universal `Γ`-Freeness**: `IsGammaFree M` (so `M` is chordal-bipartite and bitree-convex).
3. **Explicit Caterpillar Bitree-Convexity**: `IsBitreeConvex T_C T_R M` on two 1-spine caterpillars.
4. **Universal Constant Lattice Height 5**: every strict chain of concept intents of `M` has at most
   `5` elements, and `M` possesses a strict chain of `5` concept intents.
5. **Exact Linear Concept-Lattice Size**: the concept intents of `M` are enumerated without
   duplicates by a list of exact length `3 + n + numEdges (thickenedIncidence G w) + thickYCount G w`. -/
theorem treewidth_to_heightFive_gammaFree_bagWidth {n : Nat} {G : SimpleGraph n}
    (hn : 2 ≤ n) (hiso : NoGraphIsolates G) {w : Nat} (hw : 1 ≤ w) :
    (GraphTreewidthLe G (w - 1) ↔ MatrixBagWidthLe (treewidthEncode G w) w) ∧
    IsGammaFree (treewidthEncode G w)
      (bipRowKey (thickenedIncidence G w))
      (bipColKey (thickenedIncidence G w)) ∧
    IsBitreeConvex (treewidthEncode G w)
      (bipColTree (by omega) (thickenedIncidence G w))
      (bipRowTree (by have := thickYCount_ge_two hn hiso hw; omega) (thickenedIncidence G w)) ∧
    ((∀ L : List (Fin (n + numEdges (thickenedIncidence G w)) → Bool),
        IsStrictIntentChain (treewidthEncode G w) L → L.length ≤ 5) ∧
      (∃ L : List (Fin (n + numEdges (thickenedIncidence G w)) → Bool),
        IsStrictIntentChain (treewidthEncode G w) L ∧ L.length = 5)) ∧
    (let intents := (allBipCodes (thickenedIncidence G w)).map
        (evalBipCode (E := thickenedIncidence G w));
      intents.Nodup ∧
      intents.length = 3 + n + numEdges (thickenedIncidence G w) + thickYCount G w ∧
      (∀ z, z ∈ intents ↔ IsIntentOf (treewidthEncode G w) z)) := by
  have hq : 2 ≤ thickYCount G w := thickYCount_ge_two hn hiso hw
  have hisoE : NoIsolates (thickenedIncidence G w) := thickenedIncidence_noIsolates hiso w
  dsimp only [treewidthEncode]
  refine ⟨?_, bipartiteEncode_isGammaFree (thickenedIncidence G w),
    bipartiteEncode_isBitreeConvex (by omega) (by omega) (thickenedIncidence G w),
    bipartiteEncode_exact_height_five hn hq hisoE,
    bipartiteEncode_exact_intent_list hn hq hisoE⟩
  rw [bipartiteEncode_matrixBagWidthLe_iff hn hq hisoE w]
  exact thickenedIncidence_bipCharge_iff_treewidth hn hiso hw

end TreewidthToHeightFiveWidth

#print axioms completeGraph_treewidth_exact
#print axioms apexGraph_treewidth_succ_iff
#print axioms treeGraph_treewidth_exact_one
#print axioms cycleGraph_treewidth_exact_two
#print axioms bipartiteEncode_isGammaFree
#print axioms bipartiteEncode_isBitreeConvex
#print axioms bipartiteEncode_exact_height_five
#print axioms bipartiteEncode_exact_intent_list
#print axioms thickenedIncidence_bipCharge_iff_treewidth
#print axioms treewidth_to_heightFive_gammaFree_bagWidth

end ChainBags.ParameterizedWidth
