import Std

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

namespace ChainBags.NPCompleteness

/-!
# NP-Completeness and Parameterized Dichotomy of Chordal-Bipartite Chain-Bag Recognition

We formalize in Lean 4.19.0 (`Std` only, `-DwarningAsError=true`, zero `sorry`) the complete
end-to-end equivalence chain proving `NP`-completeness of `POSET-CHAIN-BAGS`, `LATTICE-CHAIN-BAGS`,
`2-STATE TREE-COLORED GRAPH COMPLETION`, and **totally balanced ($\Gamma$-free) chordal-bipartite**
binary-matrix `CHAIN-BAGS(A)` from unrestricted `3-SAT`, alongside the parameterized row-weight
and poset-height `XP` tractability bounds:

1. **Rooted Bag-Trees, Helly Clique-Roots, and Gavril Sandwich Equivalence**:
   Finite unit-step rooted trees (`FinRootedTree m`), connected rooted subtrees (`Root`, matching
   `SplitCycles.Root`), the finite Helly clique-root lemma (`clique_common_bag`), exact equivalence
   between rooted bag-tree decompositions and Perfect Elimination Ordering sandwiches
   (`hasTreeBagDecomp_iff_hasPEOSandwich`), zero-fill chordality (`peo_chordal`,
   `hasPEOSandwich_imp_hasChordalSandwich`), PEO sub-ear chord forcing (`peo_subear_chord`), and
   $\Gamma$-free chordal bipartiteness (`chordalBipartite_of_gammaFree`).

2. **Parameterized `XP` Dichotomy Bounds (Row Weight and Lattice Height)**:
   If every row of a binary matrix has weight at most `w`, every proper intent has cardinality at
   most `w` (`proper_intent_card_le_row_weight`), forcing every strict chain of intents to have
   length at most `w + 2` (`intent_chain_length_le_row_weight_add_two`). In any `q`-element poset
   of height `h`, every comparability clique is a chain of size at most `h`, and the number of
   subsets of `Fin q` of size at most `h` is bounded by `∑_{d=0}^h q.choose d`
   (`nodup_small_subsets_le_sumChooseLe`).

3. **Stages 1–3 (`Unrestricted 3-SAT <-> Distinct-Var 3-SAT <-> Distinct-Var NAE-3SAT <-> Betweenness`)**:
   Clause padding (`padFormula`), Schaefer's reduction (`toNAE`), and Opatrný's reduction
   (`toBetweenness`) with constructive integer embeddings.

4. **Stage 4 (`Betweenness <-> 2-State TCG`)**:
   4-quartet spine gadget (`tcgAdj`, `tcgCol`), constructive interval-overlap PEO forward witness,
   and backward tree-metric LCA ultrametric extraction (`dL_ultrametric`,
   `dL_four_quartets_between`, `betweenness_iff_tcg`).

5. **Stages 5–6 (`2-State TCG <-> PosetChainBags(\widehat{P}(G)) <-> MatrixChainBags(A_{\le}(G))`)**:
   Closed-form finite lattice $\widehat{P}(G)$ (`PhatElem`, `phatLe`, `phatInf`, `posetCover`),
   exact PEO lift and sub-ear extraction (`coloredGraph_tcg_iff_phat_posetChainBags`), the Universal
   Meet-Semilattice Principal-Ideal Context Theorem (`meetSemilattice_matrixChainBags_iff`),
   closed-form $\Gamma$-free / chordal-bipartite proof for $A_{\le}(\widehat{P}(G))$
   (`phatMatrix_gammaFree`, `phatMatrix_chordalBipartite`), and the master end-to-end equivalences
   (`sat3Indexed_iff_matrixChainBags`, `sat3_iff_matrixChainBags`, `sat123_iff_matrixChainBags`).
-/

/-! ## Basic Combinatorial Helpers -/

/-- Next index modulo `k`. -/
def cycNext (k i : Nat) : Nat :=
  if i + 1 = k then 0 else i + 1

/-- Previous index modulo `k`. -/
def cycPrev (k i : Nat) : Nat :=
  if i = 0 then k - 1 else i - 1

theorem cycNext_lt {k i : Nat} (hi : i < k) : cycNext k i < k := by
  unfold cycNext; split <;> omega

theorem cycPrev_lt {k i : Nat} (hi : i < k) : cycPrev k i < k := by
  unfold cycPrev; split <;> omega

theorem cycNext_prev {k i : Nat} (hi : i < k) : cycNext k (cycPrev k i) = i := by
  unfold cycNext cycPrev
  split <;> split <;> omega

/-- Remove the first occurrence of `a` from a list. -/
def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: bs => if a = b then bs else b :: removeFirst a bs

private theorem removeFirst_length_succ {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∈ l → (removeFirst a l).length + 1 = l.length
  | [], h => nomatch h
  | b :: bs, h => by
    unfold removeFirst
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | hbs
      · exact False.elim (hab rfl)
      · have ih := removeFirst_length_succ a hbs
        omega

private theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, x ≠ a → x ∈ l → x ∈ removeFirst a l
  | [], _, hx => nomatch hx
  | b :: bs, hne, hx => by
    unfold removeFirst
    by_cases hab : a = b
    · subst hab
      rcases List.mem_cons.mp hx with rfl | hbs
      · exact False.elim (hne rfl)
      · simp [hbs]
    · simp only [hab, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hx with rfl | hbs
      · exact .inl rfl
      · exact .inr (mem_removeFirst_of_ne hne hbs)

/-- Any duplicate-free list `u` contained in `v` has `u.length ≤ v.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {u v : List α}, u.Nodup → (∀ x ∈ u, x ∈ v) → u.length ≤ v.length
  | [], _, _, _ => Nat.zero_le _
  | a :: us, v, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not_mem, hnd_us⟩ := hnd
    have ha_in_v : a ∈ v := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ us, x ∈ removeFirst a v := by
      intro x hx
      have hne : x ≠ a := fun h => by subst h; exact ha_not_mem hx
      exact mem_removeFirst_of_ne hne (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_of_subset hnd_us hsub'
    have hlen := removeFirst_length_succ a ha_in_v
    simp only [List.length_cons]
    omega

/-- Existence of a minimizer of `f : Fin k → Nat` for `0 < k`. -/
theorem exists_argmin_fin : ∀ (k : Nat), 0 < k → (f : Fin k → Nat) →
    ∃ i₀ : Fin k, ∀ j : Fin k, f i₀ ≤ f j
  | 0, hk, _ => nomatch hk
  | 1, _, f => ⟨⟨0, Nat.zero_lt_one⟩, fun ⟨j, hj⟩ => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact Nat.le_refl (f ⟨0, Nat.zero_lt_one⟩)⟩
  | n + 2, _, f => by
    obtain ⟨i', hi'⟩ := exists_argmin_fin (n + 1) (Nat.succ_pos n) (fun t => f ⟨t.val, by omega⟩)
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    let cand : Fin (n + 2) := ⟨i'.val, by omega⟩
    by_cases hle : f cand ≤ f last
    · refine ⟨cand, fun j => ?_⟩
      by_cases hj : j.val = n + 1
      · have hjl : j = last := Fin.ext hj
        rw [hjl]; exact hle
      · have h1 := hi' ⟨j.val, by omega⟩
        have heq : (⟨j.val, by omega⟩ : Fin (n + 2)) = j := Fin.ext rfl
        simpa [heq] using h1
    · refine ⟨last, fun j => ?_⟩
      by_cases hj : j.val = n + 1
      · have hjl : j = last := Fin.ext hj
        rw [hjl]; exact Nat.le_refl _
      · have h1 := hi' ⟨j.val, by omega⟩
        have heq : (⟨j.val, by omega⟩ : Fin (n + 2)) = j := Fin.ext rfl
        have h2 : f cand ≤ f j := by simpa [heq] using h1
        omega

/-- Existence of a maximizer of `f : α → Nat` over a nonempty list. -/
theorem exists_argmax_list {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hnil
      · exact Nat.le_refl _
      · nomatch hnil⟩
  | a :: b :: bs, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := exists_argmax_list f (l := b :: bs) (by simp)
    by_cases hle : f m ≤ f a
    · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_trans (hm_max y hrest) hle
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · omega
      · exact hm_max y hrest

private theorem getElem_ne_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i] ≠ l[j] := by
  induction l generalizing i j with
  | nil => nomatch hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    match i, j with
    | 0, 0 => exact absurd rfl hne
    | 0, j' + 1 =>
      intro heq
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [heq] at hnd
      exact hnd.1 (List.getElem_mem _)
    | i' + 1, 0 =>
      intro heq
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [← heq] at hnd
      exact hnd.1 (List.getElem_mem _)
    | i' + 1, j' + 1 =>
      simp only [List.getElem_cons_succ]
      exact ih hnd.2 (by simpa using hi) (by simpa using hj) (by omega)

/-- Enumerate `Fin n` in canonical ascending order `[0, 1, ..., n - 1]`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact x.elim0
  | succ n ih =>
    rcases x with ⟨val, isLt⟩
    cases val with
    | zero => exact List.mem_cons_self
    | succ k =>
      simp only [finList, List.mem_cons]
      right
      exact List.mem_map.mpr ⟨⟨k, by omega⟩, ih _, rfl⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_inj hinj hnd.2⟩
    rintro ⟨b, hb, hfb⟩
    exact hnd.1 (hinj b a hfb ▸ hb)

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    simp only [finList, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)) ih⟩
    intro hmem
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hmem
    exact absurd (congrArg Fin.val hy) (by simp)

/-- Lexicographic encoding `A * K + r` with `r < K`: injectivity and monotonicity. -/
theorem lex_pair_inj {A B K r₁ r₂ : Nat} (hr₁ : r₁ < K) (hr₂ : r₂ < K)
    (heq : A * K + r₁ = B * K + r₂) : A = B ∧ r₁ = r₂ := by
  by_cases hab : A < B
  · have hmul : (A + 1) * K ≤ B * K := Nat.mul_le_mul_right K hab
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · by_cases hba : B < A
    · have hmul : (B + 1) * K ≤ A * K := Nat.mul_le_mul_right K hba
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · have haeq : A = B := by omega
      subst haeq
      exact ⟨rfl, by omega⟩

theorem lex_pair_le_of_lt {A B K r₁ r₂ : Nat} (_ : r₁ < K) (_ : r₂ < K)
    (hlt : A * K + r₁ < B * K + r₂) : A ≤ B := by
  by_cases hba : B < A
  · have hmul : (B + 1) * K ≤ A * K := Nat.mul_le_mul_right K hba
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · omega

/-- Decidable equality for Boolean vectors on `Fin q`. -/
instance decEqFinBool {q : Nat} : DecidableEq (Fin q → Bool) := fun x y =>
  if h : (finList q).all (fun i => x i == y i) = true then
    isTrue (by
      funext i
      have hall := List.all_eq_true.mp h i (mem_finList i)
      exact beq_iff_eq.mp hall)
  else
    isFalse (by
      intro heq
      subst heq
      apply h
      exact List.all_eq_true.mpr (fun _ _ => beq_self_eq_true _))

/-! ## Section 1: Rooted Bag-Trees, Helly Clique-Roots, Gavril Equivalence, and Gamma-Freeness -/

/-- A finite rooted tree on `Fin m` with unit-step parent depths. -/
structure FinRootedTree (m : Nat) where
  root : Fin m
  parent : Fin m → Fin m
  depth : Fin m → Nat
  depth_root : depth root = 0
  parent_root : parent root = root
  depth_parent : ∀ x : Fin m, x ≠ root → depth (parent x) + 1 = depth x

/-- Iterated parent walk in `t`. -/
def iterParent {m : Nat} (t : FinRootedTree m) : Nat → Fin m → Fin m
  | 0, x => x
  | k + 1, x => iterParent t k (t.parent x)

theorem eq_root_of_depth_zero {m : Nat} (t : FinRootedTree m) {x : Fin m}
    (h0 : t.depth x = 0) : x = t.root := by
  exact Classical.byContradiction fun hne => by
    have hp := t.depth_parent x hne
    omega

theorem depth_iterParent {m : Nat} (t : FinRootedTree m) :
    ∀ (k : Nat) (x : Fin m), t.depth (iterParent t k x) = t.depth x - k
  | 0, x => by simp [iterParent]
  | k + 1, x => by
    simp only [iterParent, depth_iterParent t k (t.parent x)]
    by_cases hx : x = t.root
    · subst hx
      rw [t.parent_root, t.depth_root]
      omega
    · have hp := t.depth_parent x hx
      omega

theorem iterParent_add {m : Nat} (t : FinRootedTree m) (a : Nat) :
    ∀ (b : Nat) (x : Fin m), iterParent t (a + b) x = iterParent t a (iterParent t b x)
  | 0, x => by simp [iterParent]
  | b + 1, x => by
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq]
    simp only [iterParent]
    exact iterParent_add t a b (t.parent x)

/-- Decidable ancestor relation on `FinRootedTree m`: `a` is an ancestor of `x` iff `a` lies at
depth `≤ depth x` and stepping up `depth x - depth a` parent pointers from `x` reaches `a`. -/
def anc {m : Nat} (t : FinRootedTree m) (a x : Fin m) : Prop :=
  t.depth a ≤ t.depth x ∧ iterParent t (t.depth x - t.depth a) x = a

instance {m : Nat} (t : FinRootedTree m) (a x : Fin m) : Decidable (anc t a x) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem anc_refl {m : Nat} (t : FinRootedTree m) (x : Fin m) : anc t x x := by
  refine ⟨Nat.le_refl _, ?_⟩
  simp [iterParent]

theorem anc_root {m : Nat} (t : FinRootedTree m) (x : Fin m) : anc t t.root x := by
  refine ⟨by rw [t.depth_root]; exact Nat.zero_le _, ?_⟩
  rw [t.depth_root, Nat.sub_zero]
  apply eq_root_of_depth_zero t
  rw [depth_iterParent]
  omega

theorem anc_parent {m : Nat} (t : FinRootedTree m) (x : Fin m) : anc t (t.parent x) x := by
  by_cases hx : x = t.root
  · subst hx; rw [t.parent_root]; exact anc_refl t _
  · have hp := t.depth_parent x hx
    refine ⟨by omega, ?_⟩
    have hsub : t.depth x - t.depth (t.parent x) = 1 := by omega
    rw [hsub]
    rfl

theorem anc_trans {m : Nat} (t : FinRootedTree m) {x y z : Fin m}
    (hxy : anc t x y) (hyz : anc t y z) : anc t x z := by
  obtain ⟨dxy, pxy⟩ := hxy
  obtain ⟨dyz, pyz⟩ := hyz
  refine ⟨Nat.le_trans dxy dyz, ?_⟩
  have hsum : t.depth z - t.depth x = (t.depth y - t.depth x) + (t.depth z - t.depth y) := by omega
  rw [hsum, iterParent_add, pyz, pxy]

theorem anc_along {m : Nat} (t : FinRootedTree m) {x y z : Fin m}
    (hxz : anc t x z) (hyz : anc t y z) (hd : t.depth x ≤ t.depth y) : anc t x y := by
  obtain ⟨_, pxz⟩ := hxz
  obtain ⟨dyz, pyz⟩ := hyz
  refine ⟨hd, ?_⟩
  have hsum : t.depth z - t.depth x = (t.depth y - t.depth x) + (t.depth z - t.depth y) := by omega
  rw [hsum, iterParent_add, pyz] at pxz
  exact pxz

theorem anc_antisymm {m : Nat} (t : FinRootedTree m) {x y : Fin m}
    (hxy : anc t x y) (hyx : anc t y x) : x = y := by
  have hd : t.depth x = t.depth y := by have := hxy.1; have := hyx.1; omega
  have hp := hxy.2
  rw [hd, Nat.sub_self] at hp
  simpa [iterParent] using hp.symm

/-- Rooted connected subtree predicate matching `SplitCycles.Root`. -/
structure Root {m : Nat} (t : FinRootedTree m) (P : Fin m → Prop) (a : Fin m) : Prop where
  mem : P a
  above : ∀ {x}, P x → anc t a x
  path : ∀ {x y}, P x → anc t a y → anc t y x → P y

/-- If two rooted subtrees meet, the deeper root lies in the shallower subtree (`SplitCycles.enter`). -/
theorem enter {m : Nat} {t : FinRootedTree m} {P Q : Fin m → Prop} {a b : Fin m}
    (p : Root t P a) (q : Root t Q b) (h : ∃ x, P x ∧ Q x) (d : t.depth a ≤ t.depth b) :
    anc t a b ∧ P b := by
  obtain ⟨x, hx, hy⟩ := h
  have ab := anc_along t (p.above hx) (q.above hy) d
  exact ⟨ab, p.path hx ab (q.above hy)⟩

/-- **Finite Helly Clique-Root Lemma (`clique_common_bag`)**:
If a nonempty list `vs` of vertices has pairwise intersecting rooted subtrees in `t`, then the
root of maximum depth among `vs` belongs to ALL subtrees in `vs`. -/
theorem clique_common_bag {m : Nat} {V : Type}
    (t : FinRootedTree m) (P : V → Fin m → Prop) (rootOf : V → Fin m)
    (hroot : ∀ v, Root t (P v) (rootOf v))
    (vs : List V) (hne : vs ≠ [])
    (hmeet : ∀ u ∈ vs, ∀ v ∈ vs, ∃ b, P u b ∧ P v b) :
    ∃ b : Fin m, ∀ v ∈ vs, P v b := by
  obtain ⟨vStar, hvStar_mem, hvStar_max⟩ := exists_argmax_list (fun v => t.depth (rootOf v)) hne
  refine ⟨rootOf vStar, fun v hv => ?_⟩
  have hd : t.depth (rootOf v) ≤ t.depth (rootOf vStar) := hvStar_max v hv
  exact (enter (hroot v) (hroot vStar) (hmeet v hv vStar hvStar_mem) hd).2

/-- Rooted bag-tree decomposition of `G₁` inside `G₂`: every vertex induces a rooted subtree of
bags, every `G₁`-edge is covered by a common bag, and every bag is a `G₂`-clique. -/
def HasTreeBagDecomp {n : Nat} (G₁ G₂ : Fin n → Fin n → Bool) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m) (bag : Fin m → Fin n → Bool) (rootOf : Fin n → Fin m),
    (∀ v : Fin n, Root t (fun b => bag b v = true) (rootOf v)) ∧
    (∀ u v : Fin n, u ≠ v → G₁ u v = true → ∃ b : Fin m, bag b u = true ∧ bag b v = true) ∧
    (∀ (b : Fin m) (u v : Fin n), u ≠ v → bag b u = true → bag b v = true → G₂ u v = true)

/-- Perfect Elimination Ordering (`IsPEO`) on an undirected irreflexive Boolean graph `D`. -/
def IsPEO {n : Nat} (D : Fin n → Fin n → Bool) (pos : Fin n → Nat) : Prop :=
  (∀ u, D u u = false) ∧
  (∀ u v, D u v = D v u) ∧
  (∀ u v, pos u = pos v → u = v) ∧
  (∀ v u w, D v u = true → D v w = true → pos v < pos u → pos v < pos w → u ≠ w → D u w = true)

/-- Existence of a PEO graph `D` sandwiched between `G₁` and `G₂`. -/
def HasPEOSandwich {n : Nat} (G₁ G₂ : Fin n → Fin n → Bool) : Prop :=
  ∃ (D : Fin n → Fin n → Bool) (pos : Fin n → Nat),
    IsPEO D pos ∧
    (∀ u v, u ≠ v → G₁ u v = true → D u v = true) ∧
    (∀ u v, u ≠ v → D u v = true → G₂ u v = true)

/-- Non-consecutive index pair on a `k`-cycle. -/
def NonConsec (k i j : Nat) : Prop :=
  i < j ∧ j ≠ i + 1 ∧ ¬ (i = 0 ∧ j + 1 = k)

/-- Simple cycle of length `≥ 4` in `E`. -/
def SimpleCycle {V : Type} (E : V → V → Prop) (cyc : List V) : Prop :=
  4 ≤ cyc.length ∧ cyc.Nodup ∧
  ∀ i (hi : i < cyc.length),
    E (cyc[i]'hi) (cyc[cycNext cyc.length i]'(cycNext_lt hi))

/-- Graph-theoretic chordality: every simple cycle of length `≥ 4` has a non-consecutive chord. -/
def Chordal {V : Type} (E : V → V → Prop) : Prop :=
  ∀ cyc : List V, SimpleCycle E cyc →
    ∃ i j, ∃ (hi : i < cyc.length) (hj : j < cyc.length),
      NonConsec cyc.length i j ∧ E (cyc[i]'hi) (cyc[j]'hj)

/-- Existence of a chordal graph `D` sandwiched between `G₁` and `G₂`. -/
def HasChordalSandwich {n : Nat} (G₁ G₂ : Fin n → Fin n → Bool) : Prop :=
  ∃ D : Fin n → Fin n → Bool,
    (∀ u, D u u = false) ∧
    (∀ u v, D u v = D v u) ∧
    Chordal (fun u v => D u v = true) ∧
    (∀ u v, u ≠ v → G₁ u v = true → D u v = true) ∧
    (∀ u v, u ≠ v → D u v = true → G₂ u v = true)

/-- Every PEO graph is chordal (`peo_chordal`). -/
theorem peo_chordal {n : Nat} {D : Fin n → Fin n → Bool} {pos : Fin n → Nat}
    (hpeo : IsPEO D pos) : Chordal (fun u v => D u v = true) := by
  obtain ⟨_, hsym, hinj, hsimp⟩ := hpeo
  intro cyc ⟨hlen, hnd, hedge⟩
  let k := cyc.length
  obtain ⟨⟨i₀, hi₀⟩, hmin⟩ := exists_argmin_fin k (by omega) (fun t => pos (cyc[t.val]'t.isLt))
  let p := cycPrev k i₀
  let nx := cycNext k i₀
  have hp : p < k := cycPrev_lt hi₀
  have hn : nx < k := cycNext_lt hi₀
  have hpi : p ≠ i₀ := by unfold p cycPrev; split <;> omega
  have hni : nx ≠ i₀ := by unfold nx cycNext; split <;> omega
  have hpn : p ≠ nx := by unfold p nx cycPrev cycNext; split <;> split <;> omega
  have hvp : cyc[p] ≠ cyc[i₀] := getElem_ne_of_nodup hnd hp hi₀ hpi
  have hvn : cyc[nx] ≠ cyc[i₀] := getElem_ne_of_nodup hnd hn hi₀ hni
  have hvpn : cyc[p] ≠ cyc[nx] := getElem_ne_of_nodup hnd hp hn hpn
  have hlt_p : pos cyc[i₀] < pos cyc[p] := by
    have hle : pos cyc[i₀] ≤ pos cyc[p] := hmin ⟨p, hp⟩
    have hne : pos cyc[i₀] ≠ pos cyc[p] := fun heq => hvp (hinj _ _ heq.symm)
    omega
  have hlt_n : pos cyc[i₀] < pos cyc[nx] := by
    have hle : pos cyc[i₀] ≤ pos cyc[nx] := hmin ⟨nx, hn⟩
    have hne : pos cyc[i₀] ≠ pos cyc[nx] := fun heq => hvn (hinj _ _ heq.symm)
    omega
  have hep_raw := hedge p hp
  have hnp_eq : cycNext k p = i₀ := cycNext_prev hi₀
  have hep : D cyc[i₀] cyc[p] = true := by
    rw [hsym]; simpa [k, hnp_eq] using hep_raw
  have hen : D cyc[i₀] cyc[nx] = true := hedge i₀ hi₀
  have hchord : D cyc[p] cyc[nx] = true := hsimp cyc[i₀] cyc[p] cyc[nx] hep hen hlt_p hlt_n hvpn
  have h01 : ¬ (0 + 1 = cyc.length) := by omega
  by_cases hord : p < nx
  · refine ⟨p, nx, hp, hn, ?_, hchord⟩
    dsimp only [NonConsec, p, nx, k, cycPrev, cycNext] at hord ⊢
    by_cases hi0 : i₀ = 0 <;> by_cases hil : i₀ + 1 = cyc.length <;>
      simp only [hi0, hil, h01, ↓reduceIte] at hord ⊢ <;> omega
  · have hnp_lt : nx < p := by omega
    refine ⟨nx, p, hn, hp, ?_, ?_⟩
    · dsimp only [NonConsec, p, nx, k, cycPrev, cycNext] at hnp_lt ⊢
      by_cases hi0 : i₀ = 0 <;> by_cases hil : i₀ + 1 = cyc.length <;>
        simp only [hi0, hil, h01, ↓reduceIte] at hnp_lt ⊢ <;> omega
    · dsimp only; rw [hsym]; exact hchord

theorem hasPEOSandwich_imp_hasChordalSandwich {n : Nat} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : HasPEOSandwich G₁ G₂) : HasChordalSandwich G₁ G₂ := by
  obtain ⟨D, pos, hpeo, h1, h2⟩ := h
  exact ⟨D, hpeo.1, hpeo.2.1, peo_chordal hpeo, h1, h2⟩

/-- Internal `D`-walk between `u` and `v` via intermediate vertices `W`. -/
def IsDWalk {n : Nat} (D : Fin n → Fin n → Bool) (u : Fin n) : List (Fin n) → Fin n → Prop
  | [], v => D u v = true
  | w :: ws, v => D u w = true ∧ IsDWalk D w ws v

private theorem isDWalk_append {n : Nat} {D : Fin n → Fin n → Bool} :
    ∀ {W₁ W₂ : List (Fin n)} {u m v : Fin n},
      IsDWalk D u W₁ m → IsDWalk D m W₂ v → IsDWalk D u (W₁ ++ m :: W₂) v
  | [], _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | _ :: _, _, _, _, _, ⟨huw, hrest⟩, h2 =>
    ⟨huw, isDWalk_append hrest h2⟩

private theorem isDWalk_rev {n : Nat} {D : Fin n → Fin n → Bool}
    (hsym : ∀ a b, D a b = D b a) :
    ∀ {W : List (Fin n)} {u v : Fin n}, IsDWalk D u W v → IsDWalk D v W.reverse u
  | [], u, v, h => by simpa [IsDWalk, hsym u v] using h
  | w :: _, u, _, ⟨huw, hrest⟩ => by
    simp only [List.reverse_cons]
    exact isDWalk_append (isDWalk_rev hsym hrest) (by dsimp [IsDWalk]; rw [hsym]; exact huw)

/-- Split a nonempty list `W` at the first occurrence of its `f`-minimizer:
`W = W₁ ++ w :: W₂` with `f w < f x` on `W₁` and `f w ≤ f x` on `W₂`. -/
private theorem split_first_min {α : Type} (f : α → Nat) :
    ∀ (W : List α), W ≠ [] →
      ∃ (W₁ : List α) (w : α) (W₂ : List α),
        W = W₁ ++ w :: W₂ ∧ (∀ x ∈ W₁, f w < f x) ∧ (∀ x ∈ W₂, f w ≤ f x)
  | [], h => absurd rfl h
  | [a], _ =>
    ⟨[], a, [], rfl, fun _ hm => False.elim (List.not_mem_nil hm),
      fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | a :: b :: bs, _ => by
    obtain ⟨W₁, w, W₂, heq, hlt1, hle2⟩ := split_first_min f (b :: bs) (by simp)
    by_cases hle : f a ≤ f w
    · refine ⟨[], a, b :: bs, rfl, fun _ hm => False.elim (List.not_mem_nil hm), fun x hx => ?_⟩
      rw [heq] at hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · have := hlt1 x hx1; omega
      · rcases List.mem_cons.mp hx2 with rfl | hx2'
        · exact hle
        · exact Nat.le_trans hle (hle2 x hx2')
    · refine ⟨a :: W₁, w, W₂, by simp [heq], fun x hx => ?_, hle2⟩
      rcases List.mem_cons.mp hx with rfl | hx1
      · omega
      · exact hlt1 x hx1

private theorem shortcut_first_min {n : Nat} {D : Fin n → Fin n → Bool}
    {pos : Fin n → Nat} (hpeo : IsPEO D pos)
    {w v : Fin n} {W₂ : List (Fin n)} (hlt_v : pos w < pos v) (hmin2 : ∀ x ∈ W₂, pos w ≤ pos x) :
    ∀ (W₁ : List (Fin n)) (u : Fin n),
      u ≠ v → pos w < pos u → (∀ x ∈ W₁, pos w < pos x) →
      IsDWalk D u (W₁ ++ w :: W₂) v →
      ∃ W' : List (Fin n), W'.length < (W₁ ++ w :: W₂).length ∧
        (∀ x ∈ W', x ∈ W₁ ++ w :: W₂) ∧ IsDWalk D u W' v
  | [], u, huv, hlt_u, _, hwalk => by
    obtain ⟨hirr, hsym, hinj, hsimp⟩ := hpeo
    simp only [List.nil_append, IsDWalk] at hwalk
    obtain ⟨h_uw, h_w2⟩ := hwalk
    cases W₂ with
    | nil =>
      simp only [IsDWalk] at h_w2
      have h_uv : D u v = true :=
        hsimp w u v (by rw [hsym]; exact h_uw) h_w2 hlt_u hlt_v huv
      exact ⟨[], by simp, fun _ hm => False.elim (List.not_mem_nil hm), h_uv⟩
    | cons b bs =>
      simp only [IsDWalk] at h_w2
      obtain ⟨h_wb, h_bs⟩ := h_w2
      have hne_wb : w ≠ b := fun heq => by subst heq; rw [hirr] at h_wb; cases h_wb
      have hle_b : pos w ≤ pos b := hmin2 b List.mem_cons_self
      have hlt_b : pos w < pos b := by
        have : pos w ≠ pos b := fun heq => hne_wb (hinj _ _ heq)
        omega
      by_cases hub : u = b
      · subst hub
        refine ⟨bs, by simp; omega, fun x hx => ?_, h_bs⟩
        simp [hx]
      · have h_ub : D u b = true :=
          hsimp w u b (by rw [hsym]; exact h_uw) h_wb hlt_u hlt_b hub
        refine ⟨b :: bs, by simp, fun x hx => ?_, ⟨h_ub, h_bs⟩⟩
        simp only [List.nil_append, List.mem_cons] at hx ⊢
        rcases hx with rfl | hxs
        · exact .inr (.inl rfl)
        · exact .inr (.inr hxs)
  | y :: ys, u, _, _, hmin1, hwalk => by
    simp only [List.cons_append, IsDWalk] at hwalk
    obtain ⟨h_uy, h_rest⟩ := hwalk
    by_cases hyv : y = v
    · subst hyv
      exact ⟨[], by simp, fun _ hm => False.elim (List.not_mem_nil hm), h_uy⟩
    · have hlt_y : pos w < pos y := hmin1 y List.mem_cons_self
      have hmin_ys : ∀ x ∈ ys, pos w < pos x := fun x hx => hmin1 x (List.mem_cons_of_mem _ hx)
      obtain ⟨L', hlen, hsub, hw'⟩ :=
        shortcut_first_min hpeo hlt_v hmin2 ys y hyv hlt_y hmin_ys h_rest
      refine ⟨y :: L', by simp [List.length_append] at hlen ⊢; omega, fun x hx => ?_, ⟨h_uy, hw'⟩⟩
      simp only [List.cons_append, List.mem_cons] at hx ⊢
      rcases hx with rfl | hxl
      · exact .inl rfl
      · exact .inr (hsub x hxl)

/-- **PEO Sub-Ear Chord Lemma (`peo_subear_chord`)**:
In any PEO graph `(D, pos)`, if `u ≠ v` have a common neighbor `s` (`D s u = true`, `D s v = true`)
and are connected by an internal `D`-walk `W` all of whose internal vertices satisfy
`w ≠ s ∧ D s w = false`, then `D u v = true`. -/
theorem peo_subear_chord {n : Nat} {D : Fin n → Fin n → Bool} {pos : Fin n → Nat}
    (hpeo : IsPEO D pos) :
    ∀ (k : Nat) {W : List (Fin n)} {s u v : Fin n},
      W.length ≤ k → u ≠ v → D s u = true → D s v = true →
      (∀ w ∈ W, w ≠ s ∧ D s w = false) → IsDWalk D u W v → D u v = true
  | k, W, s, u, v, hlen, huv, hsu, hsv, havoid, hwalk => by
    cases W with
    | nil => exact hwalk
    | cons w₀ ws =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
        have ⟨hirr, hsym, hinj, hsimp⟩ := hpeo
        obtain ⟨W₁, w, W₂, heq, hlt1, hle2⟩ := split_first_min pos (w₀ :: ws) (by simp)
        have hw_all : ∀ x ∈ w₀ :: ws, pos w ≤ pos x := by
          intro x hx; rw [heq] at hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · have := hlt1 x hx1; omega
          · rcases List.mem_cons.mp hx2 with rfl | hx2'
            · exact Nat.le_refl _
            · exact hle2 x hx2'
        by_cases hboth : pos w < pos u ∧ pos w < pos v
        · rw [heq] at hwalk hlen
          obtain ⟨W', hlen', hsub', hw'⟩ :=
            shortcut_first_min hpeo hboth.2 hle2 W₁ u huv hboth.1 hlt1 hwalk
          exact peo_subear_chord hpeo k' (by omega) huv hsu hsv
            (fun x hx => havoid x (by rw [heq]; exact hsub' x hx)) hw'
        · have endpoint_step : ∀ {a b : Fin n} {L : List (Fin n)},
              a ≠ b → pos a ≤ pos b → (∀ x ∈ L, pos a ≤ pos x) →
              D s a = true → D s b = true → (∀ x ∈ L, x ≠ s ∧ D s x = false) →
              IsDWalk D a L b → L ≠ [] → D a b = true := by
            intro a b L hab hpos_ab hpos_L hsa hsb hav_L hwL hneL
            cases L with
            | nil => exact absurd rfl hneL
            | cons x₁ _ =>
              simp only [IsDWalk] at hwL
              obtain ⟨h_ax1, _⟩ := hwL
              have hlt_ab : pos a < pos b := by
                have : pos a ≠ pos b := fun h => hab (hinj _ _ h)
                omega
              obtain ⟨hx1_ne_s, hx1_av⟩ := hav_L x₁ List.mem_cons_self
              have hne_ax1 : a ≠ x₁ := fun h => by subst h; rw [hsa] at hx1_av; cases hx1_av
              have hlt_ax1 : pos a < pos x₁ := by
                have hle := hpos_L x₁ List.mem_cons_self
                have : pos a ≠ pos x₁ := fun h => hne_ax1 (hinj _ _ h)
                omega
              by_cases h_sa : pos s < pos a
              · exact hsimp s a b hsa hsb h_sa (Nat.lt_trans h_sa hlt_ab) hab
              · have hne_sa : s ≠ a := fun h => by subst h; rw [hirr] at hsa; cases hsa
                have hlt_as : pos a < pos s := by
                  have : pos s ≠ pos a := fun h => hne_sa (hinj _ _ h)
                  omega
                have h_sx1 : D s x₁ = true :=
                  hsimp a s x₁ (by rw [hsym]; exact hsa) h_ax1 hlt_as hlt_ax1 hx1_ne_s.symm
                rw [h_sx1] at hx1_av
                cases hx1_av
          by_cases huv_pos : pos u ≤ pos v
          · have huw : pos u ≤ pos w := by omega
            exact endpoint_step huv huv_pos
              (fun x hx => Nat.le_trans huw (hw_all x hx))
              hsu hsv havoid hwalk (by simp)
          · have hvu_pos : pos v ≤ pos u := by omega
            have hvw : pos v ≤ pos w := by omega
            have hrev : IsDWalk D v (w₀ :: ws).reverse u := isDWalk_rev hsym hwalk
            have h_vu : D v u = true := endpoint_step huv.symm hvu_pos
              (fun x hx => Nat.le_trans hvw (hw_all x (List.mem_reverse.mp hx)))
              hsv hsu (fun x hx => havoid x (List.mem_reverse.mp hx)) hrev (by simp)
            rw [hsym]; exact h_vu

/-! ### Gavril Equivalence (`HasTreeBagDecomp G₁ G₂ ↔ HasPEOSandwich G₁ G₂`) -/

/-- Forward Gavril direction (`HasTreeBagDecomp → HasPEOSandwich`):
Given a rooted bag-tree decomposition `(t, bag, rootOf)`, let `D u v` hold iff `u ≠ v` and some bag
contains both `u` and `v`. Ordering vertices by descending `t.depth (rootOf v)` (using
`maxDepth + 1 - t.depth (rootOf v)`, scaled by `n + 1` plus `v.val` for injectivity) yields a PEO. -/
theorem hasTreeBagDecomp_imp_hasPEOSandwich {n : Nat} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : HasTreeBagDecomp G₁ G₂) : HasPEOSandwich G₁ G₂ := by
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hcliq⟩ := h
  -- Check decidability of `∃ b : Fin m, bag b u = true ∧ bag b v = true` via `finList m`.
  let D : Fin n → Fin n → Bool := fun u v =>
    decide (u ≠ v) && (finList m).any (fun b => bag b u && bag b v)
  have hD_iff : ∀ u v : Fin n, D u v = true ↔ (u ≠ v ∧ ∃ b : Fin m, bag b u = true ∧ bag b v = true) := by
    intro u v
    simp only [D, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro ⟨hne, b, _, hbu, hbv⟩
      exact ⟨hne, b, hbu, hbv⟩
    · rintro ⟨hne, b, hbu, hbv⟩
      exact ⟨hne, b, mem_finList b, hbu, hbv⟩
  -- Bound all depths by `M = (finList m).foldr (fun b acc => max (t.depth b) acc) 0 + 1`.
  let M : Nat := (finList m).foldr (fun b acc => Nat.max (t.depth b) acc) 0 + 1
  have hdepth_lt : ∀ b : Fin m, t.depth b < M := by
    intro b
    have hle : ∀ l : List (Fin m), b ∈ l →
        t.depth b ≤ l.foldr (fun x acc => Nat.max (t.depth x) acc) 0 := by
      intro l hl
      induction l with
      | nil => nomatch hl
      | cons x xs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hxs
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)
    have hb := hle (finList m) (mem_finList b)
    dsimp only [M]
    omega
  let pos : Fin n → Nat := fun v => (M - t.depth (rootOf v)) * (n + 1) + v.val
  refine ⟨D, pos, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u; simp [D]
  · intro u v
    apply Bool.eq_iff_iff.mpr
    rw [hD_iff, hD_iff]
    constructor <;> (rintro ⟨hne, b, h1, h2⟩; exact ⟨hne.symm, b, h2, h1⟩)
  · intro u v heq
    dsimp only [pos] at heq
    have hinj_pair := lex_pair_inj (Nat.lt_trans u.isLt (Nat.lt_succ_self n))
      (Nat.lt_trans v.isLt (Nat.lt_succ_self n)) heq
    exact Fin.ext hinj_pair.2
  · intro v u w hvu hvw hp_vu hp_vw huw
    rw [hD_iff] at hvu hvw ⊢
    obtain ⟨_, b₁, hb₁v, hb₁u⟩ := hvu
    obtain ⟨_, b₂, hb₂v, hb₂w⟩ := hvw
    dsimp only [pos] at hp_vu hp_vw
    have hv_lt := hdepth_lt (rootOf v)
    have hu_lt := hdepth_lt (rootOf u)
    have hw_lt := hdepth_lt (rootOf w)
    have hle_vu := lex_pair_le_of_lt
      (Nat.lt_trans v.isLt (Nat.lt_succ_self n))
      (Nat.lt_trans u.isLt (Nat.lt_succ_self n)) hp_vu
    have hle_vw := lex_pair_le_of_lt
      (Nat.lt_trans v.isLt (Nat.lt_succ_self n))
      (Nat.lt_trans w.isLt (Nat.lt_succ_self n)) hp_vw
    have hd_uv : t.depth (rootOf u) ≤ t.depth (rootOf v) := by omega
    have hd_wv : t.depth (rootOf w) ≤ t.depth (rootOf v) := by omega
    have h_u_in_rv : bag (rootOf v) u = true :=
      (enter (hroot u) (hroot v) ⟨b₁, hb₁u, hb₁v⟩ hd_uv).2
    have h_w_in_rv : bag (rootOf v) w = true :=
      (enter (hroot w) (hroot v) ⟨b₂, hb₂w, hb₂v⟩ hd_wv).2
    exact ⟨huw, rootOf v, h_u_in_rv, h_w_in_rv⟩
  · intro u v huv hg1
    rw [hD_iff]
    exact ⟨huv, hcov u v huv hg1⟩
  · intro u v huv hd
    rw [hD_iff] at hd
    obtain ⟨_, b, hbu, hbv⟩ := hd
    exact hcliq b u v huv hbu hbv

/-- Find the `pos`-minimizer in a list of candidates satisfying `p`. -/
private def minPosFilter {n : Nat} (pos : Fin n → Nat) (p : Fin n → Bool) :
    List (Fin n) → Option (Fin n)
  | [] => none
  | x :: xs =>
    if p x then
      match minPosFilter pos p xs with
      | none => some x
      | some y => if pos x ≤ pos y then some x else some y
    else
      minPosFilter pos p xs

private theorem minPosFilter_none_iff {n : Nat} (pos : Fin n → Nat) (p : Fin n → Bool) :
    ∀ (l : List (Fin n)), minPosFilter pos p l = none ↔ ∀ x ∈ l, p x = false
  | [] => ⟨fun _ _ hm => False.elim (List.not_mem_nil hm), fun _ => rfl⟩
  | x :: xs => by
    simp only [minPosFilter]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte]
      constructor
      · intro hnone
        cases hrec : minPosFilter pos p xs with
        | none => rw [hrec] at hnone; cases hnone
        | some y =>
          rw [hrec] at hnone
          by_cases hle : pos x ≤ pos y <;> simp [hle] at hnone
      · intro hall
        have := hall x List.mem_cons_self
        rw [hpx] at this; cases this
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte, minPosFilter_none_iff pos p xs, List.mem_cons]
      constructor
      · intro hall z hz
        rcases hz with rfl | hzs
        · exact hpxf
        · exact hall z hzs
      · intro hall z hzs
        exact hall z (.inr hzs)

private theorem minPosFilter_some_spec {n : Nat} (pos : Fin n → Nat) (p : Fin n → Bool) :
    ∀ (l : List (Fin n)) {m : Fin n}, minPosFilter pos p l = some m →
      m ∈ l ∧ p m = true ∧ ∀ z ∈ l, p z = true → pos m ≤ pos z
  | [], _, h => nomatch h
  | x :: xs, m, h => by
    simp only [minPosFilter] at h
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte] at h
      cases hrec : minPosFilter pos p xs with
      | none =>
        rw [hrec] at h
        injection h with hxm; subst hxm
        have hnone := (minPosFilter_none_iff pos p xs).mp hrec
        refine ⟨List.mem_cons_self, hpx, fun z hz hpz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact Nat.le_refl _
        · rw [hnone z hzs] at hpz; cases hpz
      | some y =>
        rw [hrec] at h
        obtain ⟨hy_mem, hy_p, hy_min⟩ := minPosFilter_some_spec pos p xs hrec
        by_cases hle : pos x ≤ pos y
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_self, hpx, fun z hz hpz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hy_min z hzs hpz)
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_of_mem _ hy_mem, hy_p, fun z hz hpz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hzs
          · omega
          · exact hy_min z hzs hpz
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm_mem, hm_p, hm_min⟩ := minPosFilter_some_spec pos p xs h
      refine ⟨List.mem_cons_of_mem _ hm_mem, hm_p, fun z hz hpz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · rw [hpxf] at hpz; cases hpz
      · exact hm_min z hzs hpz

private def calcDepth {m : Nat} (vroot : Fin m) (par : Fin m → Fin m) : Nat → Fin m → Nat
  | 0, _ => 0
  | k + 1, b => if b = vroot then 0 else calcDepth vroot par k (par b) + 1

/-- Backward Gavril direction (`HasPEOSandwich → HasTreeBagDecomp`):
Given a PEO sandwich `(D, pos)`, form a rooted tree on `Fin (n + 1)` with virtual root `n`:
for `v : Fin n`, `parent v` is the `pos`-minimal higher-ranked `D`-neighbor of `v` (or virtual root
`n` if none exists), and `bag v = {v} ∪ {w : D v w = true ∧ pos v < pos w}` (`bag n = ∅`). -/
theorem hasPEOSandwich_imp_hasTreeBagDecomp {n : Nat} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : HasPEOSandwich G₁ G₂) : HasTreeBagDecomp G₁ G₂ := by
  obtain ⟨D, pos, ⟨hirr, hsym, hinj, hsimp⟩, hcov1, hsub2⟩ := h
  let vroot : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let highPred (u : Fin n) : Fin n → Bool := fun w => D u w && decide (pos u < pos w)
  let par : Fin (n + 1) → Fin (n + 1) := fun b =>
    if hb : b.val < n then
      match minPosFilter pos (highPred ⟨b.val, hb⟩) (finList n) with
      | none => vroot
      | some w => ⟨w.val, Nat.lt_trans w.isLt (Nat.lt_succ_self n)⟩
    else vroot
  -- Rank strictly increases along `par` up to `vroot`.
  let maxPos : Nat := (finList n).foldr (fun u acc => Nat.max (pos u) acc) 0 + 1
  have hpos_lt_max : ∀ u : Fin n, pos u < maxPos := by
    intro u
    have hle : ∀ l : List (Fin n), u ∈ l →
        pos u ≤ l.foldr (fun x acc => Nat.max (pos x) acc) 0 := by
      intro l hl
      induction l with
      | nil => nomatch hl
      | cons x xs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hxs
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)
    have := hle (finList n) (mem_finList u)
    dsimp only [maxPos]; omega
  let nodeRank : Fin (n + 1) → Nat := fun b =>
    if hb : b.val < n then maxPos - pos ⟨b.val, hb⟩ else 0
  have hpar_root : par vroot = vroot := by
    simp [par, vroot]
  have hpar_rank_lt : ∀ b : Fin (n + 1), b ≠ vroot → nodeRank (par b) < nodeRank b := by
    intro b hbne
    have hblt : b.val < n := by
      have := b.isLt
      have : b.val ≠ n := fun heq => hbne (Fin.ext heq)
      omega
    let u : Fin n := ⟨b.val, hblt⟩
    have hbu_lt := hpos_lt_max u
    have hpar_eq : par b = match minPosFilter pos (highPred u) (finList n) with
        | none => vroot
        | some w => ⟨w.val, Nat.lt_trans w.isLt (Nat.lt_succ_self n)⟩ := by
      dsimp only [par]; rw [dif_pos hblt]
    have hrb_eq : nodeRank b = maxPos - pos u := by
      dsimp only [nodeRank]; rw [dif_pos hblt]
    rw [hpar_eq, hrb_eq]
    cases hmin : minPosFilter pos (highPred u) (finList n) with
    | none =>
      dsimp only [nodeRank, vroot]
      rw [dif_neg (Nat.lt_irrefl n)]
      omega
    | some w =>
      obtain ⟨_, hw_p, _⟩ := minPosFilter_some_spec pos (highPred u) (finList n) hmin
      simp only [highPred, Bool.and_eq_true, decide_eq_true_eq] at hw_p
      dsimp only [nodeRank]
      rw [dif_pos w.isLt]
      have hw_id : (⟨w.val, w.isLt⟩ : Fin n) = w := Fin.ext rfl
      rw [hw_id]
      have hw_max := hpos_lt_max w
      have hpos_uw : pos u < pos w := hw_p.2
      omega
  have calcDepth_stab : ∀ (k₁ k₂ : Nat) (b : Fin (n + 1)),
      nodeRank b ≤ k₁ → nodeRank b ≤ k₂ →
      calcDepth vroot par k₁ b = calcDepth vroot par k₂ b := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ b hk1 _
      have hb_eq : b = vroot := Classical.byContradiction fun hne => by
        have := hpar_rank_lt b hne
        omega
      subst hb_eq
      cases k₂ <;> simp [calcDepth]
    | succ k₁' ih =>
      intro k₂ b hk1 hk2
      by_cases hb : b = vroot
      · subst hb; cases k₂ <;> simp [calcDepth]
      · cases k₂ with
        | zero =>
          have := hpar_rank_lt b hb
          omega
        | succ k₂' =>
          simp only [calcDepth, hb, ↓reduceIte]
          have hlt := hpar_rank_lt b hb
          rw [ih k₂' (par b) (by omega) (by omega)]
  let dep : Fin (n + 1) → Nat := fun b => calcDepth vroot par (maxPos + 1) b
  have hrank_le : ∀ b : Fin (n + 1), nodeRank b ≤ maxPos := by
    intro b; dsimp only [nodeRank]; split <;> omega
  have hdep_root : dep vroot = 0 := by simp [dep, calcDepth]
  have hdep_par : ∀ b : Fin (n + 1), b ≠ vroot → dep (par b) + 1 = dep b := by
    intro b hbne
    have h_rhs : dep b = calcDepth vroot par maxPos (par b) + 1 := by
      show (if b = vroot then 0 else calcDepth vroot par maxPos (par b) + 1) = _
      simp [hbne]
    have hstab : dep (par b) = calcDepth vroot par maxPos (par b) :=
      calcDepth_stab (maxPos + 1) maxPos (par b)
        (by have := hrank_le (par b); omega) (hrank_le (par b))
    omega
  let t : FinRootedTree (n + 1) := ⟨vroot, par, dep, hdep_root, hpar_root, hdep_par⟩
  let bag : Fin (n + 1) → Fin n → Bool := fun b v =>
    if hb : b.val < n then
      let u : Fin n := ⟨b.val, hb⟩
      decide (u = v) || (D u v && decide (pos u < pos v))
    else false
  let rootOf : Fin n → Fin (n + 1) := fun v => ⟨v.val, Nat.lt_trans v.isLt (Nat.lt_succ_self n)⟩
  -- Key parent closure property: if `bag b v = true` and `b ≠ rootOf v`, then `bag (par b) v = true`!
  have hbag_par : ∀ (b : Fin (n + 1)) (v : Fin n),
      bag b v = true → b ≠ rootOf v → bag (par b) v = true := by
    intro b v hbv hbne
    dsimp only [bag] at hbv
    split at hbv
    case isFalse hge => cases hbv
    case isTrue hblt =>
      let u : Fin n := ⟨b.val, hblt⟩
      have huv_ne : u ≠ v := fun heq => by
        have hval : b.val = v.val := congrArg Fin.val heq
        exact hbne (Fin.ext hval)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hbv
      rcases hbv with heq | ⟨hduv, hpos_uv⟩
      · exact absurd heq huv_ne
      · have hp_u_v : highPred u v = true := by
          simp only [highPred, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hduv, hpos_uv⟩
        have hpar_eq : par b = match minPosFilter pos (highPred u) (finList n) with
            | none => vroot
            | some w => ⟨w.val, Nat.lt_trans w.isLt (Nat.lt_succ_self n)⟩ := by
          dsimp only [par]; rw [dif_pos hblt]
        rw [hpar_eq]
        cases hmin : minPosFilter pos (highPred u) (finList n) with
        | none =>
          have hnone := (minPosFilter_none_iff pos (highPred u) (finList n)).mp hmin v (mem_finList v)
          rw [hp_u_v] at hnone; cases hnone
        | some w =>
          obtain ⟨_, hw_p, hw_min⟩ := minPosFilter_some_spec pos (highPred u) (finList n) hmin
          simp only [highPred, Bool.and_eq_true, decide_eq_true_eq] at hw_p
          obtain ⟨hduw, hpos_uw⟩ := hw_p
          have hle_wv : pos w ≤ pos v := hw_min v (mem_finList v) hp_u_v
          dsimp only [bag]
          rw [dif_pos w.isLt]
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
          by_cases hwv : w = v
          · exact .inl hwv
          · right
            have hdwv : D w v = true := hsimp u w v hduw hduv hpos_uw hpos_uv hwv
            have hlt_wv : pos w < pos v := by
              have : pos w ≠ pos v := fun h => hwv (hinj _ _ h)
              omega
            exact ⟨hdwv, hlt_wv⟩
  -- Also `bag b v = true` implies `b ≠ vroot` and `pos b_u ≤ pos v` (`so nodeRank (rootOf v) ≤ nodeRank b`).
  have hbag_not_vroot : ∀ (b : Fin (n + 1)) (v : Fin n), bag b v = true → b ≠ vroot := by
    intro b v hbv heq
    subst heq
    simp [bag, vroot] at hbv
  -- Induction on `t.depth b` proves `bag b v = true → anc t (rootOf v) b` and path convexity!
  have hbag_anc_and_iter : ∀ (d : Nat) (b : Fin (n + 1)) (v : Fin n),
      t.depth b ≤ d → bag b v = true →
      anc t (rootOf v) b ∧ ∀ k ≤ t.depth b - t.depth (rootOf v), bag (iterParent t k b) v = true := by
    intro d
    induction d with
    | zero =>
      intro b v hd0 hbv
      have hb_root : b = vroot := eq_root_of_depth_zero t (by omega)
      exact absurd hb_root (hbag_not_vroot b v hbv)
    | succ d' ih =>
      intro b v hd hbv
      by_cases hbr : b = rootOf v
      · subst hbr
        refine ⟨anc_refl t _, fun k hk => ?_⟩
        rw [Nat.sub_self] at hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact hbv
      · have hb_not_vr : b ≠ vroot := hbag_not_vroot b v hbv
        have hdp : t.depth (t.parent b) + 1 = t.depth b := t.depth_parent b hb_not_vr
        have hbag_p : bag (t.parent b) v = true := hbag_par b v hbv hbr
        obtain ⟨hanc_p, hpath_p⟩ := ih (t.parent b) v (by omega) hbag_p
        have hanc_b : anc t (rootOf v) b := anc_trans t hanc_p (anc_parent t b)
        refine ⟨hanc_b, fun k hk => ?_⟩
        cases k with
        | zero => exact hbv
        | succ k' =>
          simp only [iterParent]
          apply hpath_p k'
          have := hanc_p.1
          omega
  refine ⟨n + 1, t, bag, rootOf, ?_, ?_, ?_⟩
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [bag, rootOf]
      simp [v.isLt]
    · intro x hx
      exact (hbag_anc_and_iter (t.depth x) x v (Nat.le_refl _) hx).1
    · intro x y hx hanc_vy hanc_yx
      obtain ⟨_, hiter⟩ := hbag_anc_and_iter (t.depth x) x v (Nat.le_refl _) hx
      have hy_eq : iterParent t (t.depth x - t.depth y) x = y := hanc_yx.2
      rw [← hy_eq]
      apply hiter
      have := hanc_vy.1
      have := hanc_yx.1
      omega
  · intro u v huv hg1
    have hduv : D u v = true := hcov1 u v huv hg1
    by_cases hlt : pos u < pos v
    · refine ⟨rootOf u, ?_, ?_⟩
      · dsimp only [bag, rootOf]; simp [u.isLt]
      · dsimp only [bag, rootOf]
        simp only [u.isLt, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
        exact .inr ⟨hduv, hlt⟩
    · have hlt_vu : pos v < pos u := by
        have : pos u ≠ pos v := fun h => huv (hinj _ _ h)
        omega
      have hdvu : D v u = true := by rw [hsym]; exact hduv
      refine ⟨rootOf v, ?_, ?_⟩
      · dsimp only [bag, rootOf]
        simp only [v.isLt, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
        exact .inr ⟨hdvu, hlt_vu⟩
      · dsimp only [bag, rootOf]; simp [v.isLt]
  · intro b u v huv hbu hbv
    dsimp only [bag] at hbu hbv
    split at hbu
    case isFalse hge => cases hbu
    case isTrue hblt =>
      simp only [hblt, ↓reduceDIte] at hbv
      let z : Fin n := ⟨b.val, hblt⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hbu hbv
      have hduv : D u v = true := by
        rcases hbu with rfl | ⟨hdzu, hpzu⟩
        · rcases hbv with rfl | ⟨hdzv, _⟩
          · exact absurd rfl huv
          · exact hdzv
        · rcases hbv with rfl | ⟨hdzv, hpzv⟩
          · rw [hsym]; exact hdzu
          · exact hsimp z u v hdzu hdzv hpzu hpzv huv
      exact hsub2 u v huv hduv

/-- **Gavril Sandwich Equivalence (`hasTreeBagDecomp_iff_hasPEOSandwich`)**:
A pair `(G₁, G₂)` admits a rooted bag-tree decomposition if and only if it admits a PEO sandwich. -/
theorem hasTreeBagDecomp_iff_hasPEOSandwich {n : Nat} (G₁ G₂ : Fin n → Fin n → Bool) :
    HasTreeBagDecomp G₁ G₂ ↔ HasPEOSandwich G₁ G₂ :=
  ⟨hasTreeBagDecomp_imp_hasPEOSandwich, hasPEOSandwich_imp_hasTreeBagDecomp⟩

/-! ### Totally Balanced (`Gamma-Free`) Matrices and Chordal Bipartiteness -/

/-- Induced `2k`-cycle (`BipartiteHole`) in a bipartite incidence matrix `inc : R → C → Bool`,
matching `Obstruction.Hole` and `Complexity.BipartiteHole`. -/
def BipartiteHole {R C : Type} (inc : R → C → Bool) (k : Nat) (r : Nat → R) (c : Nat → C) : Prop :=
  (∀ i j, i < j → j < k → r i ≠ r j ∧ c i ≠ c j) ∧
  ∀ i j, i < k → j < k → (inc (r i) (c j) = true ↔ i = j ∨ i = cycNext k j)

/-- Chordal-bipartite predicate: no induced `2k`-cycle for any `k ≥ 3`. -/
def ChordalBipartite {R C : Type} (inc : R → C → Bool) : Prop :=
  ∀ k (r : Nat → R) (c : Nat → C), 3 ≤ k → ¬ BipartiteHole inc k r c

/-- `inc` is $\Gamma$-free (totally balanced) under injective row/column keys `rKey`, `cKey`:
no `rKey r₁ < rKey r₂` and `cKey c₁ < cKey c₂` form the `[[1, 1], [1, 0]]` submatrix. -/
def IsGammaFree {R C : Type} (inc : R → C → Bool) (rKey : R → Nat) (cKey : C → Nat) : Prop :=
  (∀ r₁ r₂, rKey r₁ = rKey r₂ → r₁ = r₂) ∧
  (∀ c₁ c₂, cKey c₁ = cKey c₂ → c₁ = c₂) ∧
  ∀ r₁ r₂ c₁ c₂, rKey r₁ < rKey r₂ → cKey c₁ < cKey c₂ →
    inc r₁ c₁ = true → inc r₁ c₂ = true → inc r₂ c₁ = true → inc r₂ c₂ = true

/-- **Totally Balanced $\implies$ Chordal Bipartite (`chordalBipartite_of_gammaFree`)**:
Every $\Gamma$-free binary matrix has zero induced cycles of length `2k` for all `k ≥ 3`. -/
theorem chordalBipartite_of_gammaFree {R C : Type} {inc : R → C → Bool}
    {rKey : R → Nat} {cKey : C → Nat} (hgf : IsGammaFree inc rKey cKey) :
    ChordalBipartite inc := by
  obtain ⟨hrInj, hcInj, hnoGamma⟩ := hgf
  intro k r c hk ⟨hdist, hedge⟩
  obtain ⟨⟨i₀, hi₀⟩, hmin⟩ := exists_argmin_fin k (by omega) (fun t => rKey (r t.val))
  let j₁ := i₀
  let j₂ := cycPrev k i₀
  have hj₁ : j₁ < k := hi₀
  have hj₂ : j₂ < k := cycPrev_lt hi₀
  have hj_ne : j₁ ≠ j₂ := by unfold j₁ j₂ cycPrev; split <;> omega
  have hcj_ne : c j₁ ≠ c j₂ := by
    by_cases hlt : j₁ < j₂
    · exact (hdist j₁ j₂ hlt hj₂).2
    · exact ((hdist j₂ j₁ (by omega) hj₁).2).symm
  have hr0_c1 : inc (r i₀) (c j₁) = true := (hedge i₀ j₁ hi₀ hj₁).mpr (.inl rfl)
  have hr0_c2 : inc (r i₀) (c j₂) = true :=
    (hedge i₀ j₂ hi₀ hj₂).mpr (.inr (cycNext_prev hi₀).symm)
  by_cases hck : cKey (c j₁) < cKey (c j₂)
  · let i' := cycNext k i₀
    have hi' : i' < k := cycNext_lt hi₀
    have hi'_ne : i₀ ≠ i' := by unfold i' cycNext; split <;> omega
    have hri_ne : r i₀ ≠ r i' := by
      by_cases hlt : i₀ < i'
      · exact (hdist i₀ i' hlt hi').1
      · exact ((hdist i' i₀ (by omega) hi₀).1).symm
    have hrk : rKey (r i₀) < rKey (r i') := by
      have hle : rKey (r i₀) ≤ rKey (r i') := hmin ⟨i', hi'⟩
      have hne : rKey (r i₀) ≠ rKey (r i') := fun h => hri_ne (hrInj _ _ h)
      omega
    have hri'_c1 : inc (r i') (c j₁) = true := (hedge i' j₁ hi' hj₁).mpr (.inr rfl)
    have hchord : inc (r i') (c j₂) = true :=
      hnoGamma (r i₀) (r i') (c j₁) (c j₂) hrk hck hr0_c1 hr0_c2 hri'_c1
    have hmem := (hedge i' j₂ hi' hj₂).mp hchord
    have hprev_eq : cycNext k j₂ = i₀ := cycNext_prev hi₀
    rw [hprev_eq] at hmem
    rcases hmem with h1 | h2
    · change (if i₀ + 1 = k then 0 else i₀ + 1) = (if i₀ = 0 then k - 1 else i₀ - 1) at h1
      split at h1 <;> split at h1 <;> omega
    · exact hi'_ne h2.symm
  · have hck2 : cKey (c j₂) < cKey (c j₁) := by
      have hne : cKey (c j₁) ≠ cKey (c j₂) := fun h => hcj_ne (hcInj _ _ h)
      omega
    let i' := j₂
    have hi' : i' < k := hj₂
    have hi'_ne : i₀ ≠ i' := hj_ne
    have hri_ne : r i₀ ≠ r i' := by
      by_cases hlt : i₀ < i'
      · exact (hdist i₀ i' hlt hi').1
      · exact ((hdist i' i₀ (by omega) hi₀).1).symm
    have hrk : rKey (r i₀) < rKey (r i') := by
      have hle : rKey (r i₀) ≤ rKey (r i') := hmin ⟨i', hi'⟩
      have hne : rKey (r i₀) ≠ rKey (r i') := fun h => hri_ne (hrInj _ _ h)
      omega
    have hri'_c2 : inc (r i') (c j₂) = true := (hedge i' j₂ hi' hj₂).mpr (.inl rfl)
    have hchord : inc (r i') (c j₁) = true :=
      hnoGamma (r i₀) (r i') (c j₂) (c j₁) hrk hck2 hr0_c2 hr0_c1 hri'_c2
    have hmem := (hedge i' j₁ hi' hj₁).mp hchord
    rcases hmem with h1 | h2
    · exact hi'_ne h1.symm
    · change (if i₀ = 0 then k - 1 else i₀ - 1) = (if i₀ + 1 = k then 0 else i₀ + 1) at h2
      split at h2 <;> split at h2 <;> omega

/-! ## Section 2: Parameterized `XP` Dichotomy Bounds (Row Weight and Lattice Height) -/

/-- Pointwise conjunction (column-set intersection) of two Boolean rows. -/
def rowAnd {α : Type} (r₁ r₂ : α → Bool) : α → Bool :=
  fun c => r₁ c && r₂ c

/-- Iterated intersection of a list of rows starting from `acc`. -/
def foldRowAnd {α : Type} (acc : α → Bool) : List (α → Bool) → α → Bool
  | [] => acc
  | r :: rs => foldRowAnd (rowAnd acc r) rs

/-- Row-intersection intent predicate matching `Complexity.IsIntent`. -/
def IsIntent {α : Type} (top : α → Bool) (rows : List (α → Bool)) (x : α → Bool) : Prop :=
  ∃ S : List (α → Bool), (∀ r ∈ S, r ∈ rows) ∧ foldRowAnd top S = x

/-- Boolean subset inclusion (`x ⊆ y`). -/
def BoolSub {α : Type} (x y : α → Bool) : Prop :=
  ∀ c, x c = true → y c = true

/--Strict Boolean subset inclusion (`x ⊂neq y`). -/
def BoolStrictSub {α : Type} (x y : α → Bool) : Prop :=
  BoolSub x y ∧ x ≠ y

/-- Hamming weight (popcount) of a Boolean vector on `Fin n`. -/
def boolCard {n : Nat} (x : Fin n → Bool) : Nat :=
  ((finList n).filter x).length

private theorem foldRowAnd_sub_acc {α : Type} :
    ∀ (S : List (α → Bool)) (acc : α → Bool), BoolSub (foldRowAnd acc S) acc
  | [], _, _, h => h
  | r :: rs, acc, c, h => by
    have h1 := foldRowAnd_sub_acc rs (rowAnd acc r) c h
    simp only [rowAnd, Bool.and_eq_true] at h1
    exact h1.1

private theorem foldRowAnd_sub_head {α : Type} (acc r : α → Bool) (rs : List (α → Bool)) :
    BoolSub (foldRowAnd acc (r :: rs)) r := by
  intro c h
  have h1 := foldRowAnd_sub_acc rs (rowAnd acc r) c h
  simp only [rowAnd, Bool.and_eq_true] at h1
  exact h1.2

private theorem filter_length_le_of_imp {α : Type} {p q : α → Bool}
    (himp : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl _
  | a :: as => by
    simp only [List.filter_cons]
    have ih := filter_length_le_of_imp himp as
    cases hpa : p a with
    | false =>
      cases hqa : q a <;> simp <;> omega
    | true =>
      rw [himp a hpa]
      simp [ih]

private theorem filter_length_lt_of_strict {α : Type} {p q : α → Bool}
    (himp : ∀ a, p a = true → q a = true) :
    ∀ {l : List α} {w : α}, w ∈ l → p w = false → q w = true →
      (l.filter p).length < (l.filter q).length
  | [], _, hw, _, _ => nomatch hw
  | a :: as, w, hw, hpw, hqw => by
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hw with rfl | hwas
    · rw [hpw, hqw]
      have hle := filter_length_le_of_imp himp as
      simp; omega
    · have ih := filter_length_lt_of_strict himp hwas hpw hqw
      cases hpa : p a with
      | false =>
        cases hqa : q a <;> simp <;> omega
      | true =>
        rw [himp a hpa]
        simp [ih]

theorem boolCard_le_of_sub {n : Nat} {x y : Fin n → Bool} (h : BoolSub x y) :
    boolCard x ≤ boolCard y :=
  filter_length_le_of_imp h (finList n)

theorem boolCard_lt_of_strictSub {n : Nat} {x y : Fin n → Bool} (h : BoolStrictSub x y) :
    boolCard x < boolCard y := by
  obtain ⟨hsub, hne⟩ := h
  have hex : ∃ c : Fin n, x c = false ∧ y c = true :=
    Classical.byContradiction fun hall => by
      apply hne
      funext c
      cases hxc : x c with
      | true => exact (hsub c hxc).symm
      | false =>
        cases hyc : y c with
        | false => rfl
        | true => exact False.elim (hall ⟨c, hxc, hyc⟩)
  obtain ⟨c, hxc, hyc⟩ := hex
  exact filter_length_lt_of_strict hsub (mem_finList c) hxc hyc

/-- **Row-Weight Proper-Intent Bound (`proper_intent_card_le_row_weight`)**:
If every row in `rows` has Hamming weight at most `w`, then every proper intent `x ≠ top` has
Hamming weight `boolCard x ≤ w`. -/
theorem proper_intent_card_le_row_weight {n : Nat} {top : Fin n → Bool}
    {rows : List (Fin n → Bool)} {w : Nat}
    (hw : ∀ r ∈ rows, boolCard r ≤ w)
    {x : Fin n → Bool} (hx : IsIntent top rows x) (hne : x ≠ top) :
    boolCard x ≤ w := by
  obtain ⟨S, hS_mem, hS_eq⟩ := hx
  cases S with
  | nil => exact absurd hS_eq.symm hne
  | cons r₀ rs =>
    subst hS_eq
    exact Nat.le_trans (boolCard_le_of_sub (foldRowAnd_sub_head top r₀ rs))
      (hw r₀ (hS_mem r₀ List.mem_cons_self))

/-- Strictly increasing `BoolStrictSub`-chain of elements. -/
def IsStrictSubChain {α : Type} : List (α → Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: zs => BoolStrictSub x y ∧ IsStrictSubChain (y :: zs)

private theorem strictSubChain_last_card_ge {n : Nat} :
    ∀ (ch : List (Fin n → Bool)), IsStrictSubChain ch →
      ∀ (last : Fin n → Bool), ch ≠ [] → ch.getLast? = some last →
        ch.length - 1 ≤ boolCard last
  | [], _, _, hne, _ => absurd rfl hne
  | [x], _, last, _, hlast => by
    simp at hlast; subst hlast; simp
  | x :: y :: zs, ⟨hxy, hrest⟩, last, _, hlast => by
    have hlt : boolCard x < boolCard y := boolCard_lt_of_strictSub hxy
    -- Refine by strengthening: `boolCard x + (ch.length - 1) ≤ boolCard last`!
    have hstrong : ∀ (L : List (Fin n → Bool)), IsStrictSubChain L →
        ∀ (a z : Fin n → Bool), L.head? = some a → L.getLast? = some z →
          boolCard a + (L.length - 1) ≤ boolCard z := by
      intro L
      induction L with
      | nil => intros _ _ _ hh _; simp at hh
      | cons u us ih =>
        cases us with
        | nil =>
          intro _ a z hh hl
          simp at hh hl; subst hh; subst hl; simp
        | cons v vs =>
          intro ⟨huv, hvs⟩ a z hh hl
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          have hlast_vs : (v :: vs).getLast? = some z := by simpa using hl
          have ih_v := ih hvs v z rfl hlast_vs
          have huv_lt := boolCard_lt_of_strictSub huv
          simp only [List.length_cons] at ih_v ⊢
          omega
    have h := hstrong (x :: y :: zs) ⟨hxy, hrest⟩ x last rfl hlast
    omega

/-- **Row-Weight Lattice-Height Theorem (`intent_chain_length_le_row_weight_add_two`)**:
If every row of a binary matrix on `Fin n` has Hamming weight at most `w`, then every strict
inclusion chain of intents in `IsIntent top rows` has length at most `w + 2`. -/
theorem intent_chain_length_le_row_weight_add_two {n : Nat} {top : Fin n → Bool}
    {rows : List (Fin n → Bool)} {w : Nat}
    (hw : ∀ r ∈ rows, boolCard r ≤ w)
    {ch : List (Fin n → Bool)} (hch : IsStrictSubChain ch)
    (hint : ∀ x ∈ ch, IsIntent top rows x) :
    ch.length ≤ w + 2 := by
  cases ch with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b bs =>
      -- Drop the last element `z` of `a :: b :: bs`; the prefix `init` is nonempty, and its last
      -- element `p` satisfies `BoolStrictSub p z`, so `p ≠ top` (assuming `BoolSub z top`).
      have hint_sub_top : ∀ x, IsIntent top rows x → BoolSub x top := by
        intro x ⟨S, _, heq⟩; subst heq; exact foldRowAnd_sub_acc S top
      -- Split `b :: bs = mid ++ [z]`:
      have hex_snoc : ∀ (l : List (Fin n → Bool)), l ≠ [] →
          ∃ mid z, l = mid ++ [z] := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons u us ih =>
          intro _
          cases us with
          | nil => exact ⟨[], u, rfl⟩
          | cons v vs =>
            obtain ⟨m, z, heq⟩ := ih (by simp)
            exact ⟨u :: m, z, by simp [heq]⟩
      obtain ⟨mid, z, hsnoc⟩ := hex_snoc (b :: bs) (by simp)
      rw [hsnoc] at hch hint ⊢
      -- `a :: mid` is a nonempty `IsStrictSubChain` whose last element `p` has `BoolStrictSub p z`!
      have hprefix : ∀ (pre : List (Fin n → Bool)) (u : Fin n → Bool),
          IsStrictSubChain (pre ++ u :: [z]) →
          IsStrictSubChain (pre ++ [u]) ∧ BoolStrictSub u z := by
        intro pre
        induction pre with
        | nil =>
          intro u h
          simp only [List.nil_append, IsStrictSubChain] at h
          exact ⟨ trivial, h.1 ⟩
        | cons x xs ih =>
          intro u h
          cases xs with
          | nil =>
            simp only [List.cons_append, List.nil_append, IsStrictSubChain] at h ⊢
            exact ⟨⟨h.1, trivial⟩, h.2.1⟩
          | cons y ys =>
            simp only [List.cons_append, IsStrictSubChain] at h ⊢
            obtain ⟨h1, h2⟩ := ih u h.2
            exact ⟨⟨h.1, h1⟩, h2⟩
      obtain ⟨pre, p, hp_eq⟩ : ∃ pre p, a :: mid = pre ++ [p] := hex_snoc (a :: mid) (by simp)
      have hrew : a :: (mid ++ [z]) = pre ++ p :: [z] := by
        have h1 : (a :: mid) ++ [z] = (pre ++ [p]) ++ [z] := congrArg (· ++ [z]) hp_eq
        simpa [List.append_assoc] using h1
      rw [hrew] at hch hint
      obtain ⟨hch_pre, hpz⟩ := hprefix pre p hch
      have hp_mem : p ∈ pre ++ p :: [z] := by simp
      have hz_mem : z ∈ pre ++ p :: [z] := by simp
      have hz_top : BoolSub z top := hint_sub_top z (hint z hz_mem)
      have hp_ne_top : p ≠ top := by
        intro hptop
        apply hpz.2
        funext c
        have hp_top_c : p c = top c := congrFun hptop c
        cases htc : top c with
        | false =>
          rw [htc] at hp_top_c
          rw [hp_top_c]
          cases hzc : z c with
          | false => rfl
          | true => rw [hz_top c hzc] at htc; cases htc
        | true =>
          rw [htc] at hp_top_c
          rw [hp_top_c, hpz.1 c (by rw [hp_top_c]) ]
      have hp_card : boolCard p ≤ w :=
        proper_intent_card_le_row_weight hw (hint p hp_mem) hp_ne_top
      have hlast_pre : (pre ++ [p]).getLast? = some p := by simp
      have hlen_pre := strictSubChain_last_card_ge (pre ++ [p]) hch_pre p (by simp) hlast_pre
      have hlen_eq : (a :: (mid ++ [z])).length = (pre ++ [p]).length + 1 := by
        rw [hrew]; simp [List.length_append]
      rw [hlen_eq]
      omega

/-- Enumerate all sublists of `l` of length at most `h`. -/
def sublistsLenLe {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | h + 1, a :: as =>
    sublistsLenLe (h + 1) as ++ (sublistsLenLe h as).map (a :: ·)

/-- Sum of binomial coefficients `∑_{d=0}^h n.choose d`. -/
def sumChooseLe : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 1
  | n + 1, h + 1 => sumChooseLe n (h + 1) + sumChooseLe n h

theorem sublistsLenLe_length {α : Type} :
    ∀ (h : Nat) (l : List α), (sublistsLenLe h l).length = sumChooseLe l.length h
  | 0, _ => by simp [sublistsLenLe, sumChooseLe]
  | _ + 1, [] => by simp [sublistsLenLe, sumChooseLe]
  | h + 1, _ :: as => by
    simp [sublistsLenLe, sumChooseLe, sublistsLenLe_length (h + 1) as, sublistsLenLe_length h as]

private theorem filter_mem_sublistsLenLe {α : Type} (p : α → Bool) :
    ∀ (h : Nat) (l : List α), (l.filter p).length ≤ h → l.filter p ∈ sublistsLenLe h l
  | 0, l, hlen => by
    have hnil : l.filter p = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil]; simp [sublistsLenLe]
  | _ + 1, [], _ => by simp [sublistsLenLe]
  | h + 1, a :: as, hlen => by
    simp only [List.filter_cons] at hlen ⊢
    simp only [sublistsLenLe, List.mem_append, List.mem_map]
    cases hpa : p a with
    | false =>
      rw [hpa] at hlen
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      exact .inl (filter_mem_sublistsLenLe p (h + 1) as hlen)
    | true =>
      rw [hpa] at hlen
      simp only [↓reduceIte, List.length_cons] at hlen ⊢
      exact .inr ⟨as.filter p, filter_mem_sublistsLenLe p h as (by omega), rfl⟩

/-- Convert a list of `Fin q` elements to its indicator mask `Fin q → Bool`. -/
def listToMask {q : Nat} (s : List (Fin q)) : Fin q → Bool :=
  fun x => decide (x ∈ s)

private theorem listToMask_filter_eq {q : Nat} (x : Fin q → Bool) :
    listToMask ((finList q).filter x) = x := by
  funext i
  dsimp only [listToMask]
  cases hxi : x i with
  | false =>
    apply decide_eq_false
    intro hmem
    have hf := (List.mem_filter.mp hmem).2
    rw [hxi] at hf; cases hf
  | true =>
    apply decide_eq_true
    exact List.mem_filter.mpr ⟨mem_finList i, hxi⟩

/-- **Bounded-Height Chain-Subset Cardinality Bound (`nodup_small_subsets_le_sumChooseLe`)**:
Any duplicate-free list `U` of subsets of `Fin q` each having `boolCard ≤ h` has length at most
`sumChooseLe q h = ∑_{d=0}^h q.choose d = O(q^h)`. -/
theorem nodup_small_subsets_le_sumChooseLe {q h : Nat} {U : List (Fin q → Bool)}
    (hnd : U.Nodup) (hcard : ∀ x ∈ U, boolCard x ≤ h) :
    U.length ≤ sumChooseLe q h := by
  let cover := (sublistsLenLe h (finList q)).map listToMask
  have hsub : ∀ x ∈ U, x ∈ cover := by
    intro x hx
    dsimp only [cover]
    rw [List.mem_map]
    refine ⟨(finList q).filter x, ?_, listToMask_filter_eq x⟩
    exact filter_mem_sublistsLenLe x h (finList q) (hcard x hx)
  have hlen : cover.length = sumChooseLe q h := by
    dsimp only [cover]
    rw [List.length_map, sublistsLenLe_length, finList_length]
  rw [← hlen]
  exact nodup_length_le_of_subset hnd hsub

/-! ## Section 3: Exact Reductions `3-SAT (≤ 3) ↔ Exact 3-SAT ↔ NAE-3SAT ↔ Betweenness` -/

/-- Strict lexicographic step: if `A < B` and `r₁ < K`, then `A * K + r₁ < B * K + r₂`. -/
theorem lex_pair_lt_of_lt {A B K r₁ r₂ : Nat} (hab : A < B) (hr₁ : r₁ < K) :
    A * K + r₁ < B * K + r₂ := by
  have hmul : (A + 1) * K ≤ B * K := Nat.mul_le_mul_right K hab
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- A Boolean literal over `Fin n`: `(var, true)` is `x_var` and `(var, false)` is `¬x_var`. -/
structure Lit (n : Nat) where
  var : Fin n
  pos : Bool
  deriving DecidableEq

/-- Evaluate a literal under assignment `σ : Fin n → Bool`. -/
def evalLit {n : Nat} (σ : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

/-- Standard 3-CNF clause of width `1`, `2`, or `3`. -/
inductive Clause123 (n : Nat) where
  | c1 : Lit n → Clause123 n
  | c2 : Lit n → Lit n → Clause123 n
  | c3 : Lit n → Lit n → Lit n → Clause123 n
  deriving DecidableEq

/-- Evaluate a width-`≤ 3` clause. -/
def evalClause123 {n : Nat} (σ : Fin n → Bool) : Clause123 n → Bool
  | .c1 l₁ => evalLit σ l₁
  | .c2 l₁ l₂ => evalLit σ l₁ || evalLit σ l₂
  | .c3 l₁ l₂ l₃ => evalLit σ l₁ || evalLit σ l₂ || evalLit σ l₃

/-- Satisfiability of a 3-CNF formula with clauses of width `1`, `2`, or `3`. -/
def Sat123 {n : Nat} (F : List (Clause123 n)) : Prop :=
  ∃ σ : Fin n → Bool, ∀ C ∈ F, evalClause123 σ C = true

/-- Exact-width-3 clause `(l₁, l₂, l₃)`. -/
structure Clause3 (n : Nat) where
  l₁ : Lit n
  l₂ : Lit n
  l₃ : Lit n
  deriving DecidableEq

/-- Evaluate an exact-3-SAT clause. -/
def evalClause3 {n : Nat} (σ : Fin n → Bool) (C : Clause3 n) : Bool :=
  evalLit σ C.l₁ || evalLit σ C.l₂ || evalLit σ C.l₃

/-- Satisfiability of an exact-3-SAT formula (list representation). -/
def Sat3 {n : Nat} (F : List (Clause3 n)) : Prop :=
  ∃ σ : Fin n → Bool, ∀ C ∈ F, evalClause3 σ C = true

/-- Lift a literal from `Fin n` to `Fin (n + 2)`. -/
def liftLit2 {n : Nat} (l : Lit n) : Lit (n + 2) :=
  ⟨⟨l.var.val, by omega⟩, l.pos⟩

/-- Pad a width-`≤ 3` clause into `1`, `2`, or `4` exact-3-clauses using global padding variables
`p = n` and `q = n + 1`. -/
def padClause {n : Nat} : Clause123 n → List (Clause3 (n + 2))
  | .c1 l₁ =>
    let pPos : Lit (n + 2) := ⟨⟨n, by omega⟩, true⟩
    let pNeg : Lit (n + 2) := ⟨⟨n, by omega⟩, false⟩
    let qPos : Lit (n + 2) := ⟨⟨n + 1, by omega⟩, true⟩
    let qNeg : Lit (n + 2) := ⟨⟨n + 1, by omega⟩, false⟩
    let l₁' := liftLit2 l₁
    [⟨l₁', pPos, qPos⟩, ⟨l₁', pPos, qNeg⟩, ⟨l₁', pNeg, qPos⟩, ⟨l₁', pNeg, qNeg⟩]
  | .c2 l₁ l₂ =>
    let pPos : Lit (n + 2) := ⟨⟨n, by omega⟩, true⟩
    let pNeg : Lit (n + 2) := ⟨⟨n, by omega⟩, false⟩
    let l₁' := liftLit2 l₁
    let l₂' := liftLit2 l₂
    [⟨l₁', l₂', pPos⟩, ⟨l₁', l₂', pNeg⟩]
  | .c3 l₁ l₂ l₃ =>
    [⟨liftLit2 l₁, liftLit2 l₂, liftLit2 l₃⟩]

/-- Pad an entire `Clause123` formula into an exact-3-CNF formula. -/
def padFormula {n : Nat} : List (Clause123 n) → List (Clause3 (n + 2))
  | [] => []
  | c :: cs => padClause c ++ padFormula cs

private theorem evalClause123_iff_padClause {n : Nat} (τ : Fin (n + 2) → Bool) (C : Clause123 n) :
    evalClause123 (fun v : Fin n => τ ⟨v.val, by omega⟩) C = true ↔
      (∀ D ∈ padClause C, evalClause3 τ D = true) := by
  let σ : Fin n → Bool := fun v => τ ⟨v.val, by omega⟩
  change evalClause123 σ C = true ↔ (∀ D ∈ padClause C, evalClause3 τ D = true)
  have hlift : ∀ l : Lit n, evalLit τ (liftLit2 l) = evalLit σ l := fun _ => rfl
  have hpPos : evalLit τ ⟨⟨n, by omega⟩, true⟩ = τ ⟨n, by omega⟩ := rfl
  have hpNeg : evalLit τ ⟨⟨n, by omega⟩, false⟩ = !(τ ⟨n, by omega⟩) := rfl
  have hqPos : evalLit τ ⟨⟨n + 1, by omega⟩, true⟩ = τ ⟨n + 1, by omega⟩ := rfl
  have hqNeg : evalLit τ ⟨⟨n + 1, by omega⟩, false⟩ = !(τ ⟨n + 1, by omega⟩) := rfl
  cases C with
  | c1 l₁ =>
    simp only [evalClause123, padClause, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, evalClause3, hlift, hpPos, hpNeg, hqPos, hqNeg]
    cases evalLit σ l₁ <;> cases τ ⟨n, by omega⟩ <;> cases τ ⟨n + 1, by omega⟩ <;> simp
  | c2 l₁ l₂ =>
    simp only [evalClause123, padClause, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, evalClause3, hlift, hpPos, hpNeg]
    cases evalLit σ l₁ <;> cases evalLit σ l₂ <;> cases τ ⟨n, by omega⟩ <;> simp
  | c3 l₁ l₂ l₃ =>
    simp [evalClause123, padClause, evalClause3, hlift]

private theorem forall_mem_padFormula {n : Nat} (τ : Fin (n + 2) → Bool) :
    ∀ (F : List (Clause123 n)),
      (∀ D ∈ padFormula F, evalClause3 τ D = true) ↔
        (∀ C ∈ F, ∀ D ∈ padClause C, evalClause3 τ D = true)
  | [] => by simp [padFormula]
  | c :: cs => by
    simp only [padFormula, List.mem_append, List.mem_cons]
    constructor
    · intro h C hC D hD
      rcases hC with rfl | hcs
      · exact h D (.inl hD)
      · exact ((forall_mem_padFormula τ cs).mp (fun E hE => h E (.inr hE))) C hcs D hD
    · intro h D hD
      rcases hD with hDc | hDcs
      · exact h c (.inl rfl) D hDc
      · exact ((forall_mem_padFormula τ cs).mpr (fun C hC => h C (.inr hC))) D hDcs

/-- **Stage 1 Exactness (`sat123_iff_sat3_padFormula`)**:
A width-`≤ 3` 3-CNF formula `F` is satisfiable iff `padFormula F` is satisfiable as an exact-3-CNF
formula. -/
theorem sat123_iff_sat3_padFormula {n : Nat} (F : List (Clause123 n)) :
    Sat123 F ↔ Sat3 (padFormula F) := by
  constructor
  · rintro ⟨σ, hσ⟩
    let τ : Fin (n + 2) → Bool := fun k => if hk : k.val < n then σ ⟨k.val, hk⟩ else false
    have hagree : (fun v : Fin n => τ ⟨v.val, by omega⟩) = σ := by
      funext v
      dsimp only [τ]
      rw [dif_pos v.isLt]
    refine ⟨τ, (forall_mem_padFormula τ F).mpr ?_⟩
    intro C hC
    rw [← evalClause123_iff_padClause τ C, hagree]
    exact hσ C hC
  · rintro ⟨τ, hτ⟩
    have hall := (forall_mem_padFormula τ F).mp hτ
    refine ⟨fun v : Fin n => τ ⟨v.val, by omega⟩, fun C hC => ?_⟩
    exact (evalClause123_iff_padClause τ C).mpr (hall C hC)

/-- Evaluate a Not-All-Equal 3-clause: at least one literal is `true` and at least one is `false`. -/
def evalNAE3 {n : Nat} (σ : Fin n → Bool) (C : Clause3 n) : Bool :=
  (evalLit σ C.l₁ || evalLit σ C.l₂ || evalLit σ C.l₃) &&
  (!(evalLit σ C.l₁) || !(evalLit σ C.l₂) || !(evalLit σ C.l₃))

/-- Indexed exact-3-SAT satisfiability. -/
def Sat3Indexed {n m : Nat} (F : Fin m → Clause3 n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ j : Fin m, evalClause3 σ (F j) = true

/-- Indexed NAE-3SAT satisfiability. -/
def NAE3SatIndexed {n m : Nat} (G : Fin m → Clause3 n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ j : Fin m, evalNAE3 σ (G j) = true

/-- Convert a list of `Clause3 n` into an indexed family `Fin F.length → Clause3 n`. -/
def listToIndexedClause3 {n : Nat} (F : List (Clause3 n)) : Fin F.length → Clause3 n :=
  fun j => F[j.val]'j.isLt

theorem sat3_iff_sat3Indexed {n : Nat} (F : List (Clause3 n)) :
    Sat3 F ↔ Sat3Indexed (listToIndexedClause3 F) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, fun j => hσ (F[j.val]'j.isLt) (List.getElem_mem _)⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun C hC => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
    exact hσ ⟨i, hi⟩

/-- NAE-3SAT is invariant under complementing all variable assignments (`!σ`). -/
theorem evalNAE3_compl {n : Nat} (σ : Fin n → Bool) (C : Clause3 n) :
    evalNAE3 (fun v => !(σ v)) C = evalNAE3 σ C := by
  have hlit : ∀ l : Lit n, evalLit (fun v => !(σ v)) l = !(evalLit σ l) := by
    intro ⟨v, p⟩
    cases p <;> cases σ v <;> rfl
  dsimp only [evalNAE3]
  rw [hlit, hlit, hlit]
  cases evalLit σ C.l₁ <;> cases evalLit σ C.l₂ <;> cases evalLit σ C.l₃ <;> rfl

/-- Schaefer's 2-clause Exact-3-SAT to NAE-3SAT gadget:
variable `n` is the global false-anchor `z₀`, and variable `n + 1 + j` is selector `s_j`.
Clause `j = (l₁, l₂, l₃)` maps to clauses `2*j = (l₁, l₂, +s_j)` and `2*j + 1 = (-s_j, l₃, +z₀)`. -/
def toNAE {n m : Nat} (F : Fin m → Clause3 n) : Fin (2 * m) → Clause3 (n + 1 + m) :=
  fun q =>
    let j : Fin m := ⟨q.val / 2, by omega⟩
    let C := F j
    let liftL : Lit n → Lit (n + 1 + m) := fun l => ⟨⟨l.var.val, by omega⟩, l.pos⟩
    let sPos : Lit (n + 1 + m) := ⟨⟨n + 1 + j.val, by omega⟩, true⟩
    let sNeg : Lit (n + 1 + m) := ⟨⟨n + 1 + j.val, by omega⟩, false⟩
    let zPos : Lit (n + 1 + m) := ⟨⟨n, by omega⟩, true⟩
    if q.val % 2 = 0 then
      ⟨liftL C.l₁, liftL C.l₂, sPos⟩
    else
      ⟨sNeg, liftL C.l₃, zPos⟩

/-- **Stage 2 Exactness (`sat3Indexed_iff_nae3Sat_toNAE`)**:
`F` is satisfiable as an Exact-3-SAT instance iff `toNAE F` is NAE-satisfiable. -/
theorem sat3Indexed_iff_nae3Sat_toNAE {n m : Nat} (F : Fin m → Clause3 n) :
    Sat3Indexed F ↔ NAE3SatIndexed (toNAE F) := by
  constructor
  · rintro ⟨σ, hσ⟩
    let τ : Fin (n + 1 + m) → Bool := fun k =>
      if hk : k.val < n then
        σ ⟨k.val, hk⟩
      else if hk2 : k.val = n then
        false
      else
        let j : Fin m := ⟨k.val - (n + 1), by have := k.isLt; omega⟩
        !(evalLit σ (F j).l₁) && !(evalLit σ (F j).l₂)
    have hlift : ∀ l : Lit n, evalLit τ ⟨⟨l.var.val, by omega⟩, l.pos⟩ = evalLit σ l := by
      intro ⟨v, p⟩
      dsimp only [evalLit, τ]
      rw [dif_pos v.isLt]
    have hz : τ ⟨n, by omega⟩ = false := by
      have hn : ¬ ((⟨n, by omega⟩ : Fin (n + 1 + m)).val < n) := by dsimp; omega
      dsimp only [τ]
      rw [dif_neg hn, dif_pos rfl]
    have hs : ∀ j : Fin m,
        τ ⟨n + 1 + j.val, by omega⟩ = (!(evalLit σ (F j).l₁) && !(evalLit σ (F j).l₂)) := by
      intro j
      have := j.isLt
      have hn1 : ¬ ((⟨n + 1 + j.val, by omega⟩ : Fin (n + 1 + m)).val < n) := by dsimp; omega
      have hn2 : ¬ ((⟨n + 1 + j.val, by omega⟩ : Fin (n + 1 + m)).val = n) := by dsimp; omega
      dsimp only [τ]
      rw [dif_neg hn1, dif_neg hn2]
      have hj : (⟨n + 1 + j.val - (n + 1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hj]
    refine ⟨τ, fun q => ?_⟩
    have hq_lt := q.isLt
    let j : Fin m := ⟨q.val / 2, by omega⟩
    have hCj : evalClause3 σ (F j) = true := hσ j
    dsimp only [evalClause3] at hCj
    have hsPos : evalLit τ ⟨⟨n + 1 + j.val, by omega⟩, true⟩ =
        (!(evalLit σ (F j).l₁) && !(evalLit σ (F j).l₂)) := hs j
    have hsNeg : evalLit τ ⟨⟨n + 1 + j.val, by omega⟩, false⟩ =
        !(!(evalLit σ (F j).l₁) && !(evalLit σ (F j).l₂)) := by
      change (if false = true then τ ⟨n + 1 + j.val, _⟩ else !(τ ⟨n + 1 + j.val, _⟩)) = _
      simp only [Bool.false_eq_true, ↓reduceIte, hs j]
    have hzPos : evalLit τ ⟨⟨n, by omega⟩, true⟩ = false := hz
    dsimp only [toNAE]
    by_cases hmod : q.val % 2 = 0
    · rw [if_pos hmod]
      change evalNAE3 τ ⟨⟨⟨(F j).l₁.var.val, _⟩, (F j).l₁.pos⟩,
        ⟨⟨(F j).l₂.var.val, _⟩, (F j).l₂.pos⟩,
        ⟨⟨n + 1 + j.val, _⟩, true⟩⟩ = true
      dsimp only [evalNAE3]
      rw [hlift, hlift, hsPos]
      revert hCj
      cases evalLit σ (F j).l₁ <;> cases evalLit σ (F j).l₂ <;>
        cases evalLit σ (F j).l₃ <;> simp
    · rw [if_neg hmod]
      change evalNAE3 τ ⟨⟨⟨n + 1 + j.val, _⟩, false⟩,
        ⟨⟨(F j).l₃.var.val, _⟩, (F j).l₃.pos⟩,
        ⟨⟨n, _⟩, true⟩⟩ = true
      dsimp only [evalNAE3]
      rw [hsNeg, hlift, hzPos]
      revert hCj
      cases evalLit σ (F j).l₁ <;> cases evalLit σ (F j).l₂ <;>
        cases evalLit σ (F j).l₃ <;> simp
  · rintro ⟨τ₀, hτ₀⟩
    let zIdx : Fin (n + 1 + m) := ⟨n, by omega⟩
    let τ : Fin (n + 1 + m) → Bool :=
      if τ₀ zIdx then (fun k => !(τ₀ k)) else τ₀
    have hτ : ∀ q : Fin (2 * m), evalNAE3 τ (toNAE F q) = true := by
      intro q
      dsimp only [τ]
      split
      · rw [evalNAE3_compl]; exact hτ₀ q
      · exact hτ₀ q
    have hz : τ zIdx = false := by
      dsimp only [τ]
      cases h : τ₀ zIdx <;> simp [h]
    let σ : Fin n → Bool := fun v => τ ⟨v.val, by omega⟩
    have hlift : ∀ l : Lit n, evalLit τ ⟨⟨l.var.val, by omega⟩, l.pos⟩ = evalLit σ l := by
      intro ⟨v, p⟩; rfl
    refine ⟨σ, fun j => ?_⟩
    have hj_lt := j.isLt
    let q0 : Fin (2 * m) := ⟨2 * j.val, by omega⟩
    let q1 : Fin (2 * m) := ⟨2 * j.val + 1, by omega⟩
    have h0 := hτ q0
    have h1 := hτ q1
    have hq0_nat : q0.val / 2 = j.val := by dsimp [q0]; omega
    have hq1_nat : q1.val / 2 = j.val := by dsimp [q1]; omega
    have hq0_div : (⟨q0.val / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; exact hq0_nat)
    have hq1_div : (⟨q1.val / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; exact hq1_nat)
    have hq0_mod : q0.val % 2 = 0 := by dsimp [q0]; omega
    have hq1_mod : ¬ (q1.val % 2 = 0) := by dsimp [q1]; omega
    dsimp only [toNAE] at h0 h1
    rw [if_pos hq0_mod] at h0
    rw [if_neg hq1_mod] at h1
    simp only [hq0_div, hq0_nat] at h0
    simp only [hq1_div, hq1_nat] at h1
    dsimp only [evalNAE3] at h0 h1
    rw [hlift, hlift] at h0
    rw [hlift] at h1
    have hsPos : evalLit τ ⟨⟨n + 1 + j.val, by omega⟩, true⟩ = τ ⟨n + 1 + j.val, by omega⟩ := rfl
    have hsNeg : evalLit τ ⟨⟨n + 1 + j.val, by omega⟩, false⟩ = !(τ ⟨n + 1 + j.val, by omega⟩) := rfl
    have hzPos : evalLit τ ⟨⟨n, by omega⟩, true⟩ = false := hz
    rw [hsPos] at h0
    rw [hsNeg, hzPos] at h1
    dsimp only [evalClause3]
    revert h0 h1
    cases evalLit σ (F j).l₁ <;> cases evalLit σ (F j).l₂ <;>
      cases evalLit σ (F j).l₃ <;> cases τ ⟨n + 1 + j.val, by omega⟩ <;> simp

/-- A valid Betweenness triple `(a, b, c)` over `Fin k` with pairwise distinct elements. -/
structure Triple (k : Nat) where
  a : Fin k
  b : Fin k
  c : Fin k
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c

/-- Betweenness satisfiability: there exists an injective ranking `rank : Fin k → Nat` placing
`b` strictly between `a` and `c` for every triple `(a, b, c)`. -/
def BetweennessSat {k m : Nat} (T : Fin m → Triple k) : Prop :=
  ∃ rank : Fin k → Nat,
    (∀ x y : Fin k, rank x = rank y → x = y) ∧
    (∀ t : Fin m,
      (rank (T t).a < rank (T t).b ∧ rank (T t).b < rank (T t).c) ∨
      (rank (T t).c < rank (T t).b ∧ rank (T t).b < rank (T t).a))

/-- Element constructors for the `NAE-3SAT → Betweenness` reduction on `Fin (1 + 2 * N + 4 * M)`:
- `0`: `btwCenter`
- `1 + 2 * i`: `btwVarPos i`
- `2 + 2 * i`: `btwVarNeg i`
- `1 + 2 * N + 4 * j + r` (`r ∈ {0, 1, 2}`): `btwOcc j r`
- `1 + 2 * N + 4 * j + 3`: `btwHelper j`. -/
def btwCenter (N M : Nat) : Fin (1 + 2 * N + 4 * M) := ⟨0, by omega⟩
def btwVarPos {N : Nat} (M : Nat) (i : Fin N) : Fin (1 + 2 * N + 4 * M) := ⟨1 + 2 * i.val, by omega⟩
def btwVarNeg {N : Nat} (M : Nat) (i : Fin N) : Fin (1 + 2 * N + 4 * M) := ⟨2 + 2 * i.val, by omega⟩
def btwOcc (N : Nat) {M : Nat} (j : Fin M) (r : Fin 3) : Fin (1 + 2 * N + 4 * M) :=
  ⟨1 + 2 * N + 4 * j.val + r.val, by omega⟩
def btwHelper (N : Nat) {M : Nat} (j : Fin M) : Fin (1 + 2 * N + 4 * M) :=
  ⟨1 + 2 * N + 4 * j.val + 3, by omega⟩

/-- Opposite pole of a literal `l`: `btwVarNeg l.var` if `l.pos = true`, else `btwVarPos l.var`. -/
def btwOppPole {N : Nat} (M : Nat) (l : Lit N) : Fin (1 + 2 * N + 4 * M) :=
  if l.pos then btwVarNeg M l.var else btwVarPos M l.var

private theorem btwOppPole_bounds {N M : Nat} (l : Lit N) :
    1 ≤ (btwOppPole M l).val ∧ (btwOppPole M l).val ≤ 2 * N := by
  have := l.var.isLt
  unfold btwOppPole
  cases l.pos <;> simp [btwVarNeg, btwVarPos] <;> omega

/-- Reduction from `NAE-3SAT` (`N` variables, `M` clauses) to `Betweenness` with `1 + 2*N + 4*M`
elements and `N + 5*M` triples:
- `t < N`: variable pole-separation triple `(btwVarPos i, btwCenter, btwVarNeg i)`
- `t = N + 5*j + 0..2`: literal-link triples `(btwOcc j r, btwCenter, btwOppPole l_{j,r})`
- `t = N + 5*j + 3`: pair-helper triple `(btwOcc j 0, btwHelper j, btwOcc j 1)`
- `t = N + 5*j + 4`: center-crossing triple `(btwOcc j 2, btwCenter, btwHelper j)`. -/
def toBetweenness {N M : Nat} (G : Fin M → Clause3 N) :
    Fin (N + 5 * M) → Triple (1 + 2 * N + 4 * M) :=
  fun t =>
    if ht : t.val < N then
      let i : Fin N := ⟨t.val, ht⟩
      ⟨btwVarPos M i, btwCenter N M, btwVarNeg M i,
        fun h => by have := congrArg Fin.val h; dsimp [btwVarPos, btwCenter] at this; omega,
        fun h => by have := congrArg Fin.val h; dsimp [btwVarPos, btwVarNeg] at this; omega,
        fun h => by have := congrArg Fin.val h; dsimp [btwCenter, btwVarNeg] at this; omega⟩
    else
      let rem := t.val - N
      let j : Fin M := ⟨rem / 5, by have := t.isLt; dsimp [rem]; omega⟩
      let kind := rem % 5
      let C := G j
      if kind = 0 then
        ⟨btwOcc N j ⟨0, by omega⟩, btwCenter N M, btwOppPole M C.l₁,
          fun h => by have := congrArg Fin.val h; dsimp [btwOcc, btwCenter] at this; omega,
          fun h => by
            have hb := btwOppPole_bounds (M := M) C.l₁
            have := congrArg Fin.val h; dsimp [btwOcc] at this; omega,
          fun h => by
            have hb := btwOppPole_bounds (M := M) C.l₁
            have := congrArg Fin.val h; dsimp [btwCenter] at this; omega⟩
      else if kind = 1 then
        ⟨btwOcc N j ⟨1, by omega⟩, btwCenter N M, btwOppPole M C.l₂,
          fun h => by have := congrArg Fin.val h; dsimp [btwOcc, btwCenter] at this; omega,
          fun h => by
            have hb := btwOppPole_bounds (M := M) C.l₂
            have := congrArg Fin.val h; dsimp [btwOcc] at this; omega,
          fun h => by
            have hb := btwOppPole_bounds (M := M) C.l₂
            have := congrArg Fin.val h; dsimp [btwCenter] at this; omega⟩
      else if kind = 2 then
        ⟨btwOcc N j ⟨2, by omega⟩, btwCenter N M, btwOppPole M C.l₃,
          fun h => by have := congrArg Fin.val h; dsimp [btwOcc, btwCenter] at this; omega,
          fun h => by
            have hb := btwOppPole_bounds (M := M) C.l₃
            have := congrArg Fin.val h; dsimp [btwOcc] at this; omega,
          fun h => by
            have hb := btwOppPole_bounds (M := M) C.l₃
            have := congrArg Fin.val h; dsimp [btwCenter] at this; omega⟩
      else if kind = 3 then
        ⟨btwOcc N j ⟨0, by omega⟩, btwHelper N j, btwOcc N j ⟨1, by omega⟩,
          fun h => by have := congrArg Fin.val h; dsimp [btwOcc, btwHelper] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp [btwOcc] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp [btwHelper, btwOcc] at this; omega⟩
      else
        ⟨btwOcc N j ⟨2, by omega⟩, btwCenter N M, btwHelper N j,
          fun h => by have := congrArg Fin.val h; dsimp [btwOcc, btwCenter] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp [btwOcc, btwHelper] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp [btwCenter, btwHelper] at this; omega⟩

/-- Closed-form slot ranking for the forward direction `NAE-3SAT → Betweenness`:
center sits at `C = N + 4 * M`; left slots sit in `[0, C)` and right slots sit in `[C + 1, 2*C + 1)`.
For each clause `j`, slots `N + 4*j + {0, 1, 2, 3}` on the left and right place `(occ0, occ1, occ2, helper)`
with distinct offsets in `{0, 1, 2, 3}` across all 4 elements. -/
private def clauseElemSlot (b₁ b₂ b₃ : Bool) (r : Nat) : Bool × Nat :=
  -- returns `(isLeft, offset ∈ {0, 1, 2, 3})`, with distinct offsets `0, 1, 2, 3` for `r = 0, 1, 2, 3`!
  if b₁ != b₂ then
    if !b₃ then
      if r = 0 then (b₁, 0)
      else if r = 1 then (b₂, 1)
      else if r = 2 then (b₃, 2)
      else (true, 3)
    else
      if r = 0 then (b₁, 1)
      else if r = 1 then (b₂, 2)
      else if r = 2 then (b₃, 3)
      else (false, 0)
  else if b₁ then
    -- `(true, true, false)`
    if r = 0 then (true, 0)
    else if r = 1 then (true, 2)
    else if r = 2 then (false, 3)
    else (true, 1)
  else
    -- `(false, false, true)`
    if r = 0 then (false, 0)
    else if r = 1 then (false, 2)
    else if r = 2 then (true, 3)
    else (false, 1)

private theorem clauseElemSlot_offset_lt (b₁ b₂ b₃ : Bool) (r : Nat) (hr : r < 4) :
    (clauseElemSlot b₁ b₂ b₃ r).2 < 4 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem clauseElemSlot_offset_inj (b₁ b₂ b₃ : Bool) {r₁ r₂ : Nat}
    (hr₁ : r₁ < 4) (hr₂ : r₂ < 4)
    (heq : (clauseElemSlot b₁ b₂ b₃ r₁).2 = (clauseElemSlot b₁ b₂ b₃ r₂).2) :
    r₁ = r₂ := by
  have h1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 := by omega
  have h2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl <;>
    revert heq <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

/-- Forward ranking function `Fin (1 + 2 * N + 4 * M) → Nat` from a satisfying NAE assignment `σ`. -/
private def btwForwardRank {N M : Nat} (G : Fin M → Clause3 N) (σ : Fin N → Bool)
    (x : Fin (1 + 2 * N + 4 * M)) : Nat :=
  let C := N + 4 * M
  if hx0 : x.val = 0 then
    C
  else if hx : x.val ≤ 2 * N then
    let i : Fin N := ⟨(x.val - 1) / 2, by omega⟩
    let isPosPole : Bool := decide ((x.val - 1) % 2 = 0)
    let isLeft : Bool := if isPosPole then σ i else !(σ i)
    if isLeft then i.val else C + 1 + i.val
  else
    let u := x.val - (1 + 2 * N)
    let j : Fin M := ⟨u / 4, by have := x.isLt; dsimp [u]; omega⟩
    let r := u % 4
    let Cl := G j
    let (isLeft, off) := clauseElemSlot (evalLit σ Cl.l₁) (evalLit σ Cl.l₂) (evalLit σ Cl.l₃) r
    let grp := N + 4 * j.val + off
    if isLeft then grp else C + 1 + grp

private theorem btwForwardRank_inj {N M : Nat} (G : Fin M → Clause3 N) (σ : Fin N → Bool) :
    ∀ x y : Fin (1 + 2 * N + 4 * M), btwForwardRank G σ x = btwForwardRank G σ y → x = y := by
  intro x y heq
  have hx_lt := x.isLt
  have hy_lt := y.isLt
  apply Fin.ext
  have hx_lt := x.isLt
  have hy_lt := y.isLt
  dsimp only [btwForwardRank] at heq
  by_cases hx0 : x.val = 0
  · rw [dif_pos hx0] at heq
    by_cases hy0 : y.val = 0
    · omega
    · rw [dif_neg hy0] at heq
      by_cases hy1 : y.val ≤ 2 * N
      · rw [dif_pos hy1] at heq
        split at heq <;> split at heq <;> omega
      · rw [dif_neg hy1] at heq
        have hoff := clauseElemSlot_offset_lt
          (evalLit σ (G ⟨(y.val - (1 + 2 * N)) / 4, by omega⟩).l₁)
          (evalLit σ (G ⟨(y.val - (1 + 2 * N)) / 4, by omega⟩).l₂)
          (evalLit σ (G ⟨(y.val - (1 + 2 * N)) / 4, by omega⟩).l₃)
          ((y.val - (1 + 2 * N)) % 4) (by omega)
        split at heq <;> omega
  · rw [dif_neg hx0] at heq
    by_cases hy0 : y.val = 0
    · rw [dif_pos hy0] at heq
      by_cases hx1 : x.val ≤ 2 * N
      · rw [dif_pos hx1] at heq
        split at heq <;> split at heq <;> omega
      · rw [dif_neg hx1] at heq
        have hoff := clauseElemSlot_offset_lt
          (evalLit σ (G ⟨(x.val - (1 + 2 * N)) / 4, by omega⟩).l₁)
          (evalLit σ (G ⟨(x.val - (1 + 2 * N)) / 4, by omega⟩).l₂)
          (evalLit σ (G ⟨(x.val - (1 + 2 * N)) / 4, by omega⟩).l₃)
          ((x.val - (1 + 2 * N)) % 4) (by omega)
        split at heq <;> omega
    · rw [dif_neg hy0] at heq
      by_cases hx1 : x.val ≤ 2 * N <;> by_cases hy1 : y.val ≤ 2 * N
      · rw [dif_pos hx1, dif_pos hy1] at heq
        let ix : Fin N := ⟨(x.val - 1) / 2, by omega⟩
        let iy : Fin N := ⟨(y.val - 1) / 2, by omega⟩
        change (if (if decide ((x.val - 1) % 2 = 0) then σ ix else !(σ ix)) then ix.val
                else N + 4 * M + 1 + ix.val) =
               (if (if decide ((y.val - 1) % 2 = 0) then σ iy else !(σ iy)) then iy.val
                else N + 4 * M + 1 + iy.val) at heq
        have hix_lt : ix.val < N := ix.isLt
        have hiy_lt : iy.val < N := iy.isLt
        have hix_iy : ix.val = iy.val ∧
            (if decide ((x.val - 1) % 2 = 0) then σ ix else !(σ ix)) =
            (if decide ((y.val - 1) % 2 = 0) then σ iy else !(σ iy)) := by
          revert heq
          cases (if decide ((x.val - 1) % 2 = 0) then σ ix else !(σ ix)) <;>
            cases (if decide ((y.val - 1) % 2 = 0) then σ iy else !(σ iy)) <;>
            intro heq <;> simp at heq ⊢ <;>
            dsimp only [ix, iy] at hix_lt hiy_lt heq ⊢ <;> omega
        obtain ⟨hdiv, hpol⟩ := hix_iy
        have hi_eq : ix = iy := Fin.ext hdiv
        rw [hi_eq] at hpol
        dsimp only [ix, iy] at hdiv
        by_cases px : (x.val - 1) % 2 = 0 <;> by_cases py : (y.val - 1) % 2 = 0
        · omega
        · simp only [px, py, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hpol
          revert hpol; cases σ iy <;> simp
        · simp only [px, py, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hpol
          revert hpol; cases σ iy <;> simp
        · omega
      · rw [dif_pos hx1, dif_neg hy1] at heq
        have hoff := clauseElemSlot_offset_lt
          (evalLit σ (G ⟨(y.val - (1 + 2 * N)) / 4, by omega⟩).l₁)
          (evalLit σ (G ⟨(y.val - (1 + 2 * N)) / 4, by omega⟩).l₂)
          (evalLit σ (G ⟨(y.val - (1 + 2 * N)) / 4, by omega⟩).l₃)
          ((y.val - (1 + 2 * N)) % 4) (by omega)
        split at heq <;> split at heq <;> split at heq <;> omega
      · rw [dif_neg hx1, dif_pos hy1] at heq
        have hoff := clauseElemSlot_offset_lt
          (evalLit σ (G ⟨(x.val - (1 + 2 * N)) / 4, by omega⟩).l₁)
          (evalLit σ (G ⟨(x.val - (1 + 2 * N)) / 4, by omega⟩).l₂)
          (evalLit σ (G ⟨(x.val - (1 + 2 * N)) / 4, by omega⟩).l₃)
          ((x.val - (1 + 2 * N)) % 4) (by omega)
        split at heq <;> split at heq <;> split at heq <;> omega
      · rw [dif_neg hx1, dif_neg hy1] at heq
        let ux := x.val - (1 + 2 * N)
        let uy := y.val - (1 + 2 * N)
        let jx : Fin M := ⟨ux / 4, by omega⟩
        let jy : Fin M := ⟨uy / 4, by omega⟩
        let rx := ux % 4
        let ry := uy % 4
        let sx := clauseElemSlot (evalLit σ (G jx).l₁) (evalLit σ (G jx).l₂) (evalLit σ (G jx).l₃) rx
        let sy := clauseElemSlot (evalLit σ (G jy).l₁) (evalLit σ (G jy).l₂) (evalLit σ (G jy).l₃) ry
        have hjx_lt := jx.isLt
        have hjy_lt := jy.isLt
        have hoffx : sx.2 < 4 := clauseElemSlot_offset_lt _ _ _ rx (by dsimp [rx]; omega)
        have hoffy : sy.2 < 4 := clauseElemSlot_offset_lt _ _ _ ry (by dsimp [ry]; omega)
        have hgrp : N + 4 * jx.val + sx.2 = N + 4 * jy.val + sy.2 := by
          change (if sx.1 then N + 4 * jx.val + sx.2 else N + 4 * M + 1 + (N + 4 * jx.val + sx.2)) =
            (if sy.1 then N + 4 * jy.val + sy.2 else N + 4 * M + 1 + (N + 4 * jy.val + sy.2)) at heq
          cases hsx : sx.1 <;> cases hsy : sy.1 <;>
            simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
        have hj_val : jx.val = jy.val := by omega
        have hj_eq : jx = jy := Fin.ext hj_val
        have hoff_eq : sx.2 = sy.2 := by omega
        dsimp only [sx, sy] at hoff_eq
        rw [hj_eq] at hoff_eq
        have hr_eq : rx = ry :=
          clauseElemSlot_offset_inj _ _ _ (by dsimp [rx]; omega) (by dsimp [ry]; omega) hoff_eq
        dsimp only [jx, jy, rx, ry, ux, uy] at hj_val hr_eq
        omega

private theorem btwForwardRank_center {N M : Nat} (G : Fin M → Clause3 N) (σ : Fin N → Bool) :
    btwForwardRank G σ (btwCenter N M) = N + 4 * M := by
  simp [btwForwardRank, btwCenter]

private theorem btwForwardRank_varPos {N M : Nat} (G : Fin M → Clause3 N) (σ : Fin N → Bool)
    (i : Fin N) :
    btwForwardRank G σ (btwVarPos M i) = if σ i then i.val else (N + 4 * M) + 1 + i.val := by
  have hi := i.isLt
  have hn0 : ¬ ((btwVarPos M i).val = 0) := by dsimp [btwVarPos]; omega
  have hn1 : (btwVarPos M i).val ≤ 2 * N := by dsimp [btwVarPos]; omega
  dsimp only [btwForwardRank]
  rw [dif_neg hn0, dif_pos hn1]
  have hdiv_nat : ((btwVarPos M i).val - 1) / 2 = i.val := by dsimp [btwVarPos]; omega
  have hdiv : (⟨((btwVarPos M i).val - 1) / 2, by omega⟩ : Fin N) = i :=
    Fin.ext (by dsimp; exact hdiv_nat)
  have hmod : ((btwVarPos M i).val - 1) % 2 = 0 := by dsimp [btwVarPos]; omega
  change (if (if decide (((btwVarPos M i).val - 1) % 2 = 0) then
      σ ⟨((btwVarPos M i).val - 1) / 2, _⟩ else !(σ ⟨((btwVarPos M i).val - 1) / 2, _⟩))
    then ((btwVarPos M i).val - 1) / 2
    else N + 4 * M + 1 + ((btwVarPos M i).val - 1) / 2) = _
  simp only [hdiv, hdiv_nat, hmod, decide_true, ↓reduceIte]

private theorem btwForwardRank_varNeg {N M : Nat} (G : Fin M → Clause3 N) (σ : Fin N → Bool)
    (i : Fin N) :
    btwForwardRank G σ (btwVarNeg M i) = if !(σ i) then i.val else (N + 4 * M) + 1 + i.val := by
  have hi := i.isLt
  have hn0 : ¬ ((btwVarNeg M i).val = 0) := by dsimp [btwVarNeg]; omega
  have hn1 : (btwVarNeg M i).val ≤ 2 * N := by dsimp [btwVarNeg]; omega
  dsimp only [btwForwardRank]
  rw [dif_neg hn0, dif_pos hn1]
  have hdiv_nat : ((btwVarNeg M i).val - 1) / 2 = i.val := by dsimp [btwVarNeg]; omega
  have hdiv : (⟨((btwVarNeg M i).val - 1) / 2, by omega⟩ : Fin N) = i :=
    Fin.ext (by dsimp; exact hdiv_nat)
  have hmod : ¬ (((btwVarNeg M i).val - 1) % 2 = 0) := by dsimp [btwVarNeg]; omega
  change (if (if decide (((btwVarNeg M i).val - 1) % 2 = 0) then
      σ ⟨((btwVarNeg M i).val - 1) / 2, _⟩ else !(σ ⟨((btwVarNeg M i).val - 1) / 2, _⟩))
    then ((btwVarNeg M i).val - 1) / 2
    else N + 4 * M + 1 + ((btwVarNeg M i).val - 1) / 2) = _
  simp only [hdiv, hdiv_nat, hmod, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem btwForwardRank_oppPole {N M : Nat} (G : Fin M → Clause3 N) (σ : Fin N → Bool)
    (l : Lit N) :
    btwForwardRank G σ (btwOppPole M l) =
      if !(evalLit σ l) then l.var.val else (N + 4 * M) + 1 + l.var.val := by
  rcases l with ⟨i, pos⟩
  cases pos
  · dsimp only [btwOppPole, evalLit]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_not]
    exact btwForwardRank_varPos G σ i
  · dsimp only [btwOppPole, evalLit]
    simp only [↓reduceIte]
    exact btwForwardRank_varNeg G σ i

private theorem btwForwardRank_clauseElem {N M : Nat} (G : Fin M → Clause3 N) (σ : Fin N → Bool)
    (j : Fin M) (r : Nat) (hr : r < 4) :
    btwForwardRank G σ ⟨1 + 2 * N + 4 * j.val + r, by have := j.isLt; omega⟩ =
      (if (clauseElemSlot (evalLit σ (G j).l₁) (evalLit σ (G j).l₂) (evalLit σ (G j).l₃) r).1 then
        N + 4 * j.val + (clauseElemSlot (evalLit σ (G j).l₁) (evalLit σ (G j).l₂) (evalLit σ (G j).l₃) r).2
       else
        (N + 4 * M) + 1 + (N + 4 * j.val +
          (clauseElemSlot (evalLit σ (G j).l₁) (evalLit σ (G j).l₂) (evalLit σ (G j).l₃) r).2)) := by
  have hj := j.isLt
  let x : Fin (1 + 2 * N + 4 * M) := ⟨1 + 2 * N + 4 * j.val + r, by omega⟩
  change btwForwardRank G σ x = _
  have hn0 : ¬ (x.val = 0) := by dsimp [x]; omega
  have hn1 : ¬ (x.val ≤ 2 * N) := by dsimp [x]; omega
  dsimp only [btwForwardRank]
  rw [dif_neg hn0, dif_neg hn1]
  have hdiv_nat : (x.val - (1 + 2 * N)) / 4 = j.val := by dsimp [x]; omega
  have hdiv : (⟨(x.val - (1 + 2 * N)) / 4, by dsimp [x]; omega⟩ : Fin M) = j :=
    Fin.ext (by dsimp; exact hdiv_nat)
  have hmod : (x.val - (1 + 2 * N)) % 4 = r := by dsimp [x]; omega
  simp only [hdiv, hdiv_nat, hmod]

/-- **Stage 3 Exactness (`nae3Sat_iff_betweenness_toBetweenness`)**:
An `NAE-3SAT` instance `G` is satisfiable iff `toBetweenness G` is a satisfiable Betweenness
instance. -/
theorem nae3Sat_iff_betweenness_toBetweenness {N M : Nat} (G : Fin M → Clause3 N) :
    NAE3SatIndexed G ↔ BetweennessSat (toBetweenness G) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨btwForwardRank G σ, btwForwardRank_inj G σ, fun t => ?_⟩
    have ht_lt := t.isLt
    dsimp only [toBetweenness]
    by_cases ht : t.val < N
    · rw [dif_pos ht]
      let i : Fin N := ⟨t.val, ht⟩
      dsimp only
      rw [btwForwardRank_varPos, btwForwardRank_center, btwForwardRank_varNeg]
      cases σ i <;> simp <;> omega
    · rw [dif_neg ht]
      let j : Fin M := ⟨(t.val - N) / 5, by omega⟩
      have hj_lt := j.isLt
      have hnae := hσ j
      dsimp only [evalNAE3] at hnae
      have hk_cases :
          (t.val - N) % 5 = 0 ∨ (t.val - N) % 5 = 1 ∨ (t.val - N) % 5 = 2 ∨
          (t.val - N) % 5 = 3 ∨ (t.val - N) % 5 = 4 := by
        omega
      have hocc0 := btwForwardRank_clauseElem G σ j 0 (by omega)
      have hocc1 := btwForwardRank_clauseElem G σ j 1 (by omega)
      have hocc2 := btwForwardRank_clauseElem G σ j 2 (by omega)
      have hhlp  := btwForwardRank_clauseElem G σ j 3 (by omega)
      rcases hk_cases with hk | hk | hk | hk | hk
      · rw [if_pos hk]
        dsimp only [btwOcc]
        rw [hocc0, btwForwardRank_center, btwForwardRank_oppPole]
        have := (G j).l₁.var.isLt
        cases hb1 : evalLit σ (G j).l₁ <;> cases hb2 : evalLit σ (G j).l₂ <;>
          cases hb3 : evalLit σ (G j).l₃ <;> rw [hb1, hb2, hb3] at hnae
        · cases hnae
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · cases hnae
      · rw [if_neg (by omega), if_pos hk]
        dsimp only [btwOcc]
        rw [hocc1, btwForwardRank_center, btwForwardRank_oppPole]
        have := (G j).l₂.var.isLt
        cases hb1 : evalLit σ (G j).l₁ <;> cases hb2 : evalLit σ (G j).l₂ <;>
          cases hb3 : evalLit σ (G j).l₃ <;> rw [hb1, hb2, hb3] at hnae
        · cases hnae
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · cases hnae
      · rw [if_neg (by omega), if_neg (by omega), if_pos hk]
        dsimp only [btwOcc]
        rw [hocc2, btwForwardRank_center, btwForwardRank_oppPole]
        have := (G j).l₃.var.isLt
        cases hb1 : evalLit σ (G j).l₁ <;> cases hb2 : evalLit σ (G j).l₂ <;>
          cases hb3 : evalLit σ (G j).l₃ <;> rw [hb1, hb2, hb3] at hnae
        · cases hnae
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · cases hnae
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk]
        dsimp only [btwOcc, btwHelper]
        rw [hocc0, hhlp, hocc1]
        cases hb1 : evalLit σ (G j).l₁ <;> cases hb2 : evalLit σ (G j).l₂ <;>
          cases hb3 : evalLit σ (G j).l₃ <;> rw [hb1, hb2, hb3] at hnae
        · cases hnae
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · cases hnae
      · rw [if_neg (show (t.val - N) % 5 ≠ 0 by rw [hk]; decide),
            if_neg (show (t.val - N) % 5 ≠ 1 by rw [hk]; decide),
            if_neg (show (t.val - N) % 5 ≠ 2 by rw [hk]; decide),
            if_neg (show (t.val - N) % 5 ≠ 3 by rw [hk]; decide)]
        dsimp only [btwOcc, btwHelper]
        rw [hocc2, btwForwardRank_center, hhlp]
        cases hb1 : evalLit σ (G j).l₁ <;> cases hb2 : evalLit σ (G j).l₂ <;>
          cases hb3 : evalLit σ (G j).l₃ <;> rw [hb1, hb2, hb3] at hnae
        · cases hnae
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · dsimp [clauseElemSlot]; omega
        · cases hnae
  · rintro ⟨rank, hinj, hbtw⟩
    let cRank := rank (btwCenter N M)
    let σ : Fin N → Bool := fun i => decide (rank (btwVarPos M i) < cRank)
    -- Helper: for any literal `l`, `rank (btwOppPole M l) < cRank ↔ evalLit σ l = false`
    have hopp_side : ∀ l : Lit N,
        (rank (btwOppPole M l) < cRank ↔ evalLit σ l = false) ∧
        (cRank < rank (btwOppPole M l) ↔ evalLit σ l = true) := by
      intro ⟨i, p⟩
      have hi_lt := i.isLt
      have hvar := hbtw ⟨i.val, by omega⟩
      dsimp only [toBetweenness] at hvar
      rw [dif_pos hi_lt] at hvar
      dsimp only at hvar
      have hi_eta : (⟨i.val, hi_lt⟩ : Fin N) = i := Fin.ext rfl
      simp only [hi_eta] at hvar
      have hpos_ne : rank (btwVarPos M i) ≠ cRank := fun heq => by
        have := congrArg Fin.val (hinj _ _ heq); dsimp [btwVarPos, btwCenter] at this; omega
      have hneg_ne : rank (btwVarNeg M i) ≠ cRank := fun heq => by
        have := congrArg Fin.val (hinj _ _ heq); dsimp [btwVarNeg, btwCenter] at this; omega
      dsimp only [btwOppPole, evalLit, σ]
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false', Bool.not_eq_true']
        by_cases hp : rank (btwVarPos M i) < cRank
        · simp [hp]
          dsimp only [cRank] at hvar hpos_ne hneg_ne hp ⊢
          rcases hvar with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
        · simp [hp]
          dsimp only [cRank] at hvar hpos_ne hneg_ne hp ⊢
          rcases hvar with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      · simp only [↓reduceIte]
        by_cases hp : rank (btwVarPos M i) < cRank
        · simp [hp]
          dsimp only [cRank] at hvar hpos_ne hneg_ne hp ⊢
          rcases hvar with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
        · simp [hp]
          dsimp only [cRank] at hvar hpos_ne hneg_ne hp ⊢
          rcases hvar with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    refine ⟨σ, fun j => ?_⟩
    have hj_lt := j.isLt
    -- Extract the 5 clause triples for `j`
    let mkT (k : Nat) (_ : k < 5) : Fin (N + 5 * M) := ⟨N + 5 * j.val + k, by omega⟩
    have hT_simp : ∀ (k : Nat) (hk : k < 5),
        ¬ ((mkT k hk).val < N) ∧
        (⟨((mkT k hk).val - N) / 5, by dsimp [mkT]; omega⟩ : Fin M) = j ∧
        ((mkT k hk).val - N) % 5 = k := by
      intro k hk
      refine ⟨by dsimp [mkT]; omega, Fin.ext (by dsimp [mkT]; omega), by dsimp [mkT]; omega⟩
    have ht0 := hbtw (mkT 0 (by omega))
    have ht1 := hbtw (mkT 1 (by omega))
    have ht2 := hbtw (mkT 2 (by omega))
    have ht3 := hbtw (mkT 3 (by omega))
    have ht4 := hbtw (mkT 4 (by omega))
    obtain ⟨hn0, hj0, hm0⟩ := hT_simp 0 (by omega)
    obtain ⟨hn1, hj1, hm1⟩ := hT_simp 1 (by omega)
    obtain ⟨hn2, hj2, hm2⟩ := hT_simp 2 (by omega)
    obtain ⟨hn3, hj3, hm3⟩ := hT_simp 3 (by omega)
    obtain ⟨hn4, hj4, hm4⟩ := hT_simp 4 (by omega)
    dsimp only [toBetweenness] at ht0 ht1 ht2 ht3 ht4
    rw [dif_neg hn0] at ht0; simp only [hj0, hm0, ↓reduceIte] at ht0
    rw [dif_neg hn1] at ht1; simp only [hj1, hm1, Nat.reduceEqDiff, ↓reduceIte] at ht1
    rw [dif_neg hn2] at ht2; simp only [hj2, hm2, Nat.reduceEqDiff, ↓reduceIte] at ht2
    rw [dif_neg hn3] at ht3; simp only [hj3, hm3, Nat.reduceEqDiff, ↓reduceIte] at ht3
    rw [dif_neg hn4] at ht4; simp only [hj4, hm4, Nat.reduceEqDiff, ↓reduceIte] at ht4
    have hl1 := hopp_side (G j).l₁
    have hl2 := hopp_side (G j).l₂
    have hl3 := hopp_side (G j).l₃
    dsimp only [evalNAE3]
    cases hb1 : evalLit σ (G j).l₁ <;> cases hb2 : evalLit σ (G j).l₂ <;>
      cases hb3 : evalLit σ (G j).l₃
    · -- All false `(false, false, false)`: impossible!
      rw [hb1] at hl1; rw [hb2] at hl2; rw [hb3] at hl3
      have ho1 : rank (btwOppPole M (G j).l₁) < cRank := hl1.1.mpr rfl
      have ho2 : rank (btwOppPole M (G j).l₂) < cRank := hl2.1.mpr rfl
      have ho3 : rank (btwOppPole M (G j).l₃) < cRank := hl3.1.mpr rfl
      -- Then `occ0, occ1, occ2 > cRank`, so `helper > cRank` (by `ht3`), contradicting `ht4`!
      exfalso; dsimp only [cRank] at ho1 ho2 ho3
      rcases ht0 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht3 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht4 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · -- All true `(true, true, true)`: impossible!
      rw [hb1] at hl1; rw [hb2] at hl2; rw [hb3] at hl3
      have ho1 : cRank < rank (btwOppPole M (G j).l₁) := hl1.2.mpr rfl
      have ho2 : cRank < rank (btwOppPole M (G j).l₂) := hl2.2.mpr rfl
      have ho3 : cRank < rank (btwOppPole M (G j).l₃) := hl3.2.mpr rfl
      exfalso; dsimp only [cRank] at ho1 ho2 ho3
      rcases ht0 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht3 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases ht4 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-! ## Section 4: Tree Ultrametric LCA Algebra and `Betweenness ↔ 2-State TCG` -/

/-- Maximum `d ≤ D` satisfying `p d = true` (assuming `p 0 = true`). -/
def maxTrueUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d + 1 => if p (d + 1) then d + 1 else maxTrueUpTo p d

private theorem maxTrueUpTo_le (p : Nat → Bool) : ∀ D : Nat, maxTrueUpTo p D ≤ D
  | 0 => Nat.le_refl 0
  | d + 1 => by
    unfold maxTrueUpTo
    have ih := maxTrueUpTo_le p d
    split <;> omega

private theorem maxTrueUpTo_true {p : Nat → Bool} (h0 : p 0 = true) :
    ∀ D : Nat, p (maxTrueUpTo p D) = true
  | 0 => h0
  | d + 1 => by
    unfold maxTrueUpTo
    by_cases hd : p (d + 1) = true
    · simp [hd]
    · simp [hd, maxTrueUpTo_true h0 d]

private theorem le_maxTrueUpTo (p : Nat → Bool) :
    ∀ {d D : Nat}, d ≤ D → p d = true → d ≤ maxTrueUpTo p D
  | d, 0, hd, _ => by
    have : d = 0 := by omega
    subst this; exact Nat.le_refl 0
  | d, D + 1, hd, hpd => by
    unfold maxTrueUpTo
    by_cases hD1 : p (D + 1) = true
    · simp [hD1]; omega
    · simp only [hD1, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : d = D + 1
      · subst heq; rw [hpd] at hD1; exact absurd rfl hD1
      · exact le_maxTrueUpTo p (by omega) hpd

/-- Decidable check whether `x` and `y` share an ancestor at depth `d`. -/
def commonAncAt {m : Nat} (t : FinRootedTree m) (x y : Fin m) (d : Nat) : Bool :=
  decide (d ≤ t.depth x ∧ d ≤ t.depth y ∧
    iterParent t (t.depth x - d) x = iterParent t (t.depth y - d) y)

private theorem commonAncAt_zero {m : Nat} (t : FinRootedTree m) (x y : Fin m) :
    commonAncAt t x y 0 = true := by
  dsimp only [commonAncAt]
  apply decide_eq_true
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  have hx := (anc_root t x).2
  have hy := (anc_root t y).2
  rw [t.depth_root] at hx hy
  exact hx.trans hy.symm

private theorem commonAncAt_iff_exists_anc {m : Nat} (t : FinRootedTree m) (x y : Fin m) (d : Nat) :
    commonAncAt t x y d = true ↔ ∃ a : Fin m, t.depth a = d ∧ anc t a x ∧ anc t a y := by
  dsimp only [commonAncAt]
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hdx, hdy, heq⟩
    let a := iterParent t (t.depth x - d) x
    have hda : t.depth a = d := by
      dsimp only [a]; rw [depth_iterParent]; omega
    refine ⟨a, hda, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · rw [hda]
    · rw [hda, ← heq]
  · rintro ⟨a, hda, ⟨hax1, hax2⟩, ⟨hay1, hay2⟩⟩
    subst hda
    exact ⟨hax1, hay1, hax2.trans hay2.symm⟩

/-- Lowest-common-ancestor depth `lcaDepth t x y` in `FinRootedTree m`. -/
def lcaDepth {m : Nat} (t : FinRootedTree m) (x y : Fin m) : Nat :=
  maxTrueUpTo (commonAncAt t x y) (min (t.depth x) (t.depth y))

theorem lcaDepth_spec {m : Nat} (t : FinRootedTree m) (x y : Fin m) :
    ∃ a : Fin m, t.depth a = lcaDepth t x y ∧ anc t a x ∧ anc t a y := by
  have ht := maxTrueUpTo_true (commonAncAt_zero t x y) (min (t.depth x) (t.depth y))
  exact (commonAncAt_iff_exists_anc t x y (lcaDepth t x y)).mp ht

theorem depth_le_lcaDepth_of_anc {m : Nat} (t : FinRootedTree m) {a x y : Fin m}
    (hax : anc t a x) (hay : anc t a y) : t.depth a ≤ lcaDepth t x y := by
  have hd : t.depth a ≤ min (t.depth x) (t.depth y) := by
    have := hax.1; have := hay.1; omega
  have hc : commonAncAt t x y (t.depth a) = true :=
    (commonAncAt_iff_exists_anc t x y (t.depth a)).mpr ⟨a, rfl, hax, hay⟩
  exact le_maxTrueUpTo (commonAncAt t x y) hd hc

theorem lcaDepth_le_left {m : Nat} (t : FinRootedTree m) (x y : Fin m) :
    lcaDepth t x y ≤ t.depth x := by
  have h := maxTrueUpTo_le (commonAncAt t x y) (min (t.depth x) (t.depth y))
  dsimp only [lcaDepth]
  omega

theorem lcaDepth_le_right {m : Nat} (t : FinRootedTree m) (x y : Fin m) :
    lcaDepth t x y ≤ t.depth y := by
  have h := maxTrueUpTo_le (commonAncAt t x y) (min (t.depth x) (t.depth y))
  dsimp only [lcaDepth]
  omega

theorem lcaDepth_symm {m : Nat} (t : FinRootedTree m) (x y : Fin m) :
    lcaDepth t x y = lcaDepth t y x := by
  obtain ⟨a, hda, hax, hay⟩ := lcaDepth_spec t x y
  obtain ⟨b, hdb, hby, hbx⟩ := lcaDepth_spec t y x
  have h1 : lcaDepth t x y ≤ lcaDepth t y x := hda ▸ depth_le_lcaDepth_of_anc t hay hax
  have h2 : lcaDepth t y x ≤ lcaDepth t x y := hdb ▸ depth_le_lcaDepth_of_anc t hbx hby
  omega

theorem lcaDepth_self {m : Nat} (t : FinRootedTree m) (x : Fin m) :
    lcaDepth t x x = t.depth x := by
  have h1 := lcaDepth_le_left t x x
  have h2 := depth_le_lcaDepth_of_anc t (anc_refl t x) (anc_refl t x)
  omega

/-- **Tree LCA Ultrametric Inequality (`lcaDepth_ultrametric`)**:
`min(lcaDepth(x, y), lcaDepth(y, z)) ≤ lcaDepth(x, z)`. -/
theorem lcaDepth_ultrametric {m : Nat} (t : FinRootedTree m) (x y z : Fin m) :
    min (lcaDepth t x y) (lcaDepth t y z) ≤ lcaDepth t x z := by
  obtain ⟨a, hda, hax, hay⟩ := lcaDepth_spec t x y
  obtain ⟨c, hdc, hcy, hcz⟩ := lcaDepth_spec t y z
  by_cases hle : t.depth a ≤ t.depth c
  · have hac : anc t a c := anc_along t hay hcy hle
    have haz : anc t a z := anc_trans t hac hcz
    have h := depth_le_lcaDepth_of_anc t hax haz
    omega
  · have hca : anc t c a := anc_along t hcy hay (by omega)
    have hcx : anc t c x := anc_trans t hca hax
    have h := depth_le_lcaDepth_of_anc t hcx hcz
    omega

private theorem disjoint_subtrees_lcaDepth_lt_aux {m : Nat} (t : FinRootedTree m)
    {P₁ P₂ : Fin m → Prop} {r₁ r₂ a b c e : Fin m}
    (hr₁ : Root t P₁ r₁) (hr₂ : Root t P₂ r₂)
    (hdisj : ∀ x : Fin m, ¬ (P₁ x ∧ P₂ x))
    (ha : P₁ a) (hb : P₁ b) (hc : P₂ c) (he : P₂ e)
    (hd : t.depth r₁ ≤ t.depth r₂) :
    lcaDepth t a c + lcaDepth t b e < lcaDepth t a b + lcaDepth t c e := by
  obtain ⟨w₁, hdw₁, hw₁a, hw₁c⟩ := lcaDepth_spec t a c
  obtain ⟨w₂, hdw₂, hw₂b, hw₂e⟩ := lcaDepth_spec t b e
  have hr₂c : anc t r₂ c := hr₂.above hc
  have hr₂e : anc t r₂ e := hr₂.above he
  have hr₁a : anc t r₁ a := hr₁.above ha
  have hr₁b : anc t r₁ b := hr₁.above hb
  have hlt1 : t.depth w₁ < t.depth r₂ := by
    apply Classical.byContradiction; intro hge
    have hr₂w₁ : anc t r₂ w₁ := anc_along t hr₂c hw₁c (by omega)
    have hr₁w₁ : anc t r₁ w₁ := anc_along t hr₁a hw₁a (by omega)
    exact hdisj w₁ ⟨hr₁.path ha hr₁w₁ hw₁a, hr₂.path hc hr₂w₁ hw₁c⟩
  have hlt2 : t.depth w₂ < t.depth r₂ := by
    apply Classical.byContradiction; intro hge
    have hr₂w₂ : anc t r₂ w₂ := anc_along t hr₂e hw₂e (by omega)
    have hr₁w₂ : anc t r₁ w₂ := anc_along t hr₁b hw₂b (by omega)
    exact hdisj w₂ ⟨hr₁.path hb hr₁w₂ hw₂b, hr₂.path he hr₂w₂ hw₂e⟩
  have hw₁r₂ : anc t w₁ r₂ := anc_along t hw₁c hr₂c (by omega)
  have hw₂r₂ : anc t w₂ r₂ := anc_along t hw₂e hr₂e (by omega)
  have hr₂_le_ce : t.depth r₂ ≤ lcaDepth t c e := depth_le_lcaDepth_of_anc t hr₂c hr₂e
  by_cases hw : t.depth w₁ ≤ t.depth w₂
  · have hw₁w₂ : anc t w₁ w₂ := anc_along t hw₁r₂ hw₂r₂ hw
    have hw₁b : anc t w₁ b := anc_trans t hw₁w₂ hw₂b
    have hw₁_le_ab : t.depth w₁ ≤ lcaDepth t a b := depth_le_lcaDepth_of_anc t hw₁a hw₁b
    omega
  · have hw₂w₁ : anc t w₂ w₁ := anc_along t hw₂r₂ hw₁r₂ (by omega)
    have hw₂a : anc t w₂ a := anc_trans t hw₂w₁ hw₁a
    have hw₂_le_ab : t.depth w₂ ≤ lcaDepth t a b := depth_le_lcaDepth_of_anc t hw₂a hw₂b
    omega

/-- **Disjoint-Subtree Quartet Strict Inequality (`disjoint_subtrees_lcaDepth_lt`)**:
If rooted subtrees `P₁` and `P₂` are disjoint in `t`, with `a, b ∈ P₁` and `c, e ∈ P₂`, then
`lcaDepth t a c + lcaDepth t b e < lcaDepth t a b + lcaDepth t c e`. -/
theorem disjoint_subtrees_lcaDepth_lt {m : Nat} (t : FinRootedTree m)
    {P₁ P₂ : Fin m → Prop} {r₁ r₂ a b c e : Fin m}
    (hr₁ : Root t P₁ r₁) (hr₂ : Root t P₂ r₂)
    (hdisj : ∀ x : Fin m, ¬ (P₁ x ∧ P₂ x))
    (ha : P₁ a) (hb : P₁ b) (hc : P₂ c) (he : P₂ e) :
    lcaDepth t a c + lcaDepth t b e < lcaDepth t a b + lcaDepth t c e := by
  by_cases hd : t.depth r₁ ≤ t.depth r₂
  · exact disjoint_subtrees_lcaDepth_lt_aux t hr₁ hr₂ hdisj ha hb hc he hd
  · have hsym := disjoint_subtrees_lcaDepth_lt_aux t hr₂ hr₁
      (fun x ⟨h2, h1⟩ => hdisj x ⟨h1, h2⟩) hc he ha hb (by omega)
    rw [lcaDepth_symm t c a, lcaDepth_symm t e b] at hsym
    omega

/-- Algebraic re-rooted LCA depth `dL t bL x y`: the LCA depth of `x` and `y` when the unrooted
underlying tree of `t` is re-rooted at `bL`. -/
def dL {m : Nat} (t : FinRootedTree m) (bL x y : Fin m) : Nat :=
  t.depth bL + lcaDepth t x y - lcaDepth t bL x - lcaDepth t bL y

private theorem lcaDepth_three_point {m : Nat} (t : FinRootedTree m) (x y z : Fin m) :
    min (lcaDepth t x y) (lcaDepth t y z) ≤ lcaDepth t x z ∧
    min (lcaDepth t y z) (lcaDepth t x z) ≤ lcaDepth t x y ∧
    min (lcaDepth t x z) (lcaDepth t x y) ≤ lcaDepth t y z := by
  refine ⟨lcaDepth_ultrametric t x y z, ?_, ?_⟩
  · have h := lcaDepth_ultrametric t y z x
    rwa [lcaDepth_symm t z x, lcaDepth_symm t y x] at h
  · have h := lcaDepth_ultrametric t z x y
    rwa [lcaDepth_symm t z x, lcaDepth_symm t z y] at h

private theorem dL_exact_sum {m : Nat} (t : FinRootedTree m) (bL x y : Fin m) :
    lcaDepth t bL x + lcaDepth t bL y ≤ t.depth bL + lcaDepth t x y := by
  have ⟨_, _, hu⟩ := lcaDepth_three_point t bL y x
  rw [lcaDepth_symm t y x] at hu
  have hbL_x := lcaDepth_le_left t bL x
  have hbL_y := lcaDepth_le_left t bL y
  omega

theorem dL_at_left {m : Nat} (t : FinRootedTree m) (bL x : Fin m) :
    dL t bL bL x = 0 := by
  dsimp only [dL]
  rw [lcaDepth_self]
  omega

theorem dL_symm {m : Nat} (t : FinRootedTree m) (bL x y : Fin m) :
    dL t bL x y = dL t bL y x := by
  dsimp only [dL]
  rw [lcaDepth_symm t x y]
  omega

/-- **Re-Rooted LCA Ultrametric Inequality (`dL_ultrametric`)**:
`min(dL(bL, x, y), dL(bL, y, z)) ≤ dL(bL, x, z)`. -/
theorem dL_ultrametric {m : Nat} (t : FinRootedTree m) (bL x y z : Fin m) :
    min (dL t bL x y) (dL t bL y z) ≤ dL t bL x z := by
  have hs_xy := dL_exact_sum t bL x y
  have hs_yz := dL_exact_sum t bL y z
  have hs_xz := dL_exact_sum t bL x z
  have ⟨t_xyz1, t_xyz2, t_xyz3⟩ := lcaDepth_three_point t x y z
  have ⟨t_lxy1, t_lxy2, t_lxy3⟩ := lcaDepth_three_point t bL x y
  have ⟨t_lyz1, t_lyz2, t_lyz3⟩ := lcaDepth_three_point t bL y z
  have ⟨t_lxz1, t_lxz2, t_lxz3⟩ := lcaDepth_three_point t bL x z
  unfold dL
  omega

private theorem dL_eq_of_lt {m : Nat} (t : FinRootedTree m) (bL x y z : Fin m)
    (hlt : dL t bL x z < dL t bL y z) : dL t bL x y = dL t bL x z := by
  have h1 := dL_ultrametric t bL x z y
  have h2 := dL_ultrametric t bL x y z
  rw [dL_symm t bL z y] at h1
  omega

/-- Re-rooting at `bL` preserves strict quartet inequalities! -/
theorem dL_quartet_lt {m : Nat} (t : FinRootedTree m) (bL a b c e : Fin m)
    (hlt : lcaDepth t a c + lcaDepth t b e < lcaDepth t a b + lcaDepth t c e) :
    dL t bL a c + dL t bL b e < dL t bL a b + dL t bL c e := by
  have h1 := dL_exact_sum t bL a c
  have h2 := dL_exact_sum t bL b e
  have h3 := dL_exact_sum t bL a b
  have h4 := dL_exact_sum t bL c e
  unfold dL
  omega

/-- **Core 4-Quartet Betweenness Extraction Lemma (`dL_four_quartets_between`)**:
Suppose `bL, bR, ba, bb, bc, bz1, bz2` satisfy the 4 re-rooted quartet inequalities:
1. `(bL, ba | bR, bz1)`: `dL(bL, bR) + dL(ba, bz1) < dL(bL, ba) + dL(bR, bz1)`
2. `(bL, bc | bR, bz2)`: `dL(bL, bR) + dL(bc, bz2) < dL(bL, bc) + dL(bR, bz2)`
3. `(ba, bz1 | bb, bz2)`: `dL(ba, bb) + dL(bz1, bz2) < dL(ba, bz1) + dL(bb, bz2)`
4. `(bb, bz1 | bc, bz2)`: `dL(bb, bc) + dL(bz1, bz2) < dL(bb, bz1) + dL(bc, bz2)`
Then `s_b := dL(bb, bR)` lies **strictly** between `s_a := dL(ba, bR)` and `s_c := dL(bc, bR)`. -/
theorem dL_four_quartets_between {m : Nat} (t : FinRootedTree m)
    (bL bR ba bb bc bz1 bz2 : Fin m)
    (hq0 : dL t bL bL bR + dL t bL ba bz1 < dL t bL bL ba + dL t bL bR bz1)
    (hq1 : dL t bL bL bR + dL t bL bc bz2 < dL t bL bL bc + dL t bL bR bz2)
    (hq2 : dL t bL ba bb + dL t bL bz1 bz2 < dL t bL ba bz1 + dL t bL bb bz2)
    (hq3 : dL t bL bb bc + dL t bL bz1 bz2 < dL t bL bb bz1 + dL t bL bc bz2) :
    (dL t bL ba bR < dL t bL bb bR ∧ dL t bL bb bR < dL t bL bc bR) ∨
    (dL t bL bc bR < dL t bL bb bR ∧ dL t bL bb bR < dL t bL ba bR) := by
  rw [dL_at_left, dL_at_left] at hq0 hq1
  rw [dL_symm t bL bR bz1] at hq0
  rw [dL_symm t bL bR bz2] at hq1
  -- Step 1: `dL(ba, bR) < dL(bz1, bR)` and `dL(ba, bz1) = dL(ba, bR)`.
  have hsa_lt_z1 : dL t bL ba bR < dL t bL bz1 bR := by
    have := dL_ultrametric t bL ba bR bz1
    rw [dL_symm t bL bR bz1] at this
    omega
  have hba_z1 : dL t bL ba bz1 = dL t bL ba bR := dL_eq_of_lt t bL ba bz1 bR hsa_lt_z1
  -- Step 2: `dL(bc, bR) < dL(bz2, bR)` and `dL(bc, bz2) = dL(bc, bR)`.
  have hsc_lt_z2 : dL t bL bc bR < dL t bL bz2 bR := by
    have := dL_ultrametric t bL bc bR bz2
    rw [dL_symm t bL bR bz2] at this
    omega
  have hbc_z2 : dL t bL bc bz2 = dL t bL bc bR := dL_eq_of_lt t bL bc bz2 bR hsc_lt_z2
  rw [hba_z1] at hq2
  rw [hbc_z2] at hq3
  -- Step 3: Rule out `dL(bb, bR) ≤ dL(ba, bR) ∧ dL(bb, bR) ≤ dL(bc, bR)`.
  have hnot_min : ¬ (dL t bL bb bR ≤ dL t bL ba bR ∧ dL t bL bb bR ≤ dL t bL bc bR) := by
    rintro ⟨hba, hbc⟩
    have hbb_z1 : dL t bL bb bz1 = dL t bL bb bR :=
      dL_eq_of_lt t bL bb bz1 bR (Nat.lt_of_le_of_lt hba hsa_lt_z1)
    have hbb_z2 : dL t bL bb bz2 = dL t bL bb bR :=
      dL_eq_of_lt t bL bb bz2 bR (Nat.lt_of_le_of_lt hbc hsc_lt_z2)
    have hu_ab : min (dL t bL ba bR) (dL t bL bb bR) ≤ dL t bL ba bb := by
      have := dL_ultrametric t bL ba bR bb
      rwa [dL_symm t bL bR bb] at this
    have hu_bc : min (dL t bL bb bR) (dL t bL bc bR) ≤ dL t bL bb bc := by
      have := dL_ultrametric t bL bb bR bc
      rwa [dL_symm t bL bR bc] at this
    have hu_z12 : min (dL t bL bz1 bR) (dL t bL bz2 bR) ≤ dL t bL bz1 bz2 := by
      have := dL_ultrametric t bL bz1 bR bz2
      rwa [dL_symm t bL bR bz2] at this
    omega
  -- Step 4: Rule out `dL(ba, bR) ≤ dL(bb, bR) ∧ dL(bc, bR) ≤ dL(bb, bR)`.
  have hnot_max : ¬ (dL t bL ba bR ≤ dL t bL bb bR ∧ dL t bL bc bR ≤ dL t bL bb bR) := by
    rintro ⟨hab, hcb⟩
    have hu_ab : min (dL t bL ba bR) (dL t bL bb bR) ≤ dL t bL ba bb := by
      have := dL_ultrametric t bL ba bR bb
      rwa [dL_symm t bL bR bb] at this
    have hu_bc : min (dL t bL bb bR) (dL t bL bc bR) ≤ dL t bL bb bc := by
      have := dL_ultrametric t bL bb bR bc
      rwa [dL_symm t bL bR bc] at this
    have hu_bz : min (dL t bL bb bz1) (dL t bL bb bz2) ≤ dL t bL bz1 bz2 := by
      have := dL_ultrametric t bL bz1 bb bz2
      rwa [dL_symm t bL bz1 bb] at this
    omega
  omega

/-- Taxon universe for the 2-State Partition-Intersection TCG reduction from Betweenness. -/
inductive Taxon (k m : Nat) where
  | tL : Taxon k m
  | tR : Taxon k m
  | tElem : Fin k → Taxon k m
  | tZ1 : Fin m → Taxon k m
  | tZ2 : Fin m → Taxon k m
  deriving DecidableEq

/-- Decode vertex `u : Fin (8 * m)` into `(tripleIdx : Fin m, quartetKind : Fin 4, side : Bool)`. -/
def tcgTriple {m : Nat} (u : Fin (8 * m)) : Fin m := ⟨u.val / 8, by omega⟩
def tcgKind {m : Nat} (u : Fin (8 * m)) : Fin 4 := ⟨(u.val % 8) / 2, by omega⟩
def tcgSide {m : Nat} (u : Fin (8 * m)) : Bool := decide (u.val % 2 = 1)

/-- Color of vertex `u : Fin (8 * m)`: quartet index `u.val / 2 : Fin (4 * m)`. -/
def tcgCol {m : Nat} (u : Fin (8 * m)) : Fin (4 * m) := ⟨u.val / 2, by omega⟩

/-- Construct vertex `(t, r, side)` in `Fin (8 * m)`. -/
def mkTCGVert {m : Nat} (t : Fin m) (r : Fin 4) (side : Bool) : Fin (8 * m) :=
  ⟨8 * t.val + 2 * r.val + (if side then 1 else 0), by
    have := t.isLt; have := r.isLt; cases side <;> dsimp <;> omega⟩

private theorem mkTCGVert_triple {m : Nat} (t : Fin m) (r : Fin 4) (s : Bool) :
    tcgTriple (mkTCGVert t r s) = t := by
  apply Fin.ext; dsimp [tcgTriple, mkTCGVert]; cases s <;> simp <;> omega

private theorem mkTCGVert_kind {m : Nat} (t : Fin m) (r : Fin 4) (s : Bool) :
    tcgKind (mkTCGVert t r s) = r := by
  apply Fin.ext; dsimp [tcgKind, mkTCGVert]; cases s <;> simp <;> omega

private theorem mkTCGVert_side {m : Nat} (t : Fin m) (r : Fin 4) (s : Bool) :
    tcgSide (mkTCGVert t r s) = s := by
  dsimp [tcgSide, mkTCGVert]; cases s <;> simp <;> omega

/-- The two taxa assigned to vertex `(t, r, side)` of the 2-state quartet system:
- `r = 0`: `(tL, tElem a_t | tR, tZ1 t)`
- `r = 1`: `(tL, tElem c_t | tR, tZ2 t)`
- `r = 2`: `(tElem a_t, tZ1 t | tElem b_t, tZ2 t)`
- `r = 3`: `(tElem b_t, tZ1 t | tElem c_t, tZ2 t)`. -/
def quartetPair {k m : Nat} (T : Fin m → Triple k) (t : Fin m) (r : Fin 4) (side : Bool) :
    Taxon k m × Taxon k m :=
  let tr := T t
  if r.val = 0 then
    if !side then (.tL, .tElem tr.a) else (.tR, .tZ1 t)
  else if r.val = 1 then
    if !side then (.tL, .tElem tr.c) else (.tR, .tZ2 t)
  else if r.val = 2 then
    if !side then (.tElem tr.a, .tZ1 t) else (.tElem tr.b, .tZ2 t)
  else
    if !side then (.tElem tr.b, .tZ1 t) else (.tElem tr.c, .tZ2 t)

def tcgPair {k m : Nat} (T : Fin m → Triple k) (u : Fin (8 * m)) : Taxon k m × Taxon k m :=
  quartetPair T (tcgTriple u) (tcgKind u) (tcgSide u)

def hasTaxon {k m : Nat} (T : Fin m → Triple k) (X : Taxon k m) (u : Fin (8 * m)) : Bool :=
  let p := tcgPair T u
  decide (X = p.1 ∨ X = p.2)

/-- Partition-intersection graph `tcgAdj T` on `Fin (8 * m)`: two distinct vertices are adjacent
iff their 2-taxon subsets intersect. -/
def tcgAdj {k m : Nat} (T : Fin m → Triple k) (u v : Fin (8 * m)) : Bool :=
  let pu := tcgPair T u
  let pv := tcgPair T v
  decide (u ≠ v ∧ (pu.1 = pv.1 ∨ pu.1 = pv.2 ∨ pu.2 = pv.1 ∨ pu.2 = pv.2))

/-- Allowed non-monochromatic supergraph `sameColorComp col`: `u` and `v` have distinct colors. -/
def nonMonoGraph {n c : Nat} (col : Fin n → Fin c) (u v : Fin n) : Bool :=
  decide (col u ≠ col v)

theorem tcgAdj_irrefl {k m : Nat} (T : Fin m → Triple k) (u : Fin (8 * m)) :
    tcgAdj T u u = false := by
  simp [tcgAdj]

theorem tcgAdj_symm {k m : Nat} (T : Fin m → Triple k) (u v : Fin (8 * m)) :
    tcgAdj T u v = tcgAdj T v u := by
  dsimp only [tcgAdj]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ne_eq, not_false_eq_true, true_and]
    by_cases h :
        (tcgPair T u).1 = (tcgPair T v).1 ∨ (tcgPair T u).1 = (tcgPair T v).2 ∨
        (tcgPair T u).2 = (tcgPair T v).1 ∨ (tcgPair T u).2 = (tcgPair T v).2
    · rw [decide_eq_true h]
      apply Eq.symm; apply decide_eq_true
      rcases h with h1 | h2 | h3 | h4
      · exact .inl h1.symm
      · exact .inr (.inr (.inl h2.symm))
      · exact .inr (.inl h3.symm)
      · exact .inr (.inr (.inr h4.symm))
    · rw [decide_eq_false h]
      apply Eq.symm; apply decide_eq_false
      rintro (h1 | h2 | h3 | h4)
      · exact h (.inl h1.symm)
      · exact h (.inr (.inr (.inl h2.symm)))
      · exact h (.inr (.inl h3.symm))
      · exact h (.inr (.inr (.inr h4.symm)))

private theorem tcgAdj_of_hasTaxon {k m : Nat} (T : Fin m → Triple k)
    {X : Taxon k m} {u v : Fin (8 * m)} (hne : u ≠ v)
    (hu : hasTaxon T X u = true) (hv : hasTaxon T X v = true) :
    tcgAdj T u v = true := by
  dsimp only [hasTaxon] at hu hv
  rw [decide_eq_true_iff] at hu hv
  dsimp only [tcgAdj]
  apply decide_eq_true
  refine ⟨hne, ?_⟩
  rcases hu with rfl | rfl <;> rcases hv with h1 | h2
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h2))

/-- `tcgAdj T` is properly colored by `tcgCol`: two vertices of the same color `q` represent
disjoint sides `{A, B}` and `{C, E}` of the same quartet (`since a, b, c` are pairwise distinct). -/
theorem tcgAdj_properly_colored {k m : Nat} (T : Fin m → Triple k) {u v : Fin (8 * m)}
    (hadj : tcgAdj T u v = true) : nonMonoGraph tcgCol u v = true := by
  dsimp only [nonMonoGraph]
  apply decide_eq_true
  intro hcol
  have hcol_val : u.val / 2 = v.val / 2 := congrArg Fin.val hcol
  dsimp only [tcgAdj] at hadj
  rw [decide_eq_true_iff] at hadj
  obtain ⟨hne, hshare⟩ := hadj
  have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
  have ht_eq : tcgTriple u = tcgTriple v := by
    apply Fin.ext; dsimp [tcgTriple]; omega
  have hk_eq : tcgKind u = tcgKind v := by
    apply Fin.ext; dsimp [tcgKind]; omega
  have hs_ne : tcgSide u ≠ tcgSide v := by
    dsimp [tcgSide]
    by_cases hu : u.val % 2 = 1 <;> by_cases hv : v.val % 2 = 1 <;> simp [hu, hv] <;> omega
  dsimp only [tcgPair] at hshare
  rw [← ht_eq, ← hk_eq] at hshare
  have hr_cases :
      (tcgKind u).val = 0 ∨ (tcgKind u).val = 1 ∨ (tcgKind u).val = 2 ∨ (tcgKind u).val = 3 := by
    have := (tcgKind u).isLt; omega
  have hab := (T (tcgTriple u)).hab
  have hbc := (T (tcgTriple u)).hbc
  rcases hr_cases with hr | hr | hr | hr <;>
    cases hsu : tcgSide u <;> cases hsv : tcgSide v
  all_goals
    try (rw [hsu, hsv] at hs_ne; exact hs_ne rfl)
  all_goals
    dsimp only [quartetPair] at hshare
    rw [hsu, hsv] at hshare
    simp only [hr, Nat.reduceEqDiff, ↓reduceIte, Bool.not_true, Bool.not_false] at hshare
    rcases hshare with h | h | h | h <;> simp [hab, hab.symm, hbc, hbc.symm] at h

/-- Maximum of a `List Nat`. -/
def listMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listMax as)

private theorem mem_le_listMax : ∀ {x : Nat} {l : List Nat}, x ∈ l → x ≤ listMax l
  | _, [], h => nomatch h
  | x, a :: as, h => by
    simp only [listMax]
    rcases List.mem_cons.mp h with rfl | has
    · omega
    · have ih := mem_le_listMax has
      omega

/-- Integer coordinate of each taxon in the 1D interval realization of a satisfiable Betweenness
instance. -/
private def tcgTaxPos {k m : Nat} (T : Fin m → Triple k) (rank : Fin k → Nat) (maxR : Nat) :
    Taxon k m → Nat
  | .tL => 0
  | .tR => 4 * (maxR + 2)
  | .tElem x => 4 * (rank x + 1)
  | .tZ1 t => 4 * (rank (T t).a + 1) + 2
  | .tZ2 t => 4 * (rank (T t).c + 1) + 2

/-- **Stage 4 Forward (`betweenness_imp_tcg`)**:
Every satisfiable Betweenness instance `T` induces a PEO chordal completion `D` sandwiched
between `tcgAdj T` and `nonMonoGraph tcgCol` (constructed explicitly as an integer interval
intersection graph sorted by right endpoint!). -/
theorem betweenness_imp_tcg {k m : Nat} (T : Fin m → Triple k)
    (hbtw : BetweennessSat T) :
    HasTreeBagDecomp (tcgAdj T) (nonMonoGraph tcgCol) := by
  obtain ⟨rank, _, hord⟩ := hbtw
  let maxR := listMax ((finList k).map rank)
  have hle_maxR : ∀ x : Fin k, rank x ≤ maxR := fun x =>
    mem_le_listMax (List.mem_map.mpr ⟨x, mem_finList x, rfl⟩)
  let ivL (u : Fin (8 * m)) : Nat :=
    min (tcgTaxPos T rank maxR (tcgPair T u).1) (tcgTaxPos T rank maxR (tcgPair T u).2)
  let ivR (u : Fin (8 * m)) : Nat :=
    max (tcgTaxPos T rank maxR (tcgPair T u).1) (tcgTaxPos T rank maxR (tcgPair T u).2)
  let D (u v : Fin (8 * m)) : Bool :=
    decide (u ≠ v ∧ max (ivL u) (ivL v) ≤ min (ivR u) (ivR v))
  let pos (u : Fin (8 * m)) : Nat := ivR u * (8 * m + 1) + u.val
  apply hasPEOSandwich_imp_hasTreeBagDecomp
  refine ⟨D, pos, ?_, ?_, ?_⟩
  · -- `IsPEO D pos`
    refine ⟨fun u => by simp [D], fun u v => ?_, fun u v hp => ?_, fun v u w hvu hvw hpvu hpvw huw => ?_⟩
    · dsimp only [D]
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv
        simp only [huv, hvu, ne_eq, not_false_eq_true, true_and]
        by_cases h1 : max (ivL u) (ivL v) ≤ min (ivR u) (ivR v)
        · rw [decide_eq_true h1]; apply Eq.symm; apply decide_eq_true; omega
        · rw [decide_eq_false h1]; apply Eq.symm; apply decide_eq_false; omega
    · exact Fin.ext (lex_pair_inj (by omega) (by omega) hp).2
    · have hru : ivR v ≤ ivR u := lex_pair_le_of_lt (by omega) (by omega) hpvu
      have hrw : ivR v ≤ ivR w := lex_pair_le_of_lt (by omega) (by omega) hpvw
      dsimp only [D] at hvu hvw ⊢
      rw [decide_eq_true_iff] at hvu hvw
      have h1 := hvu.2
      have h2 := hvw.2
      have huv_ord : ivL u ≤ ivR u := by dsimp [ivL, ivR]; omega
      have hvw_ord : ivL w ≤ ivR w := by dsimp [ivL, ivR]; omega
      apply decide_eq_true
      exact ⟨huw, by omega⟩
  · -- `tcgAdj T ≤ D`: shared taxon `X` lies in both `[ivL u, ivR u]` and `[ivL v, ivR v]`!
    intro u v hne hadj
    dsimp only [tcgAdj] at hadj
    rw [decide_eq_true_iff] at hadj
    dsimp only [D]
    apply decide_eq_true
    refine ⟨hne, ?_⟩
    dsimp only [ivL, ivR]
    rcases hadj.2 with h | h | h | h <;> rw [h] <;> omega
  · -- `D ≤ nonMonoGraph tcgCol`: same-quartet opposite-side intervals are disjoint!
    intro u v hne hduv
    dsimp only [nonMonoGraph]
    apply decide_eq_true
    intro hcol
    have hcol_val : u.val / 2 = v.val / 2 := congrArg Fin.val hcol
    have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
    have ht_eq : tcgTriple u = tcgTriple v := by
      apply Fin.ext; dsimp [tcgTriple]; omega
    have hk_eq : tcgKind u = tcgKind v := by
      apply Fin.ext; dsimp [tcgKind]; omega
    have hs_ne : tcgSide u ≠ tcgSide v := by
      dsimp [tcgSide]
      by_cases hu : u.val % 2 = 1 <;> by_cases hv : v.val % 2 = 1 <;> simp [hu, hv] <;> omega
    dsimp only [D] at hduv
    rw [decide_eq_true_iff] at hduv
    have hiv := hduv.2
    dsimp only [ivL, ivR, tcgPair] at hiv
    rw [← ht_eq, ← hk_eq] at hiv
    have hbtw_t := hord (tcgTriple u)
    have ha_max := hle_maxR (T (tcgTriple u)).a
    have hb_max := hle_maxR (T (tcgTriple u)).b
    have hc_max := hle_maxR (T (tcgTriple u)).c
    have hr_cases :
        (tcgKind u).val = 0 ∨ (tcgKind u).val = 1 ∨ (tcgKind u).val = 2 ∨ (tcgKind u).val = 3 := by
      have := (tcgKind u).isLt; omega
    rcases hr_cases with hr | hr | hr | hr <;>
      cases hsu : tcgSide u <;> cases hsv : tcgSide v
    all_goals
      try (rw [hsu, hsv] at hs_ne; exact hs_ne rfl)
    all_goals
      dsimp only [quartetPair] at hiv
      rw [hsu, hsv] at hiv
      simp only [hr, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hiv
      dsimp only [tcgTaxPos] at hiv
      rcases hbtw_t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Computable argmax over a list with fallback `dflt`. -/
def argmaxList {α : Type} (f : α → Nat) (dflt : α) : List α → α
  | [] => dflt
  | [a] => a
  | a :: b :: bs =>
    let m := argmaxList f dflt (b :: bs)
    if f m ≤ f a then a else m

private theorem argmaxList_spec {α : Type} (f : α → Nat) (dflt : α) :
    ∀ {l : List α}, l ≠ [] → argmaxList f dflt l ∈ l ∧ ∀ y ∈ l, f y ≤ f (argmaxList f dflt l)
  | [], h => absurd rfl h
  | [a], _ => ⟨List.mem_cons_self, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hnil
      · exact Nat.le_refl _
      · nomatch hnil⟩
  | a :: b :: bs, _ => by
    obtain ⟨hm_mem, hm_max⟩ := argmaxList_spec f dflt (l := b :: bs) (by simp)
    dsimp only [argmaxList]
    by_cases hle : f (argmaxList f dflt (b :: bs)) ≤ f a
    · simp only [hle, ↓reduceIte]
      refine ⟨List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_trans (hm_max y hrest) hle
    · simp only [hle, ↓reduceIte]
      refine ⟨List.mem_cons_of_mem _ hm_mem, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · omega
      · exact hm_max y hrest

/-- **Stage 4 Backward (`tcg_imp_betweenness`)**:
If `tcgAdj T` admits a rooted bag-tree decomposition with properly colored bags (`≤ nonMonoGraph tcgCol`),
then `T` is a satisfiable Betweenness instance. -/
theorem tcg_imp_betweenness {k m : Nat} (T : Fin m → Triple k)
    (htcg : HasTreeBagDecomp (tcgAdj T) (nonMonoGraph tcgCol)) :
    BetweennessSat T := by
  cases m with
  | zero =>
    exact ⟨fun x => x.val, fun _ _ h => Fin.ext h, fun t => t.elim0⟩
  | succ m' =>
    obtain ⟨mB, tTree, bag, rootOf, hroot, hcov, hcliq⟩ := htcg
    let u0 : Fin (8 * (m' + 1)) := ⟨0, by omega⟩
    -- Computable Helly common bag `bagOf X` for every taxon `X`!
    let vertsOf (X : Taxon k (m' + 1)) : List (Fin (8 * (m' + 1))) :=
      (finList (8 * (m' + 1))).filter (hasTaxon T X)
    let bagOf (X : Taxon k (m' + 1)) : Fin mB :=
      let vs := vertsOf X
      if vs = [] then tTree.root
      else rootOf (argmaxList (fun v => tTree.depth (rootOf v)) u0 vs)
    -- Fundamental Helly property: if `hasTaxon T X u = true`, then `bag (bagOf X) u = true`!
    have hbagOf : ∀ (X : Taxon k (m' + 1)) (u : Fin (8 * (m' + 1))),
        hasTaxon T X u = true → bag (bagOf X) u = true := by
      intro X u hu
      have hu_mem : u ∈ vertsOf X := List.mem_filter.mpr ⟨mem_finList u, hu⟩
      have hne : vertsOf X ≠ [] := fun hnil => by rw [hnil] at hu_mem; nomatch hu_mem
      dsimp only [bagOf]
      rw [if_neg hne]
      obtain ⟨hvStar_mem, hvStar_max⟩ :=
        argmaxList_spec (fun v => tTree.depth (rootOf v)) u0 hne
      let vStar := argmaxList (fun v => tTree.depth (rootOf v)) u0 (vertsOf X)
      have hvStar_tax : hasTaxon T X vStar = true := (List.mem_filter.mp hvStar_mem).2
      have hmeet : ∃ b : Fin mB, bag b u = true ∧ bag b vStar = true := by
        by_cases huv : u = vStar
        · rw [← huv]; exact ⟨rootOf u, (hroot u).mem, (hroot u).mem⟩
        · exact hcov u vStar huv (tcgAdj_of_hasTaxon T huv hu hvStar_tax)
      exact (enter (hroot u) (hroot vStar) hmeet (hvStar_max u hu_mem)).2
    -- Every quartet `(t, r)` gives a strict `dL` 4-point inequality on `bagOf`!
    have hquartet : ∀ (t : Fin (m' + 1)) (r : Fin 4),
        let p0 := quartetPair T t r false
        let p1 := quartetPair T t r true
        dL tTree (bagOf .tL) (bagOf p0.1) (bagOf p1.1) +
          dL tTree (bagOf .tL) (bagOf p0.2) (bagOf p1.2) <
        dL tTree (bagOf .tL) (bagOf p0.1) (bagOf p0.2) +
          dL tTree (bagOf .tL) (bagOf p1.1) (bagOf p1.2) := by
      intro t r
      let uFalse := mkTCGVert t r false
      let uTrue  := mkTCGVert t r true
      have huF_pair : tcgPair T uFalse = quartetPair T t r false := by
        dsimp only [tcgPair]
        rw [mkTCGVert_triple, mkTCGVert_kind, mkTCGVert_side]
      have huT_pair : tcgPair T uTrue = quartetPair T t r true := by
        dsimp only [tcgPair]
        rw [mkTCGVert_triple, mkTCGVert_kind, mkTCGVert_side]
      have huF_1 : hasTaxon T (quartetPair T t r false).1 uFalse = true := by
        dsimp only [hasTaxon]; rw [huF_pair]; simp
      have huF_2 : hasTaxon T (quartetPair T t r false).2 uFalse = true := by
        dsimp only [hasTaxon]; rw [huF_pair]; simp
      have huT_1 : hasTaxon T (quartetPair T t r true).1 uTrue = true := by
        dsimp only [hasTaxon]; rw [huT_pair]; simp
      have huT_2 : hasTaxon T (quartetPair T t r true).2 uTrue = true := by
        dsimp only [hasTaxon]; rw [huT_pair]; simp
      have hdisj : ∀ b : Fin mB, ¬ (bag b uFalse = true ∧ bag b uTrue = true) := by
        intro b ⟨hbF, hbT⟩
        have hne : uFalse ≠ uTrue := by
          intro heq
          have := congrArg Fin.val heq
          dsimp [uFalse, uTrue, mkTCGVert] at this; omega
        have hnm := hcliq b uFalse uTrue hne hbF hbT
        dsimp only [nonMonoGraph] at hnm
        rw [decide_eq_true_iff] at hnm
        apply hnm
        apply Fin.ext
        dsimp [uFalse, uTrue, tcgCol, mkTCGVert]; omega
      apply dL_quartet_lt
      exact disjoint_subtrees_lcaDepth_lt tTree (hroot uFalse) (hroot uTrue) hdisj
        (hbagOf _ uFalse huF_1) (hbagOf _ uFalse huF_2)
        (hbagOf _ uTrue huT_1) (hbagOf _ uTrue huT_2)
    -- Define `score x := dL tTree (bagOf .tL) (bagOf (.tElem x)) (bagOf .tR)`
    -- and break ties injectively via `rank x := score x * (k + 1) + x.val`!
    let score (x : Fin k) : Nat := dL tTree (bagOf .tL) (bagOf (.tElem x)) (bagOf .tR)
    let rank (x : Fin k) : Nat := score x * (k + 1) + x.val
    refine ⟨rank, fun x y hxy => Fin.ext (lex_pair_inj (by omega) (by omega) hxy).2, fun t => ?_⟩
    have q0 := hquartet t ⟨0, by omega⟩
    have q1 := hquartet t ⟨1, by omega⟩
    have q2 := hquartet t ⟨2, by omega⟩
    have q3 := hquartet t ⟨3, by omega⟩
    dsimp only [quartetPair] at q0 q1 q2 q3
    simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.not_false, Bool.not_true] at q0 q1 q2 q3
    have hstrict := dL_four_quartets_between tTree
      (bagOf .tL) (bagOf .tR)
      (bagOf (.tElem (T t).a)) (bagOf (.tElem (T t).b)) (bagOf (.tElem (T t).c))
      (bagOf (.tZ1 t)) (bagOf (.tZ2 t)) q0 q1 q2 q3
    rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨lex_pair_lt_of_lt h1 (by omega), lex_pair_lt_of_lt h2 (by omega)⟩
    · right
      exact ⟨lex_pair_lt_of_lt h1 (by omega), lex_pair_lt_of_lt h2 (by omega)⟩

/-- **Stage 4 Exactness (`betweenness_iff_tcg`)**:
A Betweenness instance `T` is satisfiable iff its 2-state partition-intersection graph `tcgAdj T`
admits a properly colored rooted bag-tree decomposition. -/
theorem betweenness_iff_tcg {k m : Nat} (T : Fin m → Triple k) :
    BetweennessSat T ↔ HasTreeBagDecomp (tcgAdj T) (nonMonoGraph tcgCol) :=
  ⟨betweenness_imp_tcg T, tcg_imp_betweenness T⟩

/-! ## Section 5: Poset/Lattice Chain-Bags, Totally Balanced Matrices, and End-to-End `NP`-Completeness -/

/-! ### 5A. Finite Posets, Hasse Cover & Comparability Graphs, and `PosetChainBags` -/

/-- Partial order axioms on a finite Boolean relation `le : Fin q → Fin q → Bool`. -/
structure IsPoset {q : Nat} (le : Fin q → Fin q → Bool) : Prop where
  refl : ∀ x : Fin q, le x x = true
  antisymm : ∀ x y : Fin q, le x y = true → le y x = true → x = y
  trans : ∀ x y z : Fin q, le x y = true → le y z = true → le x z = true

/-- Strict order `x < y` induced by `le`. -/
def posetLt {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  le x y && decide (x ≠ y)

theorem posetLt_iff {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetLt le x y = true ↔ le x y = true ∧ x ≠ y := by
  simp [posetLt]

theorem posetLt_irrefl {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) :
    posetLt le x x = false := by
  simp [posetLt]

theorem posetLt_trans {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {x y z : Fin q} (hxy : posetLt le x y = true) (hyz : posetLt le y z = true) :
    posetLt le x z = true := by
  rw [posetLt_iff] at hxy hyz ⊢
  refine ⟨hp.trans x y z hxy.1 hyz.1, fun hxz => ?_⟩
  subst hxz
  exact hxy.2 (hp.antisymm x y hxy.1 hyz.1)

/-- Directed Hasse cover relation `x ≺ y`: `x < y` and no `z` satisfies `x < z < y`. -/
def posetDirCover {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  posetLt le x y && !((finList q).any (fun z => posetLt le x z && posetLt le z y))

theorem posetDirCover_iff {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetDirCover le x y = true ↔
      posetLt le x y = true ∧ ∀ z : Fin q, ¬ (posetLt le x z = true ∧ posetLt le z y = true) := by
  simp only [posetDirCover, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨hlt, hall⟩
    exact ⟨hlt, fun z h => hall z (mem_finList z) h⟩
  · rintro ⟨hlt, hall⟩
    exact ⟨hlt, fun z _ => hall z⟩

/-- Undirected Hasse cover graph of `(Fin q, le)`. -/
def posetCover {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  posetDirCover le x y || posetDirCover le y x

/-- Undirected strict comparability graph of `(Fin q, le)`. -/
def posetComp {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  posetLt le x y || posetLt le y x

theorem posetCover_irrefl {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) :
    posetCover le x x = false := by
  simp [posetCover, posetDirCover, posetLt]

theorem posetCover_symm {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetCover le x y = posetCover le y x := by
  dsimp only [posetCover]
  exact Bool.or_comm _ _

theorem posetComp_irrefl {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) :
    posetComp le x x = false := by
  simp [posetComp, posetLt]

theorem posetComp_symm {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetComp le x y = posetComp le y x := by
  dsimp only [posetComp]
  exact Bool.or_comm _ _

/-- `POSET-CHAIN-BAGS(P)`: `(Fin q, le)` admits a rooted bag-tree decomposition whose bags are
chains (`posetComp le`-cliques) covering all Hasse cover edges (`posetCover le`). -/
def PosetChainBags {q : Nat} (le : Fin q → Fin q → Bool) : Prop :=
  HasTreeBagDecomp (posetCover le) (posetComp le)

theorem posetChainBags_iff_peo {q : Nat} (le : Fin q → Fin q → Bool) :
    PosetChainBags le ↔ HasPEOSandwich (posetCover le) (posetComp le) :=
  hasTreeBagDecomp_iff_hasPEOSandwich (posetCover le) (posetComp le)

private def betweenPred {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Fin q → Bool :=
  fun z => posetLt le x z && posetLt le z y

private theorem exists_cover_walk_aux {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le) :
    ∀ (c : Nat) {x y : Fin q},
      ((finList q).filter (betweenPred le x y)).length ≤ c →
      posetLt le x y = true →
      ∃ W : List (Fin q),
        IsDWalk (posetCover le) x W y ∧
        ∀ z ∈ W, posetLt le x z = true ∧ posetLt le z y = true
  | c, x, y, hcnt, hxy => by
    cases hflt : (finList q).filter (betweenPred le x y) with
    | nil =>
      have hdir : posetDirCover le x y = true := by
        rw [posetDirCover_iff]
        refine ⟨hxy, fun z ⟨hxz, hzy⟩ => ?_⟩
        have hmem : z ∈ (finList q).filter (betweenPred le x y) := by
          rw [List.mem_filter]
          exact ⟨mem_finList z, by simp [betweenPred, hxz, hzy]⟩
        rw [hflt] at hmem
        nomatch hmem
      refine ⟨[], ?_, fun _ hm => nomatch hm⟩
      dsimp only [IsDWalk, posetCover]
      rw [hdir]
      rfl
    | cons z zs =>
      cases c with
      | zero =>
        rw [hflt] at hcnt
        simp at hcnt
      | succ c' =>
        have hz_mem : z ∈ (finList q).filter (betweenPred le x y) := by
          rw [hflt]; exact List.mem_cons_self
        have hz_pred : betweenPred le x y z = true := (List.mem_filter.mp hz_mem).2
        have hxz : posetLt le x z = true := by
          dsimp only [betweenPred] at hz_pred; exact (Bool.and_eq_true _ _).mp hz_pred |>.1
        have hzy : posetLt le z y = true := by
          dsimp only [betweenPred] at hz_pred; exact (Bool.and_eq_true _ _).mp hz_pred |>.2
        have hlt_xz : ((finList q).filter (betweenPred le x z)).length <
            ((finList q).filter (betweenPred le x y)).length := by
          refine filter_length_lt_of_strict (fun w hw => ?_) (mem_finList z) ?_ hz_pred
          · dsimp only [betweenPred] at hw ⊢
            rw [Bool.and_eq_true] at hw ⊢
            exact ⟨hw.1, posetLt_trans hp hw.2 hzy⟩
          · dsimp only [betweenPred]
            rw [posetLt_irrefl, Bool.and_false]
        have hlt_zy : ((finList q).filter (betweenPred le z y)).length <
            ((finList q).filter (betweenPred le x y)).length := by
          refine filter_length_lt_of_strict (fun w hw => ?_) (mem_finList z) ?_ hz_pred
          · dsimp only [betweenPred] at hw ⊢
            rw [Bool.and_eq_true] at hw ⊢
            exact ⟨posetLt_trans hp hxz hw.1, hw.2⟩
          · dsimp only [betweenPred]
            rw [posetLt_irrefl, Bool.false_and]
        obtain ⟨W₁, hw1, hsub1⟩ := exists_cover_walk_aux hp c' (by omega) hxz
        obtain ⟨W₂, hw2, hsub2⟩ := exists_cover_walk_aux hp c' (by omega) hzy
        refine ⟨W₁ ++ z :: W₂, isDWalk_append hw1 hw2, fun w hw => ?_⟩
        rcases List.mem_append.mp hw with hw_l | hw_r
        · obtain ⟨h1, h2⟩ := hsub1 w hw_l
          exact ⟨h1, posetLt_trans hp h2 hzy⟩
        · rcases List.mem_cons.mp hw_r with rfl | hw_r'
          · exact ⟨hxz, hzy⟩
          · obtain ⟨h1, h2⟩ := hsub2 w hw_r'
            exact ⟨posetLt_trans hp hxz h1, h2⟩

/-- In any finite poset `(Fin q, le)`, every strict relation `x < y` is witnessed by an internal
`posetCover`-walk whose internal vertices all lie strictly between `x` and `y`. -/
theorem exists_cover_walk {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {x y : Fin q} (hxy : posetLt le x y = true) :
    ∃ W : List (Fin q),
      IsDWalk (posetCover le) x W y ∧
      ∀ z ∈ W, posetLt le x z = true ∧ posetLt le z y = true :=
  exists_cover_walk_aux hp _ (Nat.le_refl _) hxy

private theorem isDWalk_mono {n : Nat} {G₁ D : Fin n → Fin n → Bool}
    (hirr : ∀ a : Fin n, G₁ a a = false)
    (hsub : ∀ a b : Fin n, a ≠ b → G₁ a b = true → D a b = true) :
    ∀ {W : List (Fin n)} {u v : Fin n}, IsDWalk G₁ u W v → IsDWalk D u W v
  | [], u, v, h => by
    dsimp only [IsDWalk] at h ⊢
    have hne : u ≠ v := fun heq => by subst heq; rw [hirr] at h; cases h
    exact hsub u v hne h
  | w :: ws, u, v, ⟨huw, hrest⟩ => by
    have hne : u ≠ w := fun heq => by subst heq; rw [hirr] at huw; cases huw
    exact ⟨hsub u w hne huw, isDWalk_mono hirr hsub hrest⟩

/-! ### 5B. Intrinsic `MatrixChainBags(A)` and the Universal Meet-Semilattice Context Theorem -/

/-- Row-intersection intent predicate of a binary matrix `A : Fin nR → Fin nC → Bool`. -/
def IsIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (x : Fin nC → Bool) : Prop :=
  IsIntent (fun _ => true) ((finList nR).map A) x

/-- Directed Hasse cover edge `x ≺ y` in the row-intersection intent lattice of `A`. -/
def IsIntentCover {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (x y : Fin nC → Bool) : Prop :=
  IsIntentOf A x ∧ IsIntentOf A y ∧ BoolStrictSub x y ∧
  ∀ z : Fin nC → Bool, IsIntentOf A z → ¬ (BoolStrictSub x z ∧ BoolStrictSub z y)

/-- **`CHAIN-BAGS(A)` (`MatrixChainBags A`)**:
Intrinsic formal definition of chain-bag decomposability (`w(A) = 1`) for an `nR × nC` binary
matrix `A`: the row-intersection concept-intent lattice of `A` admits a finite rooted bag-tree `t`
such that every intent induces a rooted subtree of `t`, every intent Hasse cover edge shares a
common bag, and every bag is a chain of intents under `⊆`. -/
def MatrixChainBags {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m)
    (bag : Fin m → (Fin nC → Bool) → Bool)
    (rootOf : (Fin nC → Bool) → Fin m),
    (∀ x : Fin nC → Bool, IsIntentOf A x → Root t (fun b => bag b x = true) (rootOf x)) ∧
    (∀ x y : Fin nC → Bool, IsIntentCover A x y → ∃ b : Fin m, bag b x = true ∧ bag b y = true) ∧
    (∀ (b : Fin m) (x y : Fin nC → Bool), IsIntentOf A x → IsIntentOf A y →
      bag b x = true → bag b y = true → BoolSub x y ∨ BoolSub y x)

/-- Principal-ideal context matrix `A_≤(P)` of a finite poset `(Fin q, le)`:
row `r` is the principal ideal `↓r = fun c => le c r`. -/
def principalMatrix {q : Nat} (le : Fin q → Fin q → Bool) : Fin q → Fin q → Bool :=
  fun r c => le c r

private theorem principalMatrix_sub_iff {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    (r₁ r₂ : Fin q) :
    BoolSub (principalMatrix le r₁) (principalMatrix le r₂) ↔ le r₁ r₂ = true := by
  constructor
  · intro hsub
    exact hsub r₁ (hp.refl r₁)
  · intro hle c hcr1
    exact hp.trans c r₁ r₂ hcr1 hle

private theorem principalMatrix_inj {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {r₁ r₂ : Fin q} (heq : principalMatrix le r₁ = principalMatrix le r₂) : r₁ = r₂ := by
  have h1 : BoolSub (principalMatrix le r₁) (principalMatrix le r₂) := by
    rw [heq]; intro _ h; exact h
  have h2 : BoolSub (principalMatrix le r₂) (principalMatrix le r₁) := by
    rw [heq]; intro _ h; exact h
  exact hp.antisymm r₁ r₂
    ((principalMatrix_sub_iff hp r₁ r₂).mp h1)
    ((principalMatrix_sub_iff hp r₂ r₁).mp h2)

private theorem principalMatrix_strictSub_iff {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    (r₁ r₂ : Fin q) :
    BoolStrictSub (principalMatrix le r₁) (principalMatrix le r₂) ↔ posetLt le r₁ r₂ = true := by
  dsimp only [BoolStrictSub]
  rw [principalMatrix_sub_iff hp, posetLt_iff]
  constructor
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hr => hne (congrArg (principalMatrix le) hr)⟩
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun heq => hne (principalMatrix_inj hp heq)⟩

private theorem foldRowAnd_principalMatrix {q : Nat} {le : Fin q → Fin q → Bool}
    {inf : Fin q → Fin q → Fin q}
    (hinf : ∀ c x y : Fin q, le c (inf x y) = (le c x && le c y)) :
    ∀ (S : List (Fin q → Bool)) (r₀ : Fin q),
      (∀ row ∈ S, row ∈ (finList q).map (principalMatrix le)) →
      ∃ r : Fin q, foldRowAnd (principalMatrix le r₀) S = principalMatrix le r
  | [], r₀, _ => ⟨r₀, rfl⟩
  | row :: rs, r₀, hmem => by
    have hhead := hmem row List.mem_cons_self
    obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hhead
    have hand : rowAnd (principalMatrix le r₀) (principalMatrix le r₁) =
        principalMatrix le (inf r₀ r₁) := by
      funext c
      dsimp only [rowAnd, principalMatrix]
      exact (hinf c r₀ r₁).symm
    dsimp only [foldRowAnd]
    rw [hand]
    exact foldRowAnd_principalMatrix hinf rs (inf r₀ r₁)
      (fun r' hr' => hmem r' (List.mem_cons_of_mem _ hr'))

/-- Exact intent characterization for any bounded meet-semilattice `(Fin q, le, topElem, inf)`:
the row-intersection intents of `principalMatrix le` are precisely `{principalMatrix le r | r : Fin q}`. -/
theorem isIntentOf_principalMatrix_iff {q : Nat} {le : Fin q → Fin q → Bool}
    {topElem : Fin q} {inf : Fin q → Fin q → Fin q}
    (htop : ∀ c : Fin q, le c topElem = true)
    (hinf : ∀ c x y : Fin q, le c (inf x y) = (le c x && le c y))
    (x : Fin q → Bool) :
    IsIntentOf (principalMatrix le) x ↔ ∃ r : Fin q, x = principalMatrix le r := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    have htop_eq : (fun _ : Fin q => true) = principalMatrix le topElem := by
      funext c; exact (htop c).symm
    rw [htop_eq]
    exact foldRowAnd_principalMatrix hinf S topElem hS
  · rintro ⟨r, rfl⟩
    refine ⟨[principalMatrix le r], ?_, ?_⟩
    · intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hnil
      · exact List.mem_map.mpr ⟨r, mem_finList r, rfl⟩
      · nomatch hnil
    · funext c
      simp [foldRowAnd, rowAnd]

private def findPrincipalRow {q : Nat} (le : Fin q → Fin q → Bool) (dflt : Fin q)
    (x : Fin q → Bool) : List (Fin q) → Fin q
  | [] => dflt
  | r :: rs => if x = principalMatrix le r then r else findPrincipalRow le dflt x rs

private theorem findPrincipalRow_spec {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    (dflt : Fin q) (r₀ : Fin q) :
    ∀ {l : List (Fin q)}, r₀ ∈ l →
      findPrincipalRow le dflt (principalMatrix le r₀) l = r₀
  | [], h => nomatch h
  | r :: rs, h => by
    dsimp only [findPrincipalRow]
    by_cases heq : principalMatrix le r₀ = principalMatrix le r
    · rw [if_pos heq]
      exact (principalMatrix_inj hp heq).symm
    · rw [if_neg heq]
      rcases List.mem_cons.mp h with rfl | hrs
      · exact absurd rfl heq
      · exact findPrincipalRow_spec hp dflt r₀ hrs

/-- **Universal Meet-Semilattice Principal-Ideal Context Theorem (`meetSemilattice_matrixChainBags_iff`)**:
For any finite poset `(Fin q, le)` with top element `topElem` and binary meet `inf`, the principal-ideal
binary matrix `principalMatrix le` admits chain bags (`MatrixChainBags`) if and only if `(Fin q, le)`
admits poset chain bags (`PosetChainBags le`). -/
theorem meetSemilattice_matrixChainBags_iff {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {topElem : Fin q} {inf : Fin q → Fin q → Fin q}
    (htop : ∀ c : Fin q, le c topElem = true)
    (hinf : ∀ c x y : Fin q, le c (inf x y) = (le c x && le c y)) :
    MatrixChainBags (principalMatrix le) ↔ PosetChainBags le := by
  have hint_iff := isIntentOf_principalMatrix_iff htop hinf
  have hcov_iff : ∀ r₁ r₂ : Fin q,
      IsIntentCover (principalMatrix le) (principalMatrix le r₁) (principalMatrix le r₂) ↔
      posetDirCover le r₁ r₂ = true := by
    intro r₁ r₂
    dsimp only [IsIntentCover]
    rw [posetDirCover_iff, principalMatrix_strictSub_iff hp]
    constructor
    · rintro ⟨_, _, hlt, hall⟩
      refine ⟨hlt, fun z ⟨h1, h2⟩ => hall (principalMatrix le z) ((hint_iff _).mpr ⟨z, rfl⟩) ⟨?_, ?_⟩⟩
      · exact (principalMatrix_strictSub_iff hp r₁ z).mpr h1
      · exact (principalMatrix_strictSub_iff hp z r₂).mpr h2
    · rintro ⟨hlt, hall⟩
      refine ⟨(hint_iff _).mpr ⟨r₁, rfl⟩, (hint_iff _).mpr ⟨r₂, rfl⟩, hlt, fun z hz ⟨h1, h2⟩ => ?_⟩
      obtain ⟨rz, rfl⟩ := (hint_iff z).mp hz
      exact hall rz ⟨(principalMatrix_strictSub_iff hp r₁ rz).mp h1,
        (principalMatrix_strictSub_iff hp rz r₂).mp h2⟩
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩
    refine ⟨m, t, fun b r => bag b (principalMatrix le r),
      fun r => rootOf (principalMatrix le r), ?_, ?_, ?_⟩
    · intro r
      exact hroot (principalMatrix le r) ((hint_iff _).mpr ⟨r, rfl⟩)
    · intro r₁ r₂ _ hpcov
      dsimp only [posetCover] at hpcov
      rw [Bool.or_eq_true] at hpcov
      rcases hpcov with hdir | hdir_rev
      · exact hcov _ _ ((hcov_iff r₁ r₂).mpr hdir)
      · obtain ⟨b, hb2, hb1⟩ := hcov _ _ ((hcov_iff r₂ r₁).mpr hdir_rev)
        exact ⟨b, hb1, hb2⟩
    · intro b r₁ r₂ hne hb1 hb2
      have hch := hchain b (principalMatrix le r₁) (principalMatrix le r₂)
        ((hint_iff _).mpr ⟨r₁, rfl⟩) ((hint_iff _).mpr ⟨r₂, rfl⟩) hb1 hb2
      dsimp only [posetComp]
      rw [Bool.or_eq_true, posetLt_iff, posetLt_iff]
      rcases hch with hsub1 | hsub2
      · exact .inl ⟨(principalMatrix_sub_iff hp r₁ r₂).mp hsub1, hne⟩
      · exact .inr ⟨(principalMatrix_sub_iff hp r₂ r₁).mp hsub2, hne.symm⟩
  · rintro ⟨m, t, bag_fin, rootOf_fin, hroot, hcov, hcliq⟩
    let bag (b : Fin m) (x : Fin q → Bool) : Bool :=
      (finList q).any (fun r => decide (x = principalMatrix le r) && bag_fin b r)
    have hbag_prin : ∀ (b : Fin m) (r : Fin q), bag b (principalMatrix le r) = bag_fin b r := by
      intro b r
      apply Bool.eq_iff_iff.mpr
      dsimp only [bag]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨r', _, hand⟩
        rw [Bool.and_eq_true, decide_eq_true_eq] at hand
        have hr_eq : r = r' := principalMatrix_inj hp hand.1
        rw [hr_eq]; exact hand.2
      · intro hbf
        refine ⟨r, mem_finList r, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨rfl, hbf⟩
    let rootOf (x : Fin q → Bool) : Fin m :=
      rootOf_fin (findPrincipalRow le topElem x (finList q))
    refine ⟨m, t, bag, rootOf, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨r, rfl⟩ := (hint_iff x).mp hx
      have hfind : findPrincipalRow le topElem (principalMatrix le r) (finList q) = r :=
        findPrincipalRow_spec hp topElem r (mem_finList r)
      dsimp only [rootOf]
      rw [hfind]
      have hfun : (fun b => bag b (principalMatrix le r) = true) = (fun b => bag_fin b r = true) := by
        funext b; rw [hbag_prin]
      rw [hfun]
      exact hroot r
    · intro x y hxy
      obtain ⟨r₁, rfl⟩ := (hint_iff x).mp hxy.1
      obtain ⟨r₂, rfl⟩ := (hint_iff y).mp hxy.2.1
      have hdir : posetDirCover le r₁ r₂ = true := (hcov_iff r₁ r₂).mp hxy
      have hlt : posetLt le r₁ r₂ = true := ((posetDirCover_iff le r₁ r₂).mp hdir).1
      have hne : r₁ ≠ r₂ := ((posetLt_iff le r₁ r₂).mp hlt).2
      have hpcov : posetCover le r₁ r₂ = true := by
        dsimp only [posetCover]; rw [hdir]; rfl
      obtain ⟨b, hb1, hb2⟩ := hcov r₁ r₂ hne hpcov
      refine ⟨b, ?_, ?_⟩
      · rw [hbag_prin]; exact hb1
      · rw [hbag_prin]; exact hb2
    · intro b x y hx hy hbx hby
      obtain ⟨r₁, rfl⟩ := (hint_iff x).mp hx
      obtain ⟨r₂, rfl⟩ := (hint_iff y).mp hy
      rw [hbag_prin] at hbx hby
      by_cases hne : r₁ = r₂
      · subst hne; exact .inl (fun _ h => h)
      · have hcomp := hcliq b r₁ r₂ hne hbx hby
        dsimp only [posetComp] at hcomp
        rw [Bool.or_eq_true, posetLt_iff, posetLt_iff] at hcomp
        rcases hcomp with ⟨hle1, _⟩ | ⟨hle2, _⟩
        · exact .inl ((principalMatrix_sub_iff hp r₁ r₂).mpr hle1)
        · exact .inr ((principalMatrix_sub_iff hp r₂ r₁).mpr hle2)

/-! ### 5C. Colored Graphs, Lattice $\widehat{P}(G)$, and `TCG ↔ PosetChainBags(\widehat{P}(G))` -/

/-- A properly `k`-colored simple graph on `Fin n` with `mE` color-oriented edges (`col u < col v`). -/
structure ColoredGraph (k n mE : Nat) where
  adj : Fin n → Fin n → Bool
  col : Fin n → Fin k
  edges : Fin mE → Fin n × Fin n
  adj_irrefl : ∀ u : Fin n, adj u u = false
  adj_symm : ∀ u v : Fin n, adj u v = adj v u
  adj_proper : ∀ u v : Fin n, adj u v = true → col u ≠ col v
  edge_adj : ∀ e : Fin mE, adj (edges e).1 (edges e).2 = true
  edge_lt : ∀ e : Fin mE, (col (edges e).1).val < (col (edges e).2).val
  adj_to_edge : ∀ u v : Fin n, (col u).val < (col v).val → adj u v = true →
    ∃ e : Fin mE, edges e = (u, v)

/-- Canonical color-oriented edge list of a properly `k`-colored graph `(adj, col)`. -/
def graphEdgeList {k n : Nat} (adj : Fin n → Fin n → Bool) (col : Fin n → Fin k) :
    List (Fin n × Fin n) :=
  let pairsFor (u : Fin n) : List (Fin n × Fin n) :=
    ((finList n).filter (fun v => decide ((col u).val < (col v).val) && adj u v)).map (fun v => (u, v))
  (finList n).foldr (fun u acc => pairsFor u ++ acc) []

private theorem mem_graphEdgeList_iff {k n : Nat} (adj : Fin n → Fin n → Bool)
    (col : Fin n → Fin k) (x y : Fin n) :
    (x, y) ∈ graphEdgeList adj col ↔ (col x).val < (col y).val ∧ adj x y = true := by
  let pairsFor (u : Fin n) : List (Fin n × Fin n) :=
    ((finList n).filter (fun v => decide ((col u).val < (col v).val) && adj u v)).map (fun v => (u, v))
  have hfold : ∀ l : List (Fin n),
      (x, y) ∈ l.foldr (fun u acc => pairsFor u ++ acc) [] ↔
        x ∈ l ∧ (col x).val < (col y).val ∧ adj x y = true := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      simp only [List.foldr_cons, List.mem_append, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨hx_us, hlt, hadj⟩)
        · dsimp only [pairsFor] at hp
          rw [List.mem_map] at hp
          obtain ⟨v, hv_flt, hv_eq⟩ := hp
          injection hv_eq with hux hvy
          subst hux; subst hvy
          rw [List.mem_filter] at hv_flt
          have hcond := hv_flt.2
          rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact ⟨.inl rfl, hcond.1, hcond.2⟩
        · exact ⟨.inr hx_us, hlt, hadj⟩
      · rintro ⟨(rfl | hx_us), hlt, hadj⟩
        · left
          dsimp only [pairsFor]
          rw [List.mem_map]
          refine ⟨y, ?_, rfl⟩
          rw [List.mem_filter]
          refine ⟨mem_finList y, ?_⟩
          rw [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlt, hadj⟩
        · exact .inr ⟨hx_us, hlt, hadj⟩
  dsimp only [graphEdgeList]
  rw [hfold (finList n)]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨mem_finList x, h1, h2⟩⟩

/-- Bundle any properly `k`-colored Boolean graph `(adj, col)` into a `ColoredGraph`. -/
def mkColoredGraph {k n : Nat} (adj : Fin n → Fin n → Bool) (col : Fin n → Fin k)
    (hirr : ∀ u : Fin n, adj u u = false)
    (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (hprop : ∀ u v : Fin n, adj u v = true → col u ≠ col v) :
    ColoredGraph k n (graphEdgeList adj col).length where
  adj := adj
  col := col
  edges := fun e => (graphEdgeList adj col)[e.val]'e.isLt
  adj_irrefl := hirr
  adj_symm := hsym
  adj_proper := hprop
  edge_adj := fun e => by
    have hm := List.getElem_mem e.isLt
    have hp : (col ((graphEdgeList adj col)[e.val]'e.isLt).1).val <
        (col ((graphEdgeList adj col)[e.val]'e.isLt).2).val ∧
        adj ((graphEdgeList adj col)[e.val]'e.isLt).1
          ((graphEdgeList adj col)[e.val]'e.isLt).2 = true :=
      (mem_graphEdgeList_iff adj col _ _).mp hm
    exact hp.2
  edge_lt := fun e => by
    have hm := List.getElem_mem e.isLt
    have hp := (mem_graphEdgeList_iff adj col _ _).mp hm
    exact hp.1
  adj_to_edge := fun u v hlt hadj => by
    have hm := (mem_graphEdgeList_iff adj col u v).mpr ⟨hlt, hadj⟩
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    exact ⟨⟨i, hi⟩, heq⟩

/-- Cardinality `q = (k + 1) + n + mE` of the lattice $\widehat{P}(G)$. -/
abbrev phatCard (k n mE : Nat) : Nat := (k + 1) + n + mE

/-- Algebraic sum type of elements of $\widehat{P}(G)$:
- `sep i` (`0 ≤ i ≤ k`): color-layer separators (`sep 0 = ⊥`, `sep k = ⊤`),
- `vert v` (`v : Fin n`): vertices in color layer `col v`,
- `edge e` (`e : Fin mE`): subdivided edge elements between `vert u_e` and `vert v_e`. -/
inductive PhatElem (k n mE : Nat) where
  | sep  : Fin (k + 1) → PhatElem k n mE
  | vert : Fin n → PhatElem k n mE
  | edge : Fin mE → PhatElem k n mE
  deriving DecidableEq

/-- Canonical encoding `PhatElem k n mE → Fin (phatCard k n mE)`. -/
def phatToFin {k n mE : Nat} : PhatElem k n mE → Fin (phatCard k n mE)
  | .sep i  => ⟨i.val, by have := i.isLt; dsimp [phatCard]; omega⟩
  | .vert v => ⟨(k + 1) + v.val, by have := v.isLt; dsimp [phatCard]; omega⟩
  | .edge e => ⟨(k + 1) + n + e.val, by have := e.isLt; dsimp [phatCard]; omega⟩

/-- Canonical decoding `Fin (phatCard k n mE) → PhatElem k n mE`. -/
def finToPhat {k n mE : Nat} (x : Fin (phatCard k n mE)) : PhatElem k n mE :=
  if h1 : x.val < k + 1 then
    .sep ⟨x.val, h1⟩
  else if h2 : x.val < (k + 1) + n then
    .vert ⟨x.val - (k + 1), by omega⟩
  else
    .edge ⟨x.val - ((k + 1) + n), by have := x.isLt; dsimp [phatCard] at this; omega⟩

theorem finToPhat_phatToFin {k n mE : Nat} (p : PhatElem k n mE) :
    finToPhat (phatToFin p) = p := by
  cases p with
  | sep i =>
    dsimp only [phatToFin, finToPhat]
    rw [dif_pos i.isLt]
  | vert v =>
    have h1 : ¬ ((k + 1) + v.val < k + 1) := by omega
    have h2 : (k + 1) + v.val < (k + 1) + n := by have := v.isLt; omega
    dsimp only [phatToFin, finToPhat]
    rw [dif_neg h1, dif_pos h2]
    congr 1; apply Fin.ext; dsimp; omega
  | edge e =>
    have h1 : ¬ ((k + 1) + n + e.val < k + 1) := by omega
    have h2 : ¬ ((k + 1) + n + e.val < (k + 1) + n) := by omega
    dsimp only [phatToFin, finToPhat]
    rw [dif_neg h1, dif_neg h2]
    congr 1; apply Fin.ext; dsimp; omega

theorem phatToFin_finToPhat {k n mE : Nat} (x : Fin (phatCard k n mE)) :
    phatToFin (finToPhat x) = x := by
  dsimp only [finToPhat]
  by_cases h1 : x.val < k + 1
  · rw [dif_pos h1]; apply Fin.ext; rfl
  · rw [dif_neg h1]
    by_cases h2 : x.val < (k + 1) + n
    · rw [dif_pos h2]; apply Fin.ext; dsimp [phatToFin]; omega
    · rw [dif_neg h2]; apply Fin.ext; dsimp [phatToFin]; omega

theorem phatToFin_inj {k n mE : Nat} {a b : PhatElem k n mE}
    (heq : phatToFin a = phatToFin b) : a = b := by
  have := congrArg finToPhat heq
  rwa [finToPhat_phatToFin, finToPhat_phatToFin] at this

/-- Upper color-threshold level `phatHighLv G c ∈ {0, ..., k}` of `c ∈ \widehat{P}(G)`. -/
def phatHighLv {k n mE : Nat} (G : ColoredGraph k n mE) : PhatElem k n mE → Nat
  | .sep i  => i.val
  | .vert x => (G.col x).val + 1
  | .edge e => (G.col (G.edges e).2).val + 1

/-- Lower color-threshold level `phatLowLv G r ∈ {0, ..., k}` of `r ∈ \widehat{P}(G)`. -/
def phatLowLv {k n mE : Nat} (G : ColoredGraph k n mE) : PhatElem k n mE → Nat
  | .sep i  => i.val
  | .vert y => (G.col y).val
  | .edge e => (G.col (G.edges e).1).val

/-- Upper endpoint vertex `phatHighVert G c` (`none` for separators). -/
def phatHighVert {k n mE : Nat} (G : ColoredGraph k n mE) : PhatElem k n mE → Option (Fin n)
  | .sep _  => none
  | .vert x => some x
  | .edge e => some (G.edges e).2

/-- Lower endpoint vertex `phatLowVert G r` (`none` for separators). -/
def phatLowVert {k n mE : Nat} (G : ColoredGraph k n mE) : PhatElem k n mE → Option (Fin n)
  | .sep _  => none
  | .vert y => some y
  | .edge e => some (G.edges e).1

/-- Closed-form 3-clause partial order on `PhatElem k n mE`. -/
def phatElemLe {k n mE : Nat} (G : ColoredGraph k n mE) (c r : PhatElem k n mE) : Bool :=
  decide (phatHighLv G c ≤ phatLowLv G r) ||
  ((phatHighVert G c).isSome && decide (phatHighVert G c = phatLowVert G r)) ||
  match c, r with
  | .edge e₁, .edge e₂ => decide (e₁ = e₂)
  | _, _ => false

theorem phatElemLe_iff {k n mE : Nat} (G : ColoredGraph k n mE) (c r : PhatElem k n mE) :
    phatElemLe G c r = true ↔
      phatHighLv G c ≤ phatLowLv G r ∨
      (∃ v : Fin n, phatHighVert G c = some v ∧ phatLowVert G r = some v) ∨
      (∃ e : Fin mE, c = .edge e ∧ r = .edge e) := by
  dsimp only [phatElemLe]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h1 | ⟨hsome, heq⟩) | hm)
    · exact .inl h1
    · cases hv : phatHighVert G c with
      | none => rw [hv] at hsome; cases hsome
      | some v =>
        rw [hv] at heq
        exact .inr (.inl ⟨v, rfl, heq.symm⟩)
    · cases c <;> cases r <;> simp at hm
      exact .inr (.inr ⟨_, rfl, congrArg PhatElem.edge hm.symm⟩)
  · rintro (h1 | ⟨v, hvc, hvr⟩ | ⟨e, rfl, rfl⟩)
    · exact .inl (.inl h1)
    · refine .inl (.inr ⟨?_, hvc.trans hvr.symm⟩)
      rw [hvc]; rfl
    · right; simp

private theorem phatLowLv_le_highLv {k n mE : Nat} (G : ColoredGraph k n mE)
    (a : PhatElem k n mE) : phatLowLv G a ≤ phatHighLv G a := by
  cases a with
  | sep i => exact Nat.le_refl _
  | vert x => dsimp [phatLowLv, phatHighLv]; omega
  | edge e => have := G.edge_lt e; dsimp [phatLowLv, phatHighLv]; omega

private theorem phatHighLv_le_k {k n mE : Nat} (G : ColoredGraph k n mE)
    (a : PhatElem k n mE) : phatHighLv G a ≤ k := by
  cases a with
  | sep i => have := i.isLt; dsimp [phatHighLv]; omega
  | vert x => have := (G.col x).isLt; dsimp [phatHighLv]; omega
  | edge e => have := (G.col (G.edges e).2).isLt; dsimp [phatHighLv]; omega

private theorem phatLowLv_le_k {k n mE : Nat} (G : ColoredGraph k n mE)
    (a : PhatElem k n mE) : phatLowLv G a ≤ k :=
  Nat.le_trans (phatLowLv_le_highLv G a) (phatHighLv_le_k G a)

private theorem phatHighVert_levels {k n mE : Nat} (G : ColoredGraph k n mE)
    {a : PhatElem k n mE} {v : Fin n} (h : phatHighVert G a = some v) :
    phatHighLv G a = (G.col v).val + 1 ∧ phatLowLv G a ≤ (G.col v).val := by
  cases a with
  | sep _ => cases h
  | vert x =>
    injection h with hxv; subst hxv
    exact ⟨rfl, Nat.le_refl _⟩
  | edge e =>
    injection h with hev; subst hev
    have hlt := G.edge_lt e
    dsimp [phatHighLv, phatLowLv]
    exact ⟨rfl, by omega⟩

private theorem phatLowVert_levels {k n mE : Nat} (G : ColoredGraph k n mE)
    {b : PhatElem k n mE} {v : Fin n} (h : phatLowVert G b = some v) :
    phatLowLv G b = (G.col v).val ∧ (G.col v).val + 1 ≤ phatHighLv G b := by
  cases b with
  | sep _ => cases h
  | vert y =>
    injection h with hyv; subst hyv
    exact ⟨rfl, Nat.le_refl _⟩
  | edge e =>
    injection h with hev; subst hev
    have hlt := G.edge_lt e
    dsimp [phatLowLv, phatHighLv]
    exact ⟨rfl, by omega⟩

private theorem phatSumLv_lt_of_le_ne {k n mE : Nat} (G : ColoredGraph k n mE)
    {a b : PhatElem k n mE} (hne : a ≠ b) (hle : phatElemLe G a b = true) :
    phatLowLv G a + phatHighLv G a < phatLowLv G b + phatHighLv G b := by
  rcases (phatElemLe_iff G a b).mp hle with h1 | ⟨v, hva, hvb⟩ | ⟨e, rfl, rfl⟩
  · have hla := phatLowLv_le_highLv G a
    have hlb := phatLowLv_le_highLv G b
    by_cases heq_sum : phatLowLv G a + phatHighLv G a = phatLowLv G b + phatHighLv G b
    · exfalso
      have ha_eq : phatLowLv G a = phatHighLv G a := by omega
      have hb_eq : phatLowLv G b = phatHighLv G b := by omega
      have hab_eq : phatLowLv G a = phatLowLv G b := by omega
      cases a with
      | vert x => dsimp [phatLowLv, phatHighLv] at ha_eq; omega
      | edge e => have := G.edge_lt e; dsimp [phatLowLv, phatHighLv] at ha_eq; omega
      | sep i =>
        cases b with
        | vert y => dsimp [phatLowLv, phatHighLv] at hb_eq; omega
        | edge e => have := G.edge_lt e; dsimp [phatLowLv, phatHighLv] at hb_eq; omega
        | sep j =>
          dsimp [phatLowLv] at hab_eq
          exact hne (congrArg PhatElem.sep (Fin.ext hab_eq))
    · omega
  · cases a with
    | sep _ => cases hva
    | vert x =>
      injection hva with hxv; subst hxv
      cases b with
      | sep _ => cases hvb
      | vert y =>
        injection hvb with hyv; subst hyv
        exact absurd rfl hne
      | edge e =>
        injection hvb with hev
        have hlt := G.edge_lt e
        dsimp [phatLowLv, phatHighLv]
        rw [hev] at hlt ⊢
        omega
    | edge e =>
      injection hva with hev
      have hlt_a := G.edge_lt e
      obtain ⟨hlb, hhb⟩ := phatLowVert_levels G hvb
      have hla : phatLowLv G (.edge e) = (G.col (G.edges e).1).val := rfl
      have hha : phatHighLv G (.edge e) = (G.col v).val + 1 := by
        dsimp [phatHighLv]; rw [hev]
      rw [hev] at hlt_a
      omega
  · exact absurd rfl hne

theorem phatElemLe_refl {k n mE : Nat} (G : ColoredGraph k n mE) (a : PhatElem k n mE) :
    phatElemLe G a a = true := by
  rw [phatElemLe_iff]
  cases a with
  | sep i  => exact .inl (Nat.le_refl _)
  | vert x => exact .inr (.inl ⟨x, rfl, rfl⟩)
  | edge e => exact .inr (.inr ⟨e, rfl, rfl⟩)

theorem phatElemLe_antisymm {k n mE : Nat} (G : ColoredGraph k n mE)
    {a b : PhatElem k n mE} (h1 : phatElemLe G a b = true) (h2 : phatElemLe G b a = true) :
    a = b := by
  by_cases hne : a = b
  · exact hne
  · have s1 := phatSumLv_lt_of_le_ne G hne h1
    have s2 := phatSumLv_lt_of_le_ne G (Ne.symm hne) h2
    omega

theorem phatElemLe_trans {k n mE : Nat} (G : ColoredGraph k n mE)
    {a b c : PhatElem k n mE} (h1 : phatElemLe G a b = true) (h2 : phatElemLe G b c = true) :
    phatElemLe G a c = true := by
  by_cases hab : a = b
  · subst hab; exact h2
  · by_cases hbc : b = c
    · subst hbc; exact h1
    · rw [phatElemLe_iff] at h1 h2 ⊢
      rcases h1 with hl1 | ⟨v, hva, hvb⟩ | ⟨_, rfl, rfl⟩
      · rcases h2 with hl2 | ⟨v', hvb', hvc'⟩ | ⟨_, rfl, rfl⟩
        · have := phatLowLv_le_highLv G b
          exact .inl (by omega)
        · obtain ⟨_, hlb⟩ := phatHighVert_levels G hvb'
          obtain ⟨hlc, _⟩ := phatLowVert_levels G hvc'
          exact .inl (by omega)
        · exact absurd rfl hbc
      · obtain ⟨hha, _⟩ := phatHighVert_levels G hva
        obtain ⟨_, hhb⟩ := phatLowVert_levels G hvb
        rcases h2 with hl2 | ⟨v', hvb', hvc'⟩ | ⟨_, rfl, rfl⟩
        · exact .inl (by omega)
        · cases b with
          | sep _ => cases hvb
          | vert w =>
            injection hvb with h1w; injection hvb' with h2w
            subst h1w; subst h2w
            exact .inr (.inl ⟨w, hva, hvc'⟩)
          | edge e =>
            injection hvb with h1e; injection hvb' with h2e
            have hlt := G.edge_lt e
            obtain ⟨hlc, _⟩ := phatLowVert_levels G hvc'
            rw [h1e, h2e] at hlt
            exact .inl (by omega)
        · exact absurd rfl hbc
      · exact absurd rfl hab

/-- Partial order `phatLe G` on `Fin (phatCard k n mE)` transported from `PhatElem`. -/
def phatLe {k n mE : Nat} (G : ColoredGraph k n mE)
    (c r : Fin (phatCard k n mE)) : Bool :=
  phatElemLe G (finToPhat c) (finToPhat r)

theorem phatLe_isPoset {k n mE : Nat} (G : ColoredGraph k n mE) : IsPoset (phatLe G) where
  refl := fun x => phatElemLe_refl G (finToPhat x)
  antisymm := fun x y h1 h2 => by
    have heq := phatElemLe_antisymm G h1 h2
    have := congrArg phatToFin heq
    rwa [phatToFin_finToPhat, phatToFin_finToPhat] at this
  trans := fun _ _ _ h1 h2 => phatElemLe_trans G h1 h2

/-- Top element `sep k` of $\widehat{P}(G)$ in `Fin (phatCard k n mE)`. -/
def phatTop {k n mE : Nat} : Fin (phatCard k n mE) :=
  phatToFin (.sep ⟨k, Nat.lt_succ_self k⟩)

theorem phatLe_top {k n mE : Nat} (G : ColoredGraph k n mE)
    (c : Fin (phatCard k n mE)) : phatLe G c phatTop = true := by
  dsimp only [phatLe, phatTop]
  rw [finToPhat_phatToFin, phatElemLe_iff]
  left
  exact phatHighLv_le_k G (finToPhat c)

private theorem min_lowLv_lt_succ {k n mE : Nat} (G : ColoredGraph k n mE)
    (x y : PhatElem k n mE) :
    Nat.min (phatLowLv G x) (phatLowLv G y) < k + 1 :=
  Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.lt_succ_of_le (phatLowLv_le_k G x))

/-- Closed-form binary greatest lower bound `phatElemInf G x y` in $\widehat{P}(G)$. -/
def phatElemInf {k n mE : Nat} (G : ColoredGraph k n mE)
    (x y : PhatElem k n mE) : PhatElem k n mE :=
  if phatElemLe G x y then x
  else if phatElemLe G y x then y
  else
    match phatLowVert G x with
    | some u =>
      if phatElemLe G (.vert u) y then .vert u
      else
        match phatLowVert G y with
        | some w =>
          if phatElemLe G (.vert w) x then .vert w
          else .sep ⟨Nat.min (phatLowLv G x) (phatLowLv G y), min_lowLv_lt_succ G x y⟩
        | none =>
          .sep ⟨Nat.min (phatLowLv G x) (phatLowLv G y), min_lowLv_lt_succ G x y⟩
    | none =>
      match phatLowVert G y with
      | some w =>
        if phatElemLe G (.vert w) x then .vert w
        else .sep ⟨Nat.min (phatLowLv G x) (phatLowLv G y), min_lowLv_lt_succ G x y⟩
      | none =>
        .sep ⟨Nat.min (phatLowLv G x) (phatLowLv G y), min_lowLv_lt_succ G x y⟩

private theorem vert_le_of_lowVert {k n mE : Nat} (G : ColoredGraph k n mE)
    {x : PhatElem k n mE} {u : Fin n} (h : phatLowVert G x = some u) :
    phatElemLe G (.vert u) x = true := by
  rw [phatElemLe_iff]
  exact .inr (.inl ⟨u, rfl, h⟩)

private theorem sep_lowLv_le {k n mE : Nat} (G : ColoredGraph k n mE)
    (x y : PhatElem k n mE) :
    let m : Fin (k + 1) := ⟨Nat.min (phatLowLv G x) (phatLowLv G y), min_lowLv_lt_succ G x y⟩
    phatElemLe G (.sep m) x = true ∧ phatElemLe G (.sep m) y = true := by
  intro m
  constructor
  · rw [phatElemLe_iff]; left; dsimp [phatHighLv, m]; exact Nat.min_le_left _ _
  · rw [phatElemLe_iff]; left; dsimp [phatHighLv, m]; exact Nat.min_le_right _ _

private theorem le_vert_of_highVert {k n mE : Nat} (G : ColoredGraph k n mE)
    {c : PhatElem k n mE} {u : Fin n} (h : phatHighVert G c = some u) :
    phatElemLe G c (.vert u) = true := by
  rw [phatElemLe_iff]
  exact .inr (.inl ⟨u, h, rfl⟩)

theorem phatElemInf_spec {k n mE : Nat} (G : ColoredGraph k n mE)
    (c x y : PhatElem k n mE) :
    phatElemLe G c (phatElemInf G x y) = (phatElemLe G c x && phatElemLe G c y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  -- Helper: any lower bound `g` of `x` and `y` automatically gives `(→)`.
  have hsound : ∀ g : PhatElem k n mE,
      phatElemLe G g x = true → phatElemLe G g y = true →
      phatElemLe G c g = true → phatElemLe G c x = true ∧ phatElemLe G c y = true :=
    fun g hgx hgy hcg => ⟨phatElemLe_trans G hcg hgx, phatElemLe_trans G hcg hgy⟩
  -- Helper: if `c ≤ x`, `c ≤ y`, `¬(x ≤ y)`, `¬(y ≤ x)`, classify how `c` lies below `x` and `y`.
  have hcomplete_incomp :
      phatElemLe G x y = false → phatElemLe G y x = false →
      phatElemLe G c x = true → phatElemLe G c y = true →
      ((∃ u : Fin n, phatLowVert G x = some u ∧ phatElemLe G (.vert u) y = true ∧
          phatElemLe G c (.vert u) = true) ∨
       (∃ w : Fin n, phatLowVert G y = some w ∧ phatElemLe G (.vert w) x = true ∧
          phatElemLe G c (.vert w) = true) ∨
       (phatHighLv G c ≤ Nat.min (phatLowLv G x) (phatLowLv G y))) := by
    intro hnxy hnyx hcx hcy
    have hcx_ne : c ≠ x := fun h => by subst h; rw [hcy] at hnxy; cases hnxy
    have hcy_ne : c ≠ y := fun h => by subst h; rw [hcx] at hnyx; cases hnyx
    rcases (phatElemLe_iff G c x).mp hcx with hlx | ⟨u, hcu, hxu⟩ | ⟨_, rfl, rfl⟩
    · rcases (phatElemLe_iff G c y).mp hcy with hly | ⟨w, hcw, hyw⟩ | ⟨_, rfl, rfl⟩
      · exact .inr (.inr (Nat.le_min.mpr ⟨hlx, hly⟩))
      · obtain ⟨hhc, _⟩ := phatHighVert_levels G hcw
        refine .inr (.inl ⟨w, hyw, ?_, le_vert_of_highVert G hcw⟩)
        rw [phatElemLe_iff]; left; dsimp [phatHighLv]; omega
      · exact absurd rfl hcy_ne
    · obtain ⟨hhc, _⟩ := phatHighVert_levels G hcu
      refine .inl ⟨u, hxu, ?_, le_vert_of_highVert G hcu⟩
      rcases (phatElemLe_iff G c y).mp hcy with hly | ⟨w, hcw, hyw⟩ | ⟨_, rfl, rfl⟩
      · rw [phatElemLe_iff]; left; dsimp [phatHighLv]; omega
      · have huw : u = w := by rw [hcu] at hcw; injection hcw
        subst huw
        exact vert_le_of_lowVert G hyw
      · exact absurd rfl hcy_ne
    · exact absurd rfl hcx_ne
  dsimp only [phatElemInf]
  by_cases hxy : phatElemLe G x y = true
  · rw [if_pos hxy]
    exact ⟨hsound x (phatElemLe_refl G x) hxy, fun ⟨hcx, _⟩ => hcx⟩
  · rw [if_neg hxy]
    have hnxy : phatElemLe G x y = false := Bool.eq_false_iff.mpr hxy
    by_cases hyx : phatElemLe G y x = true
    · rw [if_pos hyx]
      exact ⟨hsound y hyx (phatElemLe_refl G y), fun ⟨_, hcy⟩ => hcy⟩
    · rw [if_neg hyx]
      have hnyx : phatElemLe G y x = false := Bool.eq_false_iff.mpr hyx
      have hsep := sep_lowLv_le G x y
      cases hx_lv : phatLowVert G x with
      | some u =>
        by_cases huy : phatElemLe G (.vert u) y = true
        · dsimp only; rw [if_pos huy]
          refine ⟨hsound (.vert u) (vert_le_of_lowVert G hx_lv) huy, fun ⟨hcx, hcy⟩ => ?_⟩
          rcases hcomplete_incomp hnxy hnyx hcx hcy with
            ⟨u', hxu', _, hcu'⟩ | ⟨w, hyw, hwx, hcw⟩ | hmin
          · rw [hx_lv] at hxu'; injection hxu' with huu'; subst huu'; exact hcu'
          · obtain ⟨hlx_eq, _⟩ := phatLowVert_levels G hx_lv
            obtain ⟨hly_eq, _⟩ := phatLowVert_levels G hyw
            rcases (phatElemLe_iff G (.vert u) y).mp huy with hl_uy | ⟨v1, hv1a, hv1b⟩ | ⟨_, h, _⟩
            · rcases (phatElemLe_iff G (.vert w) x).mp hwx with hl_wx | ⟨v2, hv2a, hv2b⟩ | ⟨_, h, _⟩
              · dsimp [phatHighLv] at hl_uy hl_wx; omega
              · injection hv2a with h1; rw [hx_lv] at hv2b; injection hv2b with h2
                subst h1; subst h2; exact hcw
              · cases h
            · injection hv1a with h1; rw [hyw] at hv1b; injection hv1b with h2
              subst h1; subst h2; exact hcw
            · cases h
          · obtain ⟨hlx_eq, _⟩ := phatLowVert_levels G hx_lv
            rw [phatElemLe_iff]; left
            have : phatHighLv G c ≤ phatLowLv G x := Nat.le_trans hmin (Nat.min_le_left _ _)
            dsimp [phatLowLv]; omega
        · dsimp only; rw [if_neg huy]
          cases hy_lv : phatLowVert G y with
          | some w =>
            by_cases hwx : phatElemLe G (.vert w) x = true
            · dsimp only; rw [if_pos hwx]
              refine ⟨hsound (.vert w) hwx (vert_le_of_lowVert G hy_lv), fun ⟨hcx, hcy⟩ => ?_⟩
              rcases hcomplete_incomp hnxy hnyx hcx hcy with
                ⟨u', hxu', hu'y, _⟩ | ⟨w', hyw', _, hcw'⟩ | hmin
              · rw [hx_lv] at hxu'; injection hxu' with huu'; subst huu'; exact absurd hu'y huy
              · rw [hy_lv] at hyw'; injection hyw' with hww'; subst hww'; exact hcw'
              · obtain ⟨hly_eq, _⟩ := phatLowVert_levels G hy_lv
                rw [phatElemLe_iff]; left
                have : phatHighLv G c ≤ phatLowLv G y := Nat.le_trans hmin (Nat.min_le_right _ _)
                dsimp [phatLowLv]; omega
            · dsimp only; rw [if_neg hwx]
              refine ⟨hsound _ hsep.1 hsep.2, fun ⟨hcx, hcy⟩ => ?_⟩
              rcases hcomplete_incomp hnxy hnyx hcx hcy with
                ⟨u', hxu', hu'y, _⟩ | ⟨w', hyw', hw'x, _⟩ | hmin
              · rw [hx_lv] at hxu'; injection hxu' with huu'; subst huu'; exact absurd hu'y huy
              · rw [hy_lv] at hyw'; injection hyw' with hww'; subst hww'; exact absurd hw'x hwx
              · rw [phatElemLe_iff]; left; exact hmin
          | none =>
            dsimp only
            refine ⟨hsound _ hsep.1 hsep.2, fun ⟨hcx, hcy⟩ => ?_⟩
            rcases hcomplete_incomp hnxy hnyx hcx hcy with
              ⟨u', hxu', hu'y, _⟩ | ⟨w', hyw', _, _⟩ | hmin
            · rw [hx_lv] at hxu'; injection hxu' with huu'; subst huu'; exact absurd hu'y huy
            · rw [hy_lv] at hyw'; cases hyw'
            · rw [phatElemLe_iff]; left; exact hmin
      | none =>
        cases hy_lv : phatLowVert G y with
        | some w =>
          by_cases hwx : phatElemLe G (.vert w) x = true
          · dsimp only; rw [if_pos hwx]
            refine ⟨hsound (.vert w) hwx (vert_le_of_lowVert G hy_lv), fun ⟨hcx, hcy⟩ => ?_⟩
            rcases hcomplete_incomp hnxy hnyx hcx hcy with
              ⟨_, hxu', _, _⟩ | ⟨w', hyw', _, hcw'⟩ | hmin
            · rw [hx_lv] at hxu'; cases hxu'
            · rw [hy_lv] at hyw'; injection hyw' with hww'; subst hww'; exact hcw'
            · obtain ⟨hly_eq, _⟩ := phatLowVert_levels G hy_lv
              rw [phatElemLe_iff]; left
              have : phatHighLv G c ≤ phatLowLv G y := Nat.le_trans hmin (Nat.min_le_right _ _)
              dsimp [phatLowLv]; omega
          · dsimp only; rw [if_neg hwx]
            refine ⟨hsound _ hsep.1 hsep.2, fun ⟨hcx, hcy⟩ => ?_⟩
            rcases hcomplete_incomp hnxy hnyx hcx hcy with
              ⟨_, hxu', _, _⟩ | ⟨w', hyw', hw'x, _⟩ | hmin
            · rw [hx_lv] at hxu'; cases hxu'
            · rw [hy_lv] at hyw'; injection hyw' with hww'; subst hww'; exact absurd hw'x hwx
            · rw [phatElemLe_iff]; left; exact hmin
        | none =>
          dsimp only
          refine ⟨hsound _ hsep.1 hsep.2, fun ⟨hcx, hcy⟩ => ?_⟩
          rcases hcomplete_incomp hnxy hnyx hcx hcy with
            ⟨_, hxu', _, _⟩ | ⟨_, hyw', _, _⟩ | hmin
          · rw [hx_lv] at hxu'; cases hxu'
          · rw [hy_lv] at hyw'; cases hyw'
          · rw [phatElemLe_iff]; left; exact hmin

/-- Binary meet `phatInf G` on `Fin (phatCard k n mE)`. -/
def phatInf {k n mE : Nat} (G : ColoredGraph k n mE)
    (x y : Fin (phatCard k n mE)) : Fin (phatCard k n mE) :=
  phatToFin (phatElemInf G (finToPhat x) (finToPhat y))

theorem phatInf_spec {k n mE : Nat} (G : ColoredGraph k n mE)
    (c x y : Fin (phatCard k n mE)) :
    phatLe G c (phatInf G x y) = (phatLe G c x && phatLe G c y) := by
  dsimp only [phatLe, phatInf]
  rw [finToPhat_phatToFin]
  exact phatElemInf_spec G (finToPhat c) (finToPhat x) (finToPhat y)

/-- Every separator `sep i` is comparable in $\widehat{P}(G)$ to every vertex `vert v` and every
distinct separator `sep j`. -/
private theorem sep_comp_vert {k n mE : Nat} (G : ColoredGraph k n mE)
    (i : Fin (k + 1)) (v : Fin n) :
    posetComp (phatLe G) (phatToFin (.sep i)) (phatToFin (.vert v)) = true := by
  dsimp only [posetComp]
  rw [Bool.or_eq_true, posetLt_iff, posetLt_iff]
  have hne : phatToFin (mE := mE) (.sep i) ≠ phatToFin (.vert v) :=
    fun h => by have := phatToFin_inj h; cases this
  by_cases hle : i.val ≤ (G.col v).val
  · left
    refine ⟨?_, hne⟩
    dsimp only [phatLe]
    rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
    exact .inl hle
  · right
    refine ⟨?_, hne.symm⟩
    dsimp only [phatLe]
    rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
    left; dsimp [phatHighLv, phatLowLv]; omega

private theorem sep_comp_sep {k n mE : Nat} (G : ColoredGraph k n mE)
    {i j : Fin (k + 1)} (hne : phatToFin (n := n) (mE := mE) (.sep i) ≠ phatToFin (.sep j)) :
    posetComp (phatLe G) (phatToFin (.sep i)) (phatToFin (.sep j)) = true := by
  dsimp only [posetComp]
  rw [Bool.or_eq_true, posetLt_iff, posetLt_iff]
  by_cases hle : i.val ≤ j.val
  · left
    refine ⟨?_, hne⟩
    dsimp only [phatLe]
    rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
    exact .inl hle
  · right
    refine ⟨?_, hne.symm⟩
    dsimp only [phatLe]
    rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
    left; dsimp [phatHighLv, phatLowLv]; omega

private theorem vert_edge_dirCover {k n mE : Nat} (G : ColoredGraph k n mE) (e : Fin mE) :
    posetDirCover (phatLe G) (phatToFin (.vert (G.edges e).1)) (phatToFin (.edge e)) = true := by
  rw [posetDirCover_iff]
  refine ⟨?_, fun z ⟨hxz, hzy⟩ => ?_⟩
  · rw [posetLt_iff]
    refine ⟨?_, fun h => by have := phatToFin_inj h; cases this⟩
    dsimp only [phatLe]
    rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
    exact .inr (.inl ⟨(G.edges e).1, rfl, rfl⟩)
  · rw [posetLt_iff] at hxz hzy
    obtain ⟨hle1, hne1⟩ := hxz
    obtain ⟨hle2, hne2⟩ := hzy
    dsimp only [phatLe] at hle1 hle2
    rw [finToPhat_phatToFin] at hle1 hle2
    have ha_ne_v : finToPhat z ≠ .vert (G.edges e).1 := fun h => hne1 (by
      have := congrArg phatToFin h; rw [phatToFin_finToPhat] at this; exact this.symm)
    have ha_ne_e : finToPhat z ≠ .edge e := fun h => hne2 (by
      have := congrArg phatToFin h; rw [phatToFin_finToPhat] at this; exact this)
    generalize ha : finToPhat z = a at hle1 hle2 ha_ne_v ha_ne_e
    rcases (phatElemLe_iff G a (.edge e)).mp hle2 with hl2 | ⟨w, haw, hew⟩ | ⟨e', hae, hee'⟩
    · have hla := phatLowLv_le_highLv G a
      change phatHighLv G a ≤ (G.col (G.edges e).1).val at hl2
      rcases (phatElemLe_iff G (.vert (G.edges e).1) a).mp hle1 with hl1 | ⟨w', hv1, hav1⟩ | ⟨_, h, _⟩
      · change (G.col (G.edges e).1).val + 1 ≤ phatLowLv G a at hl1; omega
      · injection hv1 with hw'; subst hw'
        obtain ⟨_, hha⟩ := phatLowVert_levels G hav1
        omega
      · cases h
    · dsimp [phatLowVert] at hew; injection hew with hwu; subst hwu
      cases a with
      | sep _ => cases haw
      | vert x => injection haw with hxu; subst hxu; exact ha_ne_v rfl
      | edge e' =>
        dsimp [phatHighVert] at haw; injection haw with he'u
        have hlt' := G.edge_lt e'
        rcases (phatElemLe_iff G (.vert (G.edges e).1) (.edge e')).mp hle1 with
          hl1 | ⟨w', hv1, he'1⟩ | ⟨_, h, _⟩
        · dsimp [phatHighLv, phatLowLv] at hl1; rw [he'u] at hlt'; omega
        · injection hv1 with hw'; subst hw'
          dsimp [phatLowVert] at he'1; injection he'1 with hu_eq
          rw [hu_eq, he'u] at hlt'; omega
        · cases h
    · injection hee' with he_eq; subst he_eq
      exact ha_ne_e hae

private theorem edge_vert_dirCover {k n mE : Nat} (G : ColoredGraph k n mE) (e : Fin mE) :
    posetDirCover (phatLe G) (phatToFin (.edge e)) (phatToFin (.vert (G.edges e).2)) = true := by
  rw [posetDirCover_iff]
  refine ⟨?_, fun z ⟨hxz, hzy⟩ => ?_⟩
  · rw [posetLt_iff]
    refine ⟨?_, fun h => by have := phatToFin_inj h; cases this⟩
    dsimp only [phatLe]
    rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
    exact .inr (.inl ⟨(G.edges e).2, rfl, rfl⟩)
  · rw [posetLt_iff] at hxz hzy
    obtain ⟨hle1, hne1⟩ := hxz
    obtain ⟨hle2, hne2⟩ := hzy
    dsimp only [phatLe] at hle1 hle2
    rw [finToPhat_phatToFin] at hle1 hle2
    have ha_ne_e : finToPhat z ≠ .edge e := fun h => hne1 (by
      have := congrArg phatToFin h; rw [phatToFin_finToPhat] at this; exact this.symm)
    have ha_ne_v : finToPhat z ≠ .vert (G.edges e).2 := fun h => hne2 (by
      have := congrArg phatToFin h; rw [phatToFin_finToPhat] at this; exact this)
    generalize ha : finToPhat z = a at hle1 hle2 ha_ne_e ha_ne_v
    rcases (phatElemLe_iff G (.edge e) a).mp hle1 with hl1 | ⟨w, hew, haw⟩ | ⟨e', hee', hae⟩
    · have hla := phatLowLv_le_highLv G a
      change (G.col (G.edges e).2).val + 1 ≤ phatLowLv G a at hl1
      rcases (phatElemLe_iff G a (.vert (G.edges e).2)).mp hle2 with hl2 | ⟨w', haw', hv2⟩ | ⟨_, _, h⟩
      · change phatHighLv G a ≤ (G.col (G.edges e).2).val at hl2; omega
      · injection hv2 with hw'; subst hw'
        obtain ⟨_, hla'⟩ := phatHighVert_levels G haw'
        omega
      · cases h
    · dsimp [phatHighVert] at hew; injection hew with hwv; subst hwv
      cases a with
      | sep _ => cases haw
      | vert y => injection haw with hyv; subst hyv; exact ha_ne_v rfl
      | edge e' =>
        dsimp [phatLowVert] at haw; injection haw with he'v
        have hlt' := G.edge_lt e'
        rcases (phatElemLe_iff G (.edge e') (.vert (G.edges e).2)).mp hle2 with
          hl2 | ⟨w', he'2, hv2⟩ | ⟨_, _, h⟩
        · dsimp [phatHighLv, phatLowLv] at hl2; rw [he'v] at hlt'; omega
        · injection hv2 with hw'; subst hw'
          dsimp [phatHighVert] at he'2; injection he'2 with hv_eq
          rw [he'v, hv_eq] at hlt'; omega
        · cases h
    · injection hee' with he_eq; subst he_eq
      exact ha_ne_e hae

private theorem vert_sep_dirCover {k n mE : Nat} (G : ColoredGraph k n mE) (u : Fin n) :
    let sp : Fin (k + 1) := ⟨(G.col u).val + 1, by have := (G.col u).isLt; omega⟩
    posetDirCover (phatLe G) (phatToFin (.vert u)) (phatToFin (.sep sp)) = true := by
  intro sp
  rw [posetDirCover_iff]
  refine ⟨?_, fun z ⟨hxz, hzy⟩ => ?_⟩
  · rw [posetLt_iff]
    refine ⟨?_, fun h => by have := phatToFin_inj h; cases this⟩
    dsimp only [phatLe]
    rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
    left; dsimp [phatHighLv, phatLowLv, sp]; exact Nat.le_refl _
  · rw [posetLt_iff] at hxz hzy
    obtain ⟨hle1, hne1⟩ := hxz
    obtain ⟨hle2, hne2⟩ := hzy
    dsimp only [phatLe] at hle1 hle2
    rw [finToPhat_phatToFin] at hle1 hle2
    have ha_ne_u : finToPhat z ≠ .vert u := fun h => hne1 (by
      have := congrArg phatToFin h; rw [phatToFin_finToPhat] at this; exact this.symm)
    have ha_ne_sp : finToPhat z ≠ .sep sp := fun h => hne2 (by
      have := congrArg phatToFin h; rw [phatToFin_finToPhat] at this; exact this)
    generalize ha : finToPhat z = a at hle1 hle2 ha_ne_u ha_ne_sp
    have hl2 : phatHighLv G a ≤ (G.col u).val + 1 := by
      rcases (phatElemLe_iff G a (.sep sp)).mp hle2 with hl | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact hl
      · cases h
      · cases h
    rcases (phatElemLe_iff G (.vert u) a).mp hle1 with hl1 | ⟨w, hwu, haw⟩ | ⟨_, h, _⟩
    · dsimp [phatHighLv] at hl1
      have hla := phatLowLv_le_highLv G a
      have ha_eq : phatLowLv G a = phatHighLv G a := by omega
      have hval_eq : phatLowLv G a = (G.col u).val + 1 := by omega
      cases a with
      | vert x => dsimp [phatLowLv, phatHighLv] at ha_eq; omega
      | edge e => have := G.edge_lt e; dsimp [phatLowLv, phatHighLv] at ha_eq; omega
      | sep i =>
        dsimp [phatLowLv] at hval_eq
        exact ha_ne_sp (congrArg PhatElem.sep (Fin.ext hval_eq))
    · injection hwu with hwu'; subst hwu'
      cases a with
      | sep _ => cases haw
      | vert x => injection haw with hxu; subst hxu; exact ha_ne_u rfl
      | edge e =>
        dsimp [phatLowVert] at haw; injection haw with heu
        have hlt := G.edge_lt e
        dsimp [phatHighLv] at hl2
        rw [heu] at hlt; omega
    · cases h

/-- Any strict comparability `a < b` in $\widehat{P}(G)$ where neither `a` nor `b` is a separator
and `(a, b)` is neither `(.vert u_e, .edge e)` nor `(.edge e, .vert v_e)` has an intervening
separator `sep (phatHighLv G a)`, hence is **not** a Hasse cover edge. -/
private theorem nonSep_dirCover_endpoints {k n mE : Nat} (G : ColoredGraph k n mE)
    {x y : Fin (phatCard k n mE)} (hcov : posetDirCover (phatLe G) x y = true) :
    (∃ i, finToPhat x = .sep i) ∨ (∃ j, finToPhat y = .sep j) ∨
    (∃ e, finToPhat x = .vert (G.edges e).1 ∧ finToPhat y = .edge e) ∨
    (∃ e, finToPhat x = .edge e ∧ finToPhat y = .vert (G.edges e).2) := by
  rw [posetDirCover_iff] at hcov
  obtain ⟨hlt, hno⟩ := hcov
  rw [posetLt_iff] at hlt
  obtain ⟨hle, hne⟩ := hlt
  have ha_ne_b : finToPhat x ≠ finToPhat y := fun h => hne (by
    have := congrArg phatToFin h; rwa [phatToFin_finToPhat, phatToFin_finToPhat] at this)
  cases hx : finToPhat x with
  | sep i => exact .inl ⟨i, rfl⟩
  | vert u =>
    cases hy : finToPhat y with
    | sep j => exact .inr (.inl ⟨j, rfl⟩)
    | vert v =>
      exfalso
      dsimp only [phatLe] at hle; rw [hx, hy] at hle ha_ne_b
      rcases (phatElemLe_iff G (.vert u) (.vert v)).mp hle with hl | ⟨w, h1, h2⟩ | ⟨_, h, _⟩
      · let sp : Fin (k + 1) := ⟨(G.col u).val + 1, by have := (G.col u).isLt; omega⟩
        apply hno (phatToFin (.sep sp))
        rw [posetLt_iff, posetLt_iff]
        dsimp [phatHighLv, phatLowLv] at hl
        refine ⟨⟨?_, fun h => by rw [h, finToPhat_phatToFin] at hx; cases hx⟩,
                ⟨?_, fun h => by rw [← h, finToPhat_phatToFin] at hy; cases hy⟩⟩
        · dsimp only [phatLe]; rw [hx, finToPhat_phatToFin, phatElemLe_iff]; left; exact Nat.le_refl _
        · dsimp only [phatLe]; rw [finToPhat_phatToFin, hy, phatElemLe_iff]; left; exact hl
      · injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'; exact ha_ne_b rfl
      · cases h
    | edge e =>
      dsimp only [phatLe] at hle; rw [hx, hy] at hle
      rcases (phatElemLe_iff G (.vert u) (.edge e)).mp hle with hl | ⟨w, h1, h2⟩ | ⟨_, h, _⟩
      · exfalso
        let sp : Fin (k + 1) := ⟨(G.col u).val + 1, by have := (G.col u).isLt; omega⟩
        apply hno (phatToFin (.sep sp))
        rw [posetLt_iff, posetLt_iff]
        dsimp [phatHighLv, phatLowLv] at hl
        refine ⟨⟨?_, fun h => by rw [h, finToPhat_phatToFin] at hx; cases hx⟩,
                ⟨?_, fun h => by rw [← h, finToPhat_phatToFin] at hy; cases hy⟩⟩
        · dsimp only [phatLe]; rw [hx, finToPhat_phatToFin, phatElemLe_iff]; left; exact Nat.le_refl _
        · dsimp only [phatLe]; rw [finToPhat_phatToFin, hy, phatElemLe_iff]; left; exact hl
      · injection h1 with h1'; dsimp [phatLowVert] at h2; injection h2 with h2'
        subst h1'; exact .inr (.inr (.inl ⟨e, h2' ▸ rfl, rfl⟩))
      · cases h
  | edge e₁ =>
    cases hy : finToPhat y with
    | sep j => exact .inr (.inl ⟨j, rfl⟩)
    | vert v =>
      dsimp only [phatLe] at hle; rw [hx, hy] at hle
      rcases (phatElemLe_iff G (.edge e₁) (.vert v)).mp hle with hl | ⟨w, h1, h2⟩ | ⟨_, _, h⟩
      · exfalso
        let sp : Fin (k + 1) := ⟨(G.col (G.edges e₁).2).val + 1,
          by have := (G.col (G.edges e₁).2).isLt; omega⟩
        apply hno (phatToFin (.sep sp))
        rw [posetLt_iff, posetLt_iff]
        dsimp [phatHighLv, phatLowLv] at hl
        refine ⟨⟨?_, fun h => by rw [h, finToPhat_phatToFin] at hx; cases hx⟩,
                ⟨?_, fun h => by rw [← h, finToPhat_phatToFin] at hy; cases hy⟩⟩
        · dsimp only [phatLe]; rw [hx, finToPhat_phatToFin, phatElemLe_iff]; left; exact Nat.le_refl _
        · dsimp only [phatLe]; rw [finToPhat_phatToFin, hy, phatElemLe_iff]; left; exact hl
      · dsimp [phatHighVert] at h1; injection h1 with h1'; injection h2 with h2'
        subst h2'; exact .inr (.inr (.inr ⟨e₁, rfl, h1' ▸ rfl⟩))
      · cases h
    | edge e₂ =>
      exfalso
      dsimp only [phatLe] at hle; rw [hx, hy] at hle ha_ne_b
      rcases (phatElemLe_iff G (.edge e₁) (.edge e₂)).mp hle with hl | ⟨w, h1, h2⟩ | ⟨_, h1, h2⟩
      · let sp : Fin (k + 1) := ⟨(G.col (G.edges e₁).2).val + 1,
          by have := (G.col (G.edges e₁).2).isLt; omega⟩
        apply hno (phatToFin (.sep sp))
        rw [posetLt_iff, posetLt_iff]
        dsimp [phatHighLv, phatLowLv] at hl
        refine ⟨⟨?_, fun h => by rw [h, finToPhat_phatToFin] at hx; cases hx⟩,
                ⟨?_, fun h => by rw [← h, finToPhat_phatToFin] at hy; cases hy⟩⟩
        · dsimp only [phatLe]; rw [hx, finToPhat_phatToFin, phatElemLe_iff]; left; exact Nat.le_refl _
        · dsimp only [phatLe]; rw [finToPhat_phatToFin, hy, phatElemLe_iff]; left; exact hl
      · dsimp [phatHighVert] at h1; dsimp [phatLowVert] at h2
        injection h1 with h1'; injection h2 with h2'
        apply hno (phatToFin (.vert w))
        rw [posetLt_iff, posetLt_iff]
        refine ⟨⟨?_, fun h => by rw [h, finToPhat_phatToFin] at hx; cases hx⟩,
                ⟨?_, fun h => by rw [← h, finToPhat_phatToFin] at hy; cases hy⟩⟩
        · dsimp only [phatLe]; rw [hx, finToPhat_phatToFin, phatElemLe_iff]
          exact .inr (.inl ⟨w, h1' ▸ rfl, rfl⟩)
        · dsimp only [phatLe]; rw [finToPhat_phatToFin, hy, phatElemLe_iff]
          exact .inr (.inl ⟨w, rfl, h2' ▸ rfl⟩)
      · injection h1 with h1'; injection h2 with h2'
        subst h1'; subst h2'; exact ha_ne_b rfl

/-- **Stage 5 Exactness (`coloredGraph_tcg_iff_phat_posetChainBags`)**:
A properly `k`-colored graph `G` admits a properly colored rooted bag-tree decomposition
(`HasTreeBagDecomp G.adj (nonMonoGraph G.col)`) if and only if $\widehat{P}(G)$ admits poset chain
bags (`PosetChainBags (phatLe G)`). -/
theorem coloredGraph_tcg_iff_phat_posetChainBags {k n mE : Nat} (G : ColoredGraph k n mE) :
    HasTreeBagDecomp G.adj (nonMonoGraph G.col) ↔ PosetChainBags (phatLe G) := by
  rw [hasTreeBagDecomp_iff_hasPEOSandwich, posetChainBags_iff_peo]
  let q := phatCard k n mE
  constructor
  · -- Forward: lift PEO `(D_G, pos_G)` on `Fin n` to `(D_P, pos_P)` on `Fin q`!
    rintro ⟨D_G, pos_G, ⟨hirrG, hsymG, hinjG, hsimpG⟩, hcovG, hsubG⟩
    let maxPosG : Nat := (finList n).foldr (fun u acc => Nat.max (pos_G u) acc) 0 + 1
    have hposG_lt : ∀ u : Fin n, pos_G u < maxPosG := by
      intro u
      have hle : ∀ l : List (Fin n), u ∈ l →
          pos_G u ≤ l.foldr (fun x acc => Nat.max (pos_G x) acc) 0 := by
        intro l hl
        induction l with
        | nil => nomatch hl
        | cons x xs ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hl with rfl | hxs
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)
      have := hle (finList n) (mem_finList u)
      dsimp only [maxPosG]; omega
    let pos_P (x : Fin q) : Nat :=
      match finToPhat x with
      | .edge e => e.val
      | .vert v => mE + pos_G v
      | .sep i  => mE + maxPosG + i.val
    let D_P (x y : Fin q) : Bool :=
      if x = y then false
      else
        match finToPhat x, finToPhat y with
        | .sep _, _ => posetComp (phatLe G) x y
        | _, .sep _ => posetComp (phatLe G) x y
        | .vert u, .vert v => D_G u v
        | .edge e, .vert v => decide (v = (G.edges e).1 ∨ v = (G.edges e).2)
        | .vert v, .edge e => decide (v = (G.edges e).1 ∨ v = (G.edges e).2)
        | .edge _, .edge _ => false
    have hDP_irrefl : ∀ x : Fin q, D_P x x = false := fun x => by simp [D_P]
    have hDP_symm : ∀ x y : Fin q, D_P x y = D_P y x := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hyx : y ≠ x := Ne.symm hxy
        dsimp only [D_P]
        rw [if_neg hxy, if_neg hyx]
        cases finToPhat x <;> cases finToPhat y <;>
          simp [posetComp_symm, hsymG]
    have hposP_inj : ∀ x y : Fin q, pos_P x = pos_P y → x = y := by
      intro x y heq
      dsimp only [pos_P] at heq
      have hsame : finToPhat x = finToPhat y := by
        cases hx : finToPhat x with
        | sep i =>
          cases hy : finToPhat y with
          | sep j  => rw [hx, hy] at heq; dsimp only at heq; exact congrArg PhatElem.sep (Fin.ext (by omega))
          | vert v => rw [hx, hy] at heq; dsimp only at heq; have := hposG_lt v; omega
          | edge e => rw [hx, hy] at heq; dsimp only at heq; have := e.isLt; omega
        | vert u =>
          cases hy : finToPhat y with
          | sep j  => rw [hx, hy] at heq; dsimp only at heq; have := hposG_lt u; omega
          | vert v => rw [hx, hy] at heq; dsimp only at heq; exact congrArg PhatElem.vert (hinjG u v (by omega))
          | edge e => rw [hx, hy] at heq; dsimp only at heq; have := e.isLt; omega
        | edge e₁ =>
          cases hy : finToPhat y with
          | sep j   => rw [hx, hy] at heq; dsimp only at heq; have := e₁.isLt; omega
          | vert v  => rw [hx, hy] at heq; dsimp only at heq; have := e₁.isLt; omega
          | edge e₂ => rw [hx, hy] at heq; dsimp only at heq; exact congrArg PhatElem.edge (Fin.ext heq)
      have := congrArg phatToFin hsame
      rwa [phatToFin_finToPhat, phatToFin_finToPhat] at this
    -- Helper: `D_P` between a separator and any vertex (or distinct separator) is ALWAYS `true`!
    have hDP_sep_vert : ∀ (x y : Fin q) (i : Fin (k + 1)) (v : Fin n),
        finToPhat x = .sep i → finToPhat y = .vert v → D_P x y = true := by
      intro x y i v hx hy
      have hne : x ≠ y := fun h => by subst h; rw [hx] at hy; cases hy
      have hxc : x = phatToFin (.sep i) := by rw [← hx, phatToFin_finToPhat]
      have hyc : y = phatToFin (.vert v) := by rw [← hy, phatToFin_finToPhat]
      dsimp only [D_P]
      rw [if_neg hne, hx, hy]
      dsimp only
      rw [hxc, hyc]
      exact sep_comp_vert G i v
    have hDP_sep_sep : ∀ (x y : Fin q) (i j : Fin (k + 1)),
        x ≠ y → finToPhat x = .sep i → finToPhat y = .sep j → D_P x y = true := by
      intro x y i j hne hx hy
      have hxc : x = phatToFin (.sep i) := by rw [← hx, phatToFin_finToPhat]
      have hyc : y = phatToFin (.sep j) := by rw [← hy, phatToFin_finToPhat]
      dsimp only [D_P]
      rw [if_neg hne, hx, hy]
      dsimp only
      rw [hxc, hyc]
      exact sep_comp_sep G (by rwa [← hxc, ← hyc])
    refine ⟨D_P, pos_P, ⟨hDP_irrefl, hDP_symm, hposP_inj, ?_⟩, ?_, ?_⟩
    · -- `IsPEO` simpliciality of `(D_P, pos_P)`!
      intro v u w hvu hvw hp_vu hp_vw huw
      have hne_vu : v ≠ u := fun h => by subst h; rw [hDP_irrefl] at hvu; cases hvu
      have hne_vw : v ≠ w := fun h => by subst h; rw [hDP_irrefl] at hvw; cases hvw
      cases hv : finToPhat v with
      | sep iv =>
        -- Higher neighbors of `sep iv` must ALSO be `sep`!
        dsimp only [pos_P] at hp_vu hp_vw
        rw [hv] at hp_vu hp_vw
        cases hu : finToPhat u with
        | vert uu =>
          rw [hu] at hp_vu; have := hposG_lt uu; dsimp only at hp_vu; omega
        | edge eu =>
          rw [hu] at hp_vu; have := eu.isLt; dsimp only at hp_vu; omega
        | sep iu =>
          cases hw : finToPhat w with
          | vert uw =>
            rw [hw] at hp_vw; have := hposG_lt uw; dsimp only at hp_vw; omega
          | edge ew =>
            rw [hw] at hp_vw; have := ew.isLt; dsimp only at hp_vw; omega
          | sep iw =>
            exact hDP_sep_sep u w iu iw huw hu hw
      | vert xv =>
        -- Higher neighbors of `vert xv` are either higher `vert`s or `sep`s (`never edge`!).
        dsimp only [pos_P] at hp_vu hp_vw
        rw [hv] at hp_vu hp_vw
        cases hu : finToPhat u with
        | edge eu =>
          rw [hu] at hp_vu; have := eu.isLt; dsimp only at hp_vu; omega
        | sep iu =>
          cases hw : finToPhat w with
          | edge ew =>
            rw [hw] at hp_vw; have := ew.isLt; dsimp only at hp_vw; omega
          | sep iw => exact hDP_sep_sep u w iu iw huw hu hw
          | vert xw => exact hDP_sep_vert u w iu xw hu hw
        | vert xu =>
          cases hw : finToPhat w with
          | edge ew =>
            rw [hw] at hp_vw; have := ew.isLt; dsimp only at hp_vw; omega
          | sep iw =>
            rw [hDP_symm]
            exact hDP_sep_vert w u iw xu hw hu
          | vert xw =>
            have hxu_ne_xw : xu ≠ xw := fun h => huw (by
              have hc : finToPhat u = finToPhat w := by rw [hu, hw, h]
              have := congrArg phatToFin hc
              rwa [phatToFin_finToPhat, phatToFin_finToPhat] at this)
            have hd_vu : D_G xv xu = true := by
              dsimp only [D_P] at hvu; rw [if_neg hne_vu, hv, hu] at hvu; exact hvu
            have hd_vw : D_G xv xw = true := by
              dsimp only [D_P] at hvw; rw [if_neg hne_vw, hv, hw] at hvw; exact hvw
            rw [hu] at hp_vu; rw [hw] at hp_vw
            dsimp only at hp_vu hp_vw
            dsimp only [D_P]
            rw [if_neg huw, hu, hw]
            exact hsimpG xv xu xw hd_vu hd_vw (by omega) (by omega) hxu_ne_xw
      | edge ev =>
        -- Neighbors of `edge ev` in `D_P` are ONLY `{vert u_e, vert v_e}` and `sep`s!
        cases hu : finToPhat u with
        | edge eu =>
          dsimp only [D_P] at hvu; rw [if_neg hne_vu, hv, hu] at hvu; cases hvu
        | sep iu =>
          cases hw : finToPhat w with
          | edge ew =>
            dsimp only [D_P] at hvw; rw [if_neg hne_vw, hv, hw] at hvw; cases hvw
          | sep iw => exact hDP_sep_sep u w iu iw huw hu hw
          | vert xw => exact hDP_sep_vert u w iu xw hu hw
        | vert xu =>
          cases hw : finToPhat w with
          | edge ew =>
            dsimp only [D_P] at hvw; rw [if_neg hne_vw, hv, hw] at hvw; cases hvw
          | sep iw =>
            rw [hDP_symm]
            exact hDP_sep_vert w u iw xu hw hu
          | vert xw =>
            have hxu_ne_xw : xu ≠ xw := fun h => huw (by
              have hc : finToPhat u = finToPhat w := by rw [hu, hw, h]
              have := congrArg phatToFin hc
              rwa [phatToFin_finToPhat, phatToFin_finToPhat] at this)
            have hmem_u : xu = (G.edges ev).1 ∨ xu = (G.edges ev).2 := by
              dsimp only [D_P] at hvu; rw [if_neg hne_vu, hv, hu] at hvu
              simpa using hvu
            have hmem_w : xw = (G.edges ev).1 ∨ xw = (G.edges ev).2 := by
              dsimp only [D_P] at hvw; rw [if_neg hne_vw, hv, hw] at hvw
              simpa using hvw
            have hadj_ev := G.edge_adj ev
            dsimp only [D_P]
            rw [if_neg huw, hu, hw]
            dsimp only
            rcases hmem_u with rfl | rfl <;> rcases hmem_w with rfl | rfl
            · exact absurd rfl hxu_ne_xw
            · exact hcovG _ _ hxu_ne_xw hadj_ev
            · exact hcovG _ _ hxu_ne_xw (by rw [G.adj_symm]; exact hadj_ev)
            · exact absurd rfl hxu_ne_xw
    · -- Cover containment: `posetCover (phatLe G) x y = true → D_P x y = true`!
      intro x y hne hcov
      have hdir_imp : ∀ a b : Fin q, a ≠ b → posetDirCover (phatLe G) a b = true → D_P a b = true := by
        intro a b hab hdir
        have hcomp : posetComp (phatLe G) a b = true := by
          have hlt := ((posetDirCover_iff (phatLe G) a b).mp hdir).1
          dsimp only [posetComp]; rw [hlt]; rfl
        rcases nonSep_dirCover_endpoints G hdir with
          ⟨i, ha⟩ | ⟨j, hb⟩ | ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩
        · dsimp only [D_P]; rw [if_neg hab, ha]; cases finToPhat b <;> exact hcomp
        · dsimp only [D_P]; rw [if_neg hab, hb]; cases finToPhat a <;> exact hcomp
        · dsimp only [D_P]; rw [if_neg hab, ha, hb]; simp
        · dsimp only [D_P]; rw [if_neg hab, ha, hb]; simp
      dsimp only [posetCover] at hcov
      rw [Bool.or_eq_true] at hcov
      rcases hcov with h1 | h2
      · exact hdir_imp x y hne h1
      · rw [hDP_symm]; exact hdir_imp y x hne.symm h2
    · -- Comparability containment: `D_P x y = true → posetComp (phatLe G) x y = true`!
      intro x y hne hd
      dsimp only [D_P] at hd
      rw [if_neg hne] at hd
      cases hx : finToPhat x <;> cases hy : finToPhat y
      all_goals rw [hx, hy] at hd; dsimp only at hd
      · exact hd
      · exact hd
      · exact hd
      · exact hd
      · -- `(vert u, vert v)` with `D_G u v = true`: `col u ≠ col v` gives strict comparability!
        rename_i u v
        have huv : u ≠ v := fun h => by subst h; rw [hirrG] at hd; cases hd
        have hnm := hsubG u v huv hd
        dsimp only [nonMonoGraph] at hnm
        rw [decide_eq_true_iff] at hnm
        have hcol_ne : (G.col u).val ≠ (G.col v).val := fun h => hnm (Fin.ext h)
        dsimp only [posetComp]
        rw [Bool.or_eq_true, posetLt_iff, posetLt_iff]
        by_cases hlt : (G.col u).val < (G.col v).val
        · left
          refine ⟨?_, hne⟩
          dsimp only [phatLe]; rw [hx, hy, phatElemLe_iff]; left
          dsimp [phatHighLv, phatLowLv]; omega
        · right
          refine ⟨?_, hne.symm⟩
          dsimp only [phatLe]; rw [hy, hx, phatElemLe_iff]; left
          dsimp [phatHighLv, phatLowLv]; omega
      · -- `(vert v, edge e)` with `v = u_e ∨ v = v_e`:
        rename_i v e
        rw [decide_eq_true_iff] at hd
        dsimp only [posetComp]
        rw [Bool.or_eq_true, posetLt_iff, posetLt_iff]
        rcases hd with rfl | rfl
        · left
          refine ⟨?_, hne⟩
          dsimp only [phatLe]; rw [hx, hy, phatElemLe_iff]
          exact .inr (.inl ⟨(G.edges e).1, rfl, rfl⟩)
        · right
          refine ⟨?_, hne.symm⟩
          dsimp only [phatLe]; rw [hy, hx, phatElemLe_iff]
          exact .inr (.inl ⟨(G.edges e).2, rfl, rfl⟩)
      · exact hd
      · -- `(edge e, vert v)` with `v = u_e ∨ v = v_e`:
        rename_i e v
        rw [decide_eq_true_iff] at hd
        dsimp only [posetComp]
        rw [Bool.or_eq_true, posetLt_iff, posetLt_iff]
        rcases hd with rfl | rfl
        · right
          refine ⟨?_, hne.symm⟩
          dsimp only [phatLe]; rw [hy, hx, phatElemLe_iff]
          exact .inr (.inl ⟨(G.edges e).1, rfl, rfl⟩)
        · left
          refine ⟨?_, hne⟩
          dsimp only [phatLe]; rw [hx, hy, phatElemLe_iff]
          exact .inr (.inl ⟨(G.edges e).2, rfl, rfl⟩)
      · cases hd
  · -- Backward: restrict PEO `(D_P, pos_P)` on `Fin q` to `vert` and force edges via `peo_subear_chord`!
    rintro ⟨D_P, pos_P, hpeoP, hcovP, hsubP⟩
    have ⟨hirrP, hsymP, hinjP, hsimpP⟩ := hpeoP
    let D_G (u v : Fin n) : Bool :=
      if u = v then false else D_P (phatToFin (.vert u)) (phatToFin (.vert v))
    let pos_G (u : Fin n) : Nat := pos_P (phatToFin (.vert u))
    refine ⟨D_G, pos_G, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro u; simp [D_G]
    · intro u v
      by_cases huv : u = v
      · subst huv; rfl
      · have hvu : v ≠ u := Ne.symm huv
        simp [D_G, huv, hvu, hsymP]
    · intro u v heq
      have h := hinjP _ _ heq
      have h2 := phatToFin_inj h
      injection h2
    · intro v u w hvu hvw hp_vu hp_vw huw
      have hne_vu : v ≠ u := fun h => by subst h; simp [D_G] at hvu
      have hne_vw : v ≠ w := fun h => by subst h; simp [D_G] at hvw
      dsimp only [D_G] at hvu hvw ⊢
      rw [if_neg hne_vu] at hvu
      rw [if_neg hne_vw] at hvw
      rw [if_neg huw]
      have huw_fin : phatToFin (k := k) (mE := mE) (.vert u) ≠ phatToFin (.vert w) :=
        fun h => huw (by have := phatToFin_inj h; injection this)
      exact hsimpP _ _ _ hvu hvw hp_vu hp_vw huw_fin
    · -- Every `G.adj`-edge `(u, v)` is forced into `D_G` by `peo_subear_chord`!
      intro u v huv hadj
      have hcol_ne : G.col u ≠ G.col v := G.adj_proper u v hadj
      have hval_ne : (G.col u).val ≠ (G.col v).val := fun h => hcol_ne (Fin.ext h)
      -- Helper for an oriented edge `e : Fin mE`: `D_P (vert u_e) (vert v_e) = true`!
      have hedge_forced : ∀ e : Fin mE,
          D_P (phatToFin (.vert (G.edges e).1)) (phatToFin (.vert (G.edges e).2)) = true := by
        intro e
        let u_e := (G.edges e).1
        let v_e := (G.edges e).2
        have hlt_e : (G.col u_e).val < (G.col v_e).val := G.edge_lt e
        let x_u : Fin q := phatToFin (.vert u_e)
        let x_v : Fin q := phatToFin (.vert v_e)
        let s_e : Fin q := phatToFin (.edge e)
        let sp_elem : Fin (k + 1) := ⟨(G.col u_e).val + 1, by have := (G.col u_e).isLt; omega⟩
        let x_sp : Fin q := phatToFin (.sep sp_elem)
        have hxu_ne_xv : x_u ≠ x_v := fun h => by
          have h2 := phatToFin_inj h; injection h2 with h3
          dsimp [u_e, v_e] at h3 hlt_e; rw [h3] at hlt_e; omega
        -- 1. `D_P s_e x_u = true` and `D_P s_e x_v = true`
        have hcov_us : posetCover (phatLe G) x_u s_e = true := by
          dsimp only [posetCover]; rw [vert_edge_dirCover G e]; rfl
        have hcov_sv : posetCover (phatLe G) s_e x_v = true := by
          dsimp only [posetCover]; rw [edge_vert_dirCover G e]; rfl
        have hD_su : D_P s_e x_u = true := by
          rw [hsymP]
          exact hcovP x_u s_e (fun h => by have := phatToFin_inj h; cases this) hcov_us
        have hD_sv : D_P s_e x_v = true :=
          hcovP s_e x_v (fun h => by have := phatToFin_inj h; cases this) hcov_sv
        -- 2. `D_P x_u x_sp = true` and `posetLt (phatLe G) x_sp x_v = true`
        have hcov_usp : posetCover (phatLe G) x_u x_sp = true := by
          dsimp only [posetCover]; rw [vert_sep_dirCover G u_e]; rfl
        have hD_usp : D_P x_u x_sp = true :=
          hcovP x_u x_sp (fun h => by have := phatToFin_inj h; cases this) hcov_usp
        have hlt_sp_v : posetLt (phatLe G) x_sp x_v = true := by
          rw [posetLt_iff]
          refine ⟨?_, fun h => by have := phatToFin_inj h; cases this⟩
          dsimp only [phatLe, x_sp, x_v]
          rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff]
          left; dsimp [phatHighLv, phatLowLv, sp_elem]; omega
        obtain ⟨W_rest, hw_cov, hw_between⟩ := exists_cover_walk (phatLe_isPoset G) hlt_sp_v
        have hw_DP : IsDWalk D_P x_sp W_rest x_v :=
          isDWalk_mono (posetCover_irrefl (phatLe G)) hcovP hw_cov
        let W : List (Fin q) := x_sp :: W_rest
        have hwalk_W : IsDWalk D_P x_u W x_v := ⟨hD_usp, hw_DP⟩
        -- 3. Every `z ∈ W` satisfies `phatLe G x_sp z = true` and `posetLt (phatLe G) z x_v = true`,
        --    hence `z ≠ s_e` and `D_P s_e z = false`!
        have hn_sp_se : phatLe G x_sp s_e ≠ true := by
          intro hc
          dsimp only [phatLe, x_sp, s_e] at hc
          rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff] at hc
          rcases hc with hl | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · dsimp [phatHighLv, phatLowLv, sp_elem, u_e] at hl; omega
          · cases h
          · cases h
        have havoid : ∀ z ∈ W, z ≠ s_e ∧ D_P s_e z = false := by
          intro z hz
          have ⟨hle_sp_z, hlt_z_v⟩ : phatLe G x_sp z = true ∧ posetLt (phatLe G) z x_v = true := by
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact ⟨(phatLe_isPoset G).refl x_sp, hlt_sp_v⟩
            · obtain ⟨h1, h2⟩ := hw_between z hzr
              exact ⟨((posetLt_iff (phatLe G) x_sp z).mp h1).1, h2⟩
          have hz_ne_se : z ≠ s_e := fun heq => by
            subst heq; exact hn_sp_se hle_sp_z
          refine ⟨hz_ne_se, Bool.eq_false_iff.mpr (fun hd_sz => ?_)⟩
          have hcomp := hsubP s_e z hz_ne_se.symm hd_sz
          dsimp only [posetComp] at hcomp
          rw [Bool.or_eq_true] at hcomp
          rcases hcomp with hlt_sz | hlt_zs
          · -- Contradicts `edge_vert_dirCover G e`: `s_e < z < x_v`!
            have hdir := edge_vert_dirCover G e
            rw [posetDirCover_iff] at hdir
            exact hdir.2 z ⟨hlt_sz, hlt_z_v⟩
          · -- Contradicts `hn_sp_se`: `x_sp ≤ z ≤ s_e`!
            have hle_zs := ((posetLt_iff (phatLe G) z s_e).mp hlt_zs).1
            exact hn_sp_se ((phatLe_isPoset G).trans x_sp z s_e hle_sp_z hle_zs)
        exact peo_subear_chord hpeoP W.length (Nat.le_refl _) hxu_ne_xv hD_su hD_sv havoid hwalk_W
      dsimp only [D_G]
      rw [if_neg huv]
      by_cases hlt : (G.col u).val < (G.col v).val
      · obtain ⟨e, he⟩ := G.adj_to_edge u v hlt hadj
        have h1 : (G.edges e).1 = u := congrArg Prod.fst he
        have h2 : (G.edges e).2 = v := congrArg Prod.snd he
        have hf := hedge_forced e
        rwa [h1, h2] at hf
      · have hlt2 : (G.col v).val < (G.col u).val := by omega
        obtain ⟨e, he⟩ := G.adj_to_edge v u hlt2 (by rw [G.adj_symm]; exact hadj)
        have h1 : (G.edges e).1 = v := congrArg Prod.fst he
        have h2 : (G.edges e).2 = u := congrArg Prod.snd he
        have hf := hedge_forced e
        rw [h1, h2, hsymP] at hf
        exact hf
    · -- Proper coloring of `D_G`: `D_G u v = true → col u ≠ col v`!
      intro u v huv hd
      dsimp only [D_G] at hd
      rw [if_neg huv] at hd
      have huv_fin : phatToFin (k := k) (mE := mE) (.vert u) ≠ phatToFin (.vert v) :=
        fun h => huv (by have := phatToFin_inj h; injection this)
      have hcomp := hsubP _ _ huv_fin hd
      dsimp only [nonMonoGraph]
      apply decide_eq_true
      intro hcol_eq
      dsimp only [posetComp] at hcomp
      rw [Bool.or_eq_true, posetLt_iff, posetLt_iff] at hcomp
      rcases hcomp with ⟨hle, _⟩ | ⟨hle, _⟩
      · dsimp only [phatLe] at hle
        rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff] at hle
        rcases hle with hl | ⟨w, h1, h2⟩ | ⟨_, h, _⟩
        · dsimp [phatHighLv, phatLowLv] at hl; rw [hcol_eq] at hl; omega
        · injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'; exact huv rfl
        · cases h
      · dsimp only [phatLe] at hle
        rw [finToPhat_phatToFin, finToPhat_phatToFin, phatElemLe_iff] at hle
        rcases hle with hl | ⟨w, h1, h2⟩ | ⟨_, h, _⟩
        · dsimp [phatHighLv, phatLowLv] at hl; rw [hcol_eq] at hl; omega
        · injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'; exact huv rfl
        · cases h

/-! ### 5D. Totally Balanced ($\Gamma$-Free) & Chordal-Bipartite Certification of $A_{\le}(\widehat{P}(G))$ -/

/-- Principal-ideal binary matrix `phatMatrix G := principalMatrix (phatLe G)` of size `q × q`. -/
def phatMatrix {k n mE : Nat} (G : ColoredGraph k n mE) :
    Fin (phatCard k n mE) → Fin (phatCard k n mE) → Bool :=
  principalMatrix (phatLe G)

/-- Closed-form injective row key for `phatMatrix G`: ascending `phatLowLv`. -/
def phatRowKey {k n mE : Nat} (G : ColoredGraph k n mE) (r : Fin (phatCard k n mE)) : Nat :=
  phatLowLv G (finToPhat r) * (phatCard k n mE + 1) + r.val

/-- Closed-form injective column key for `phatMatrix G`: descending `phatHighLv`. -/
def phatColKey {k n mE : Nat} (G : ColoredGraph k n mE) (c : Fin (phatCard k n mE)) : Nat :=
  (k - phatHighLv G (finToPhat c)) * (phatCard k n mE + 1) + c.val

/-- **Totally Balanced Theorem (`phatMatrix_gammaFree`)**:
For EVERY properly colored graph `G`, its square principal-ideal matrix `phatMatrix G` is
$\Gamma$-free (`IsGammaFree`) under `(phatRowKey G, phatColKey G)`. -/
theorem phatMatrix_gammaFree {k n mE : Nat} (G : ColoredGraph k n mE) :
    IsGammaFree (phatMatrix G) (phatRowKey G) (phatColKey G) := by
  let K := phatCard k n mE + 1
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ heq
    exact Fin.ext (lex_pair_inj (K := K) (by omega) (by omega) heq).2
  · intro c₁ c₂ heq
    exact Fin.ext (lex_pair_inj (K := K) (by omega) (by omega) heq).2
  · intro r₁ r₂ c₁ c₂ hrk hck h11 h12 h21
    have hr_ne : finToPhat r₁ ≠ finToPhat r₂ := fun h => by
      have hc := congrArg phatToFin h
      rw [phatToFin_finToPhat, phatToFin_finToPhat] at hc
      rw [hc] at hrk; omega
    have hc_ne : finToPhat c₁ ≠ finToPhat c₂ := fun h => by
      have hc := congrArg phatToFin h
      rw [phatToFin_finToPhat, phatToFin_finToPhat] at hc
      rw [hc] at hck; omega
    have hlow_le : phatLowLv G (finToPhat r₁) ≤ phatLowLv G (finToPhat r₂) :=
      lex_pair_le_of_lt (K := K) (by omega) (by omega) hrk
    have hhigh_ge : phatHighLv G (finToPhat c₂) ≤ phatHighLv G (finToPhat c₁) := by
      have hsub := lex_pair_le_of_lt (K := K) (by omega) (by omega) hck
      have hb1 := phatHighLv_le_k G (finToPhat c₁)
      have hb2 := phatHighLv_le_k G (finToPhat c₂)
      omega
    dsimp only [phatMatrix, principalMatrix, phatLe] at h11 h12 h21 ⊢
    generalize hR₁ : finToPhat r₁ = R₁ at hr_ne hlow_le h11 h12 ⊢
    generalize hR₂ : finToPhat r₂ = R₂ at hr_ne hlow_le h21 ⊢
    generalize hC₁ : finToPhat c₁ = C₁ at hc_ne hhigh_ge h11 h21 ⊢
    generalize hC₂ : finToPhat c₂ = C₂ at hc_ne hhigh_ge h12 ⊢
    rcases (phatElemLe_iff G C₂ R₁).mp h12 with hl12 | ⟨w, hc2w, hr1w⟩ | ⟨e₂, hc2e, hr1e⟩
    · -- Case 1: `highLv C₂ ≤ lowLv R₁ ≤ lowLv R₂`!
      rw [phatElemLe_iff]; left; omega
    · -- Case 2: `highVert C₂ = some w = lowVert R₁`!
      obtain ⟨hh_c2, _⟩ := phatHighVert_levels G hc2w
      obtain ⟨hl_r1, _⟩ := phatLowVert_levels G hr1w
      by_cases hlt_r2 : (G.col w).val + 1 ≤ phatLowLv G R₂
      · rw [phatElemLe_iff]; left; omega
      · have hl_r2 : phatLowLv G R₂ = (G.col w).val := by omega
        -- Inspect `h21 : C₁ ≤ R₂`:
        rcases (phatElemLe_iff G C₁ R₂).mp h21 with hl21 | ⟨w', hc1w', hr2w'⟩ | ⟨e₁, hc1e, hr2e⟩
        · exfalso; omega
        · obtain ⟨hh_c1, _⟩ := phatHighVert_levels G hc1w'
          obtain ⟨hl_r2', _⟩ := phatLowVert_levels G hr2w'
          -- Inspect `h11 : C₁ ≤ R₁` to force `w' = w`!
          rcases (phatElemLe_iff G C₁ R₁).mp h11 with hl11 | ⟨w0, hc1w0, hr1w0⟩ | ⟨e0, hc1e0, hr1e0⟩
          · exfalso; omega
          · rw [hc1w'] at hc1w0; rw [hr1w] at hr1w0
            injection hc1w0 with h1; injection hr1w0 with h2
            subst h1; subst h2
            rw [phatElemLe_iff]
            exact .inr (.inl ⟨_, hc2w, hr2w'⟩)
          · exfalso
            rw [hc1e0] at hc1w'; rw [hr1e0] at hr1w
            dsimp [phatHighVert] at hc1w'; dsimp [phatLowVert] at hr1w
            injection hc1w' with hv0; injection hr1w with hu0
            have hlt0 := G.edge_lt e0
            rw [hu0, hv0] at hlt0
            omega
        · exfalso
          have hlt1 := G.edge_lt e₁
          rw [hr2e] at hl_r2
          dsimp [phatLowLv] at hl_r2
          -- Inspect `h11 : .edge e₁ ≤ R₁`:
          rw [hc1e] at h11
          rcases (phatElemLe_iff G (.edge e₁) R₁).mp h11 with hl11 | ⟨w0, he1w0, hr1w0⟩ | ⟨e0, he10, hr1e0⟩
          · dsimp [phatHighLv] at hl11; omega
          · rw [hr1w] at hr1w0; injection hr1w0 with hw0; subst hw0
            dsimp [phatHighVert] at he1w0; injection he1w0 with hv1
            rw [hv1] at hlt1; omega
          · injection he10 with he_eq; subst he_eq
            exact hr_ne (hr1e0.trans hr2e.symm)
    · -- Case 3: `C₂ = .edge e₂ = R₁` (vacuously impossible since `C₁ ≠ C₂` and `C₁ ≤ R₁`)!
      exfalso
      have hlt2 := G.edge_lt e₂
      have hh_c2 : phatHighLv G C₂ = (G.col (G.edges e₂).2).val + 1 := by rw [hc2e]; rfl
      rw [hr1e] at h11
      rcases (phatElemLe_iff G C₁ (.edge e₂)).mp h11 with hl11 | ⟨w0, hc1w0, he2w0⟩ | ⟨e0, hc1e0, he20⟩
      · dsimp [phatLowLv] at hl11; omega
      · dsimp [phatLowVert] at he2w0; injection he2w0 with hw0; subst hw0
        obtain ⟨hh_c1, _⟩ := phatHighVert_levels G hc1w0
        omega
      · injection he20 with he_eq; subst he_eq
        exact hc_ne (hc1e0.trans hc2e.symm)

/-- **Chordal-Bipartite Theorem (`phatMatrix_chordalBipartite`)**:
For EVERY properly colored graph `G`, `phatMatrix G` is chordal bipartite (zero induced `2k`-holes
for all `k ≥ 3`). -/
theorem phatMatrix_chordalBipartite {k n mE : Nat} (G : ColoredGraph k n mE) :
    ChordalBipartite (phatMatrix G) :=
  chordalBipartite_of_gammaFree (phatMatrix_gammaFree G)

/-- **Combined Stages 5 & 6 (`coloredGraph_tcg_iff_phatMatrix_chainBags`)**:
A properly colored graph `G` admits a properly colored rooted bag-tree decomposition iff the square
totally balanced chordal-bipartite binary matrix `phatMatrix G` admits chain bags (`MatrixChainBags`). -/
theorem coloredGraph_tcg_iff_phatMatrix_chainBags {k n mE : Nat} (G : ColoredGraph k n mE) :
    HasTreeBagDecomp G.adj (nonMonoGraph G.col) ↔ MatrixChainBags (phatMatrix G) := by
  rw [coloredGraph_tcg_iff_phat_posetChainBags G]
  exact (meetSemilattice_matrixChainBags_iff (phatLe_isPoset G)
    (phatLe_top G) (phatInf_spec G)).symm

/-! ### 5E. Master End-to-End `3-SAT ↔ CHAIN-BAGS(A)` Reduction Theorems -/

/-- Colored graph produced from an indexed Exact-3-SAT formula `F : Fin m → Clause3 n`. -/
def sat3IndexedToColoredGraph {n m : Nat} (F : Fin m → Clause3 n) :=
  let T := toBetweenness (toNAE F)
  mkColoredGraph (tcgAdj T) tcgCol (tcgAdj_irrefl T) (tcgAdj_symm T)
    (fun _ _ h => of_decide_eq_true (tcgAdj_properly_colored T h))

/-- Square binary matrix produced from an indexed Exact-3-SAT formula `F : Fin m → Clause3 n`. -/
def sat3IndexedToMatrix {n m : Nat} (F : Fin m → Clause3 n) :=
  phatMatrix (sat3IndexedToColoredGraph F)

/-- Square binary matrix produced from an Exact-3-CNF formula `F : List (Clause3 n)`. -/
def sat3ToMatrix {n : Nat} (F : List (Clause3 n)) :=
  sat3IndexedToMatrix (listToIndexedClause3 F)

/-- Square binary matrix produced from an unrestricted width-`≤ 3` CNF formula `F : List (Clause123 n)`. -/
def sat123ToMatrix {n : Nat} (F : List (Clause123 n)) :=
  sat3ToMatrix (padFormula F)

/-- Row/column keys witnessing $\Gamma$-freeness of `sat3ToMatrix F`. -/
def sat3ToMatrixRowKey {n : Nat} (F : List (Clause3 n)) :=
  phatRowKey (sat3IndexedToColoredGraph (listToIndexedClause3 F))

def sat3ToMatrixColKey {n : Nat} (F : List (Clause3 n)) :=
  phatColKey (sat3IndexedToColoredGraph (listToIndexedClause3 F))

/-- Row/column keys witnessing $\Gamma$-freeness of `sat123ToMatrix F`. -/
def sat123ToMatrixRowKey {n : Nat} (F : List (Clause123 n)) :=
  sat3ToMatrixRowKey (padFormula F)

def sat123ToMatrixColKey {n : Nat} (F : List (Clause123 n)) :=
  sat3ToMatrixColKey (padFormula F)

/-- **Master Theorem 1 (`sat3Indexed_iff_matrixChainBags`)**:
Every indexed Exact-3-SAT formula `F` is satisfiable iff `sat3IndexedToMatrix F` admits chain bags,
and `sat3IndexedToMatrix F` is unconditionally $\Gamma$-free and chordal bipartite. -/
theorem sat3Indexed_iff_matrixChainBags {n m : Nat} (F : Fin m → Clause3 n) :
    IsGammaFree (sat3IndexedToMatrix F)
      (phatRowKey (sat3IndexedToColoredGraph F))
      (phatColKey (sat3IndexedToColoredGraph F)) ∧
    ChordalBipartite (sat3IndexedToMatrix F) ∧
    (Sat3Indexed F ↔ MatrixChainBags (sat3IndexedToMatrix F)) := by
  refine ⟨phatMatrix_gammaFree _, phatMatrix_chordalBipartite _, ?_⟩
  rw [sat3Indexed_iff_nae3Sat_toNAE F,
      nae3Sat_iff_betweenness_toBetweenness (toNAE F),
      betweenness_iff_tcg (toBetweenness (toNAE F))]
  exact coloredGraph_tcg_iff_phatMatrix_chainBags (sat3IndexedToColoredGraph F)

/-- **Master Theorem 2 (`sat3_iff_matrixChainBags`)**:
Every Exact-3-CNF formula `F : List (Clause3 n)` reduces to a square totally balanced
($\Gamma$-free), chordal-bipartite binary matrix `sat3ToMatrix F` that admits chain bags
(`MatrixChainBags`) if and only if `F` is satisfiable. -/
theorem sat3_iff_matrixChainBags {n : Nat} (F : List (Clause3 n)) :
    IsGammaFree (sat3ToMatrix F) (sat3ToMatrixRowKey F) (sat3ToMatrixColKey F) ∧
    ChordalBipartite (sat3ToMatrix F) ∧
    (Sat3 F ↔ MatrixChainBags (sat3ToMatrix F)) := by
  obtain ⟨hgf, hcb, heq⟩ := sat3Indexed_iff_matrixChainBags (listToIndexedClause3 F)
  exact ⟨hgf, hcb, (sat3_iff_sat3Indexed F).trans heq⟩

/-- **Master Theorem 3 (`sat123_iff_matrixChainBags`)**:
Every unrestricted 3-CNF formula `F : List (Clause123 n)` (clauses of width `1`, `2`, or `3`,
without distinct-variable restrictions) reduces to a square totally balanced ($\Gamma$-free),
chordal-bipartite binary matrix `sat123ToMatrix F` that admits chain bags (`MatrixChainBags`)
if and only if `F` is satisfiable. -/
theorem sat123_iff_matrixChainBags {n : Nat} (F : List (Clause123 n)) :
    IsGammaFree (sat123ToMatrix F) (sat123ToMatrixRowKey F) (sat123ToMatrixColKey F) ∧
    ChordalBipartite (sat123ToMatrix F) ∧
    (Sat123 F ↔ MatrixChainBags (sat123ToMatrix F)) := by
  obtain ⟨hgf, hcb, heq⟩ := sat3_iff_matrixChainBags (padFormula F)
  exact ⟨hgf, hcb, (sat123_iff_sat3_padFormula F).trans heq⟩

end ChainBags.NPCompleteness

#print axioms ChainBags.NPCompleteness.clique_common_bag
#print axioms ChainBags.NPCompleteness.peo_chordal
#print axioms ChainBags.NPCompleteness.peo_subear_chord
#print axioms ChainBags.NPCompleteness.hasTreeBagDecomp_iff_hasPEOSandwich
#print axioms ChainBags.NPCompleteness.hasPEOSandwich_imp_hasChordalSandwich
#print axioms ChainBags.NPCompleteness.chordalBipartite_of_gammaFree
#print axioms ChainBags.NPCompleteness.proper_intent_card_le_row_weight
#print axioms ChainBags.NPCompleteness.intent_chain_length_le_row_weight_add_two
#print axioms ChainBags.NPCompleteness.nodup_small_subsets_le_sumChooseLe
#print axioms ChainBags.NPCompleteness.sat123_iff_sat3_padFormula
#print axioms ChainBags.NPCompleteness.sat3Indexed_iff_nae3Sat_toNAE
#print axioms ChainBags.NPCompleteness.nae3Sat_iff_betweenness_toBetweenness
#print axioms ChainBags.NPCompleteness.dL_ultrametric
#print axioms ChainBags.NPCompleteness.dL_four_quartets_between
#print axioms ChainBags.NPCompleteness.betweenness_iff_tcg
#print axioms ChainBags.NPCompleteness.exists_cover_walk
#print axioms ChainBags.NPCompleteness.meetSemilattice_matrixChainBags_iff
#print axioms ChainBags.NPCompleteness.phatLe_isPoset
#print axioms ChainBags.NPCompleteness.phatInf_spec
#print axioms ChainBags.NPCompleteness.coloredGraph_tcg_iff_phat_posetChainBags
#print axioms ChainBags.NPCompleteness.phatMatrix_gammaFree
#print axioms ChainBags.NPCompleteness.phatMatrix_chordalBipartite
#print axioms ChainBags.NPCompleteness.coloredGraph_tcg_iff_phatMatrix_chainBags
#print axioms ChainBags.NPCompleteness.sat3Indexed_iff_matrixChainBags
#print axioms ChainBags.NPCompleteness.sat3_iff_matrixChainBags
#print axioms ChainBags.NPCompleteness.sat123_iff_matrixChainBags

