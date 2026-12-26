import Std

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace ChainBags.PlanarIntervals

/-!
# Planar Concept Lattices, Bounded-Poset Necessity, and the Interval-Bigraph Dichotomy

We formalize in Lean 4.19.0 (`Std` only, `-DwarningAsError=true`, zero `sorry`) the exact
order-dimension and bipartite graph-class dichotomy for chain-bag decomposability (`w(A) = 1`):

1. **Universal Bounded-Poset Lattice Necessity (`bounded_poset_chordalSandwich_imp_lattice`)**:
   Every finite bounded poset `(Fin q, le)` (of arbitrary Dushnik–Miller order dimension) whose
   cover/comparability pair `(G₀(P), Comp(P))` admits a chordal sandwich (`HasChordalSandwich`,
   and in particular `PosetChainBags` / `HasPEOSandwich`) is necessarily a lattice (`IsLattice le`).
   Any non-lattice bounded poset admits a tightened unseparated bowtie `(a₁, a₂, b₁, b₂)` whose
   four open intervals `Iᵢⱼ = (aᵢ, bⱼ)` are pairwise incomparable across distinct arms, assembling
   four shortest `D`-paths into an induced chordless cycle of length `≥ 4`.

2. **Planar Poset & Lattice Dichotomy (`dim2_bounded_poset_chainBags_iff_lattice`)**:
   For any finite bounded poset `(Fin q, le)` of order dimension at most `2` (`HasDimLeTwo le`,
   equivalent for finite bounded lattices to Hasse-diagram planarity by Baker–Fishburn–Roberts),
   `PosetChainBags le ↔ HasPEOSandwich ↔ HasChordalSandwich ↔ IsLattice le`. The reverse direction
   is proved constructively via the Kelly–Rival left-boundary doubly-irreducible lemma and an
   inductive Left-Boundary Clique Perfect Elimination Ordering (`dim2_lattice_hasPEOSandwich`).

3. **Formal Concept Analysis Duality & Unconditional Chain Bags for All Interval Bigraphs**:
   We establish exact Galois transpose duality (`matrixChainBags_transpose_iff`), build the
   canonical `(-α(U), β(U))` dominance coordinates into `ℤ²` for every interval bigraph
   `A[i, j] = 1(max(aᵢ, cⱼ) ≤ min(bᵢ, dⱼ))`, and prove unconditionally that **every interval
   bigraph** (`intervalBigraph_hasChainBags`)—and hence every row-convex (`C1P`), column-convex,
   biconvex, permutation, and chain bigraph—satisfies `MatrixChainBags A` (`w(A) = 1`).

4. **Sharpness at Totally Balanced (`Γ`-Free) Matrices (`gammaFreeWitness6`)**:
   Exhibiting the explicit `6 × 6` `Γ`-free matrix `gammaFreeWitness6` (permuted from `WITNESS`),
   we prove `IsGammaFree gammaFreeWitness6 Fin.val Fin.val`, `ChordalBipartite gammaFreeWitness6`,
   `¬ MatrixChainBags gammaFreeWitness6`, and `¬ HasDimLeTwo (intentPosetLe gammaFreeWitness6)`,
   pinpointing the exact jump from `w(A) = 1` unconditionally (interval bigraphs) to `w(A) = 1`
   failing at `6 × 6` and becoming `NP`-complete (totally balanced `Γ`-free matrices).
-/

/-! ## Section 1: Combinatorial, Gavril Sandwich, and Finite-Poset Foundations -/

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

/-- Canonical duplicate-free list `[0, 1, ..., n - 1]` of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    rcases x with ⟨val, isLt⟩
    cases val with
    | zero => exact List.mem_cons_self
    | succ k =>
      simp only [finList, List.mem_cons, List.mem_map]
      exact .inr ⟨⟨k, Nat.lt_of_succ_lt_succ isLt⟩, ih _, rfl⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨b, hb, hfb⟩ => h.1 (hinj b a hfb ▸ hb), nodup_map_of_inj hinj h.2⟩

private theorem nodup_append_left {α : Type} :
    ∀ {A B : List α}, (A ++ B).Nodup → A.Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: as, B, h => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (.inl ha), nodup_append_left h.2⟩

private theorem nodup_append_of_disj {α : Type} :
    ∀ {A B : List α}, A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) → (A ++ B).Nodup
  | [], B, _, hB, _ => hB
  | a :: as, B, hA, hB, hdisj => by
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

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    simp only [finList, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_inj (fun _ _ h => Fin.succ_inj.mp h) ih⟩
    rintro ⟨a, _, ha⟩
    exact absurd (congrArg Fin.val ha) (Nat.succ_ne_zero _)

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

/-- Strict filter length inequality when `p₁ → p₂` and some element of `l` has `p₁ = false, p₂ = true`. -/
theorem filter_length_lt_of_strict {α : Type} {l : List α} {p₁ p₂ : α → Bool}
    (himp : ∀ x, p₁ x = true → p₂ x = true) :
    ∀ {a : α}, a ∈ l → p₁ a = false → p₂ a = true →
      (l.filter p₁).length < (l.filter p₂).length := by
  induction l with
  | nil => intro _ hm; nomatch hm
  | cons x xs ih =>
    intro a hm hp1a hp2a
    have hle : ∀ ys : List α, (ys.filter p₁).length ≤ (ys.filter p₂).length := by
      intro ys
      induction ys with
      | nil => exact Nat.le_refl 0
      | cons y yss ihy =>
        simp only [List.filter_cons]
        cases hy1 : p₁ y with
        | false =>
          cases p₂ y <;> simp <;> omega
        | true =>
          rw [himp y hy1]
          simp; omega
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hm with rfl | hxs
    · rw [hp1a, hp2a]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := hle xs
      omega
    · have ih_xs := ih hxs hp1a hp2a
      cases hx1 : p₁ x with
      | false =>
        cases p₂ x <;> simp <;> omega
      | true =>
        rw [himp x hx1]
        simp; omega

/-- Existence of a minimizer of `f : Fin k → Nat` for `0 < k`. -/
theorem exists_argmin_fin : ∀ (k : Nat), 0 < k → (f : Fin k → Nat) →
    ∃ i₀ : Fin k, ∀ j : Fin k, f i₀ ≤ f j
  | 0, hk, _ => nomatch hk
  | 1, _, f => ⟨⟨0, Nat.zero_lt_one⟩, fun ⟨j, hj⟩ => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact Nat.le_refl _⟩
  | n + 2, _, f => by
    obtain ⟨i', hi'⟩ := exists_argmin_fin (n + 1) (Nat.succ_pos n) (fun t => f ⟨t.val, by omega⟩)
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    let cand : Fin (n + 2) := ⟨i'.val, by omega⟩
    by_cases hle : f cand ≤ f last
    · refine ⟨cand, fun j => ?_⟩
      by_cases hj : j.val = n + 1
      · have hjl : j = last := Fin.ext hj
        rw [hjl]; exact hle
      · exact hi' ⟨j.val, by omega⟩
    · refine ⟨last, fun j => ?_⟩
      by_cases hj : j.val = n + 1
      · have hjl : j = last := Fin.ext hj
        rw [hjl]; exact Nat.le_refl _
      · have h1 := hi' ⟨j.val, by omega⟩
        change f cand ≤ f j at h1
        omega

/-- Existence of a minimizer of `f : α → Nat` over a nonempty list. -/
theorem exists_argmin_list {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hnil
      · exact Nat.le_refl _
      · nomatch hnil⟩
  | x :: y :: ys, _ => by
    obtain ⟨m, hm_mem, hm_min⟩ := exists_argmin_list f (l := y :: ys) (by simp)
    by_cases hxm : f x ≤ f m
    · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact Nat.le_refl _
      · exact Nat.le_trans hxm (hm_min b hbs)
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbs
      · omega
      · exact hm_min b hbs

/-- Existence of a maximizer of `f : α → Nat` over a nonempty list. -/
theorem exists_argmax_list {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hnil
      · exact Nat.le_refl _
      · nomatch hnil⟩
  | x :: y :: ys, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := exists_argmax_list f (l := y :: ys) (by simp)
    by_cases hmx : f m ≤ f x
    · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact Nat.le_refl _
      · exact Nat.le_trans (hm_max b hbs) hmx
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbs
      · omega
      · exact hm_max b hbs

/-- Distinct indices in a `Nodup` list have distinct elements. -/
theorem getElem_ne_of_nodup {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      i ≠ j → l[i]'hi ≠ l[j]'hj
  | [], _, _, _, hi, _, _ => nomatch hi
  | a :: as, hnd, i, j, hi, hj, hne => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro heq
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rw [heq] at hnd
        exact hnd.1 (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero =>
        intro heq
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rw [← heq] at hnd
        exact hnd.1 (List.getElem_mem _)
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact getElem_ne_of_nodup hnd.2 (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h))

/-- Lexicographic pair encoding injectivity: if `b₁ < M` and `b₂ < M`, then
`a₁ * M + b₁ = a₂ * M + b₂ → a₁ = a₂ ∧ b₁ = b₂`. -/
theorem lex_pair_inj {a₁ b₁ a₂ b₂ M : Nat} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (heq : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_cases hlt : a₁ < a₂
    · have hle : (a₁ + 1) * M ≤ a₂ * M := Nat.mul_le_mul_right M hlt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    · by_cases hgt : a₂ < a₁
      · have hle : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hgt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      · omega
  subst ha
  exact ⟨rfl, by omega⟩

theorem lex_pair_le_of_lt {a₁ b₁ a₂ b₂ M : Nat} (_hb₁ : b₁ < M) (_hb₂ : b₂ < M)
    (hlt : a₁ * M + b₁ < a₂ * M + b₂) : a₁ ≤ a₂ := by
  apply Classical.byContradiction
  intro hnot
  have hgt : a₂ + 1 ≤ a₁ := by omega
  have hle : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hgt
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

theorem lex_pair_le_first {a₁ b₁ a₂ b₂ M : Nat} (_hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (hle : a₁ * M + b₁ ≤ a₂ * M + b₂) : a₁ ≤ a₂ := by
  apply Classical.byContradiction
  intro hnot
  have hgt : a₂ + 1 ≤ a₁ := by omega
  have hm : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hgt
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-! ### Rooted Bag-Trees, PEO Sandwiches, and Chordal Sandwiches -/

/-- Finite unit-step rooted tree on `Fin m` (`NPCompleteness.FinRootedTree`). -/
structure FinRootedTree (m : Nat) where
  root : Fin m
  parent : Fin m → Fin m
  depth : Fin m → Nat
  depth_root : depth root = 0
  parent_root : parent root = root
  depth_parent : ∀ x : Fin m, x ≠ root → depth (parent x) + 1 = depth x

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
    · subst hx; rw [t.parent_root, t.depth_root]; omega
    · have hp := t.depth_parent x hx; omega

theorem iterParent_add {m : Nat} (t : FinRootedTree m) (a : Nat) :
    ∀ (b : Nat) (x : Fin m), iterParent t (a + b) x = iterParent t a (iterParent t b x)
  | 0, x => by simp [iterParent]
  | b + 1, x => by
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq]; simp only [iterParent]
    exact iterParent_add t a b (t.parent x)

def anc {m : Nat} (t : FinRootedTree m) (a x : Fin m) : Prop :=
  t.depth a ≤ t.depth x ∧ iterParent t (t.depth x - t.depth a) x = a

instance {m : Nat} (t : FinRootedTree m) (a x : Fin m) : Decidable (anc t a x) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem anc_refl {m : Nat} (t : FinRootedTree m) (x : Fin m) : anc t x x := by
  refine ⟨Nat.le_refl _, ?_⟩; simp [iterParent]

theorem anc_parent {m : Nat} (t : FinRootedTree m) (x : Fin m) : anc t (t.parent x) x := by
  by_cases hx : x = t.root
  · subst hx; rw [t.parent_root]; exact anc_refl t _
  · have hp := t.depth_parent x hx
    refine ⟨by omega, ?_⟩
    have hsub : t.depth x - t.depth (t.parent x) = 1 := by omega
    rw [hsub]; rfl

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

structure Root {m : Nat} (t : FinRootedTree m) (P : Fin m → Prop) (a : Fin m) : Prop where
  mem : P a
  above : ∀ {x}, P x → anc t a x
  path : ∀ {x y}, P x → anc t a y → anc t y x → P y

theorem enter {m : Nat} {t : FinRootedTree m} {P Q : Fin m → Prop} {a b : Fin m}
    (p : Root t P a) (q : Root t Q b) (h : ∃ x, P x ∧ Q x) (d : t.depth a ≤ t.depth b) :
    anc t a b ∧ P b := by
  obtain ⟨x, hx, hy⟩ := h
  have ab := anc_along t (p.above hx) (q.above hy) d
  exact ⟨ab, p.path hx ab (q.above hy)⟩

/-- Rooted bag-tree decomposition of `G₁` inside `G₂` (`NPCompleteness.HasTreeBagDecomp`). -/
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
    rw [hsym]
    have hget : cyc[cycNext k p]'(cycNext_lt hp) = cyc[i₀]'hi₀ := by simp [hnp_eq]
    rw [← hget]
    exact hep_raw
  have hen : D cyc[i₀] cyc[nx] = true := hedge i₀ hi₀
  have hchord : D cyc[p] cyc[nx] = true := hsimp cyc[i₀] cyc[p] cyc[nx] hep hen hlt_p hlt_n hvpn
  by_cases hlt_idx : p < nx
  · refine ⟨p, nx, hp, hn, ?_, hchord⟩
    unfold NonConsec p nx cycPrev cycNext at hlt_idx ⊢
    split at hlt_idx <;> split at hlt_idx <;> simp_all <;> omega
  · refine ⟨nx, p, hn, hp, ?_, by dsimp only; rw [hsym]; exact hchord⟩
    unfold NonConsec p nx cycPrev cycNext at hlt_idx ⊢
    split at hlt_idx <;> split at hlt_idx <;> simp_all <;> omega

theorem hasPEOSandwich_imp_hasChordalSandwich {n : Nat} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : HasPEOSandwich G₁ G₂) : HasChordalSandwich G₁ G₂ := by
  obtain ⟨D, pos, hpeo, h1, h2⟩ := h
  exact ⟨D, hpeo.1, hpeo.2.1, peo_chordal hpeo, h1, h2⟩

theorem hasTreeBagDecomp_imp_hasPEOSandwich {n : Nat} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : HasTreeBagDecomp G₁ G₂) : HasPEOSandwich G₁ G₂ := by
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hcliq⟩ := h
  let D : Fin n → Fin n → Bool := fun u v =>
    decide (u ≠ v) && (finList m).any (fun b => bag b u && bag b v)
  have hD_iff : ∀ u v : Fin n, D u v = true ↔ (u ≠ v ∧ ∃ b : Fin m, bag b u = true ∧ bag b v = true) := by
    intro u v
    simp only [D, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact ⟨fun ⟨hne, b, _, hbu, hbv⟩ => ⟨hne, b, hbu, hbv⟩,
      fun ⟨hne, b, hbu, hbv⟩ => ⟨hne, b, mem_finList b, hbu, hbv⟩⟩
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
    dsimp only [M]; omega
  let pos : Fin n → Nat := fun v => (M - t.depth (rootOf v)) * (n + 1) + v.val
  refine ⟨D, pos, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u; simp [D]
  · intro u v
    apply Bool.eq_iff_iff.mpr
    rw [hD_iff, hD_iff]
    exact ⟨fun ⟨hne, b, h1, h2⟩ => ⟨hne.symm, b, h2, h1⟩,
      fun ⟨hne, b, h1, h2⟩ => ⟨hne.symm, b, h2, h1⟩⟩
  · intro u v heq
    dsimp only [pos] at heq
    exact Fin.ext (lex_pair_inj (Nat.lt_trans u.isLt (Nat.lt_succ_self n))
      (Nat.lt_trans v.isLt (Nat.lt_succ_self n)) heq).2
  · intro v u w hvu hvw hp_vu hp_vw huw
    rw [hD_iff] at hvu hvw ⊢
    obtain ⟨_, b₁, hb₁v, hb₁u⟩ := hvu
    obtain ⟨_, b₂, hb₂v, hb₂w⟩ := hvw
    dsimp only [pos] at hp_vu hp_vw
    have hv_lt := hdepth_lt (rootOf v)
    have hu_lt := hdepth_lt (rootOf u)
    have hw_lt := hdepth_lt (rootOf w)
    have hle_vu := lex_pair_le_of_lt (Nat.lt_trans v.isLt (Nat.lt_succ_self n))
      (Nat.lt_trans u.isLt (Nat.lt_succ_self n)) hp_vu
    have hle_vw := lex_pair_le_of_lt (Nat.lt_trans v.isLt (Nat.lt_succ_self n))
      (Nat.lt_trans w.isLt (Nat.lt_succ_self n)) hp_vw
    have hd_uv : t.depth (rootOf u) ≤ t.depth (rootOf v) := by omega
    have hd_wv : t.depth (rootOf w) ≤ t.depth (rootOf v) := by omega
    exact ⟨huw, rootOf v,
      (enter (hroot u) (hroot v) ⟨b₁, hb₁u, hb₁v⟩ hd_uv).2,
      (enter (hroot w) (hroot v) ⟨b₂, hb₂w, hb₂v⟩ hd_wv).2⟩
  · intro u v huv hg1
    rw [hD_iff]; exact ⟨huv, hcov u v huv hg1⟩
  · intro u v huv hd
    rw [hD_iff] at hd
    obtain ⟨_, b, hbu, hbv⟩ := hd
    exact hcliq b u v huv hbu hbv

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
      exact ⟨fun hall z hz => hz.elim (fun h => h ▸ hpxf) (hall z),
        fun hall z hzs => hall z (.inr hzs)⟩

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
        rw [hrec] at h; injection h with hxm; subst hxm
        have hnone := (minPosFilter_none_iff pos p xs).mp hrec
        refine ⟨List.mem_cons_self, hpx, fun z hz hpz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact Nat.le_refl _
        · rw [hnone z hzs] at hpz; cases hpz
      | some y =>
        rw [hrec] at h
        obtain ⟨hy_mem, hy_p, hy_min⟩ := minPosFilter_some_spec pos p xs hrec
        by_cases hle : pos x ≤ pos y
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h; subst h
          refine ⟨List.mem_cons_self, hpx, fun z hz hpz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hy_min z hzs hpz)
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h; subst h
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

private def peoDepAux {k : Nat} (vroot : Fin k) (par : Fin k → Fin k) : Nat → Fin k → Nat
  | 0, _ => 0
  | f + 1, b => if b = vroot then 0 else peoDepAux vroot par f (par b) + 1

theorem hasPEOSandwich_imp_hasTreeBagDecomp {n : Nat} {G₁ G₂ : Fin n → Fin n → Bool}
    (h : HasPEOSandwich G₁ G₂) : HasTreeBagDecomp G₁ G₂ := by
  obtain ⟨D, pos, ⟨_, hsym, hinj, hsimp⟩, hcov1, hsub2⟩ := h
  let vroot : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let highPred (u v : Fin n) : Bool := D u v && decide (pos u < pos v)
  let par (b : Fin (n + 1)) : Fin (n + 1) :=
    if hb : b.val < n then
      let u : Fin n := ⟨b.val, hb⟩
      match minPosFilter pos (highPred u) (finList n) with
      | none => vroot
      | some w => ⟨w.val, Nat.lt_trans w.isLt (Nat.lt_succ_self n)⟩
    else
      vroot
  let maxPos : Nat := (finList n).foldr (fun x acc => Nat.max (pos x) acc) 0 + 1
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
  let rankNode (b : Fin (n + 1)) : Nat :=
    if hb : b.val < n then maxPos - pos ⟨b.val, hb⟩ else 0
  have hpar_rank_lt : ∀ b : Fin (n + 1), b ≠ vroot → rankNode (par b) < rankNode b := by
    intro b hbne
    have hblt : b.val < n := by
      apply Classical.byContradiction; intro hge
      exact hbne (Fin.ext (by dsimp [vroot]; omega))
    let u : Fin n := ⟨b.val, hblt⟩
    have hru : rankNode b = maxPos - pos u := dif_pos hblt
    have hu_max := hpos_lt_max u
    dsimp only [par]
    rw [dif_pos hblt]
    cases hmin : minPosFilter pos (highPred u) (finList n) with
    | none =>
      have hrv : rankNode vroot = 0 := dif_neg (Nat.lt_irrefl n)
      rw [hrv, hru]; omega
    | some w =>
      obtain ⟨_, hw_p, _⟩ := minPosFilter_some_spec pos (highPred u) (finList n) hmin
      simp only [highPred, Bool.and_eq_true, decide_eq_true_eq] at hw_p
      have hrw : rankNode ⟨w.val, Nat.lt_trans w.isLt (Nat.lt_succ_self n)⟩ = maxPos - pos w :=
        dif_pos w.isLt
      have hw_max := hpos_lt_max w
      rw [hrw, hru]; omega
  have depAux_eq : ∀ (f₁ f₂ : Nat) (b : Fin (n + 1)),
      rankNode b ≤ f₁ → rankNode b ≤ f₂ →
      peoDepAux vroot par f₁ b = peoDepAux vroot par f₂ b := by
    intro f₁
    induction f₁ with
    | zero =>
      intro f₂ b hf1 _
      have hbn : b = vroot := by
        apply Classical.byContradiction; intro hne
        have := hpar_rank_lt b hne; omega
      subst hbn
      cases f₂ <;> simp [peoDepAux]
    | succ f₁' ih =>
      intro f₂ b hf1 hf2
      cases f₂ with
      | zero =>
        have hbn : b = vroot := by
          apply Classical.byContradiction; intro hne
          have := hpar_rank_lt b hne; omega
        subst hbn; simp [peoDepAux]
      | succ f₂' =>
        simp only [peoDepAux]
        by_cases hb : b = vroot
        · simp [hb]
        · simp only [hb, ↓reduceIte]
          have hlt := hpar_rank_lt b hb
          rw [ih f₂' (par b) (by omega) (by omega)]
  let dep (b : Fin (n + 1)) : Nat := peoDepAux vroot par (maxPos + 1) b
  have hrank_le : ∀ b : Fin (n + 1), rankNode b ≤ maxPos := by
    intro b; dsimp only [rankNode]; split <;> omega
  let t : FinRootedTree (n + 1) := {
    root := vroot
    parent := par
    depth := dep
    depth_root := by simp [dep, peoDepAux]
    parent_root := by dsimp [par, vroot]; rw [dif_neg (Nat.lt_irrefl n)]
    depth_parent := by
      intro b hbne
      dsimp only [dep]
      conv => rhs; simp only [peoDepAux]
      simp only [hbne, ↓reduceIte]
      have h1 := depAux_eq (maxPos + 1) maxPos (par b)
        (Nat.le_trans (hrank_le _) (Nat.le_succ _)) (hrank_le _)
      omega
  }
  let bag (b : Fin (n + 1)) (v : Fin n) : Bool :=
    if hb : b.val < n then
      let u : Fin n := ⟨b.val, hb⟩
      decide (u = v) || highPred u v
    else
      false
  let rootOf (v : Fin n) : Fin (n + 1) := ⟨v.val, Nat.lt_trans v.isLt (Nat.lt_succ_self n)⟩
  have hbag_par : ∀ (b : Fin (n + 1)) (v : Fin n),
      bag b v = true → b ≠ rootOf v → bag (t.parent b) v = true := by
    intro b v hbv hne_rv
    dsimp only [bag] at hbv
    split at hbv
    case isFalse hge => cases hbv
    case isTrue hblt =>
      let u : Fin n := ⟨b.val, hblt⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, highPred, Bool.and_eq_true] at hbv
      rcases hbv with rfl | ⟨hduv, hpos_uv⟩
      · exact absurd (Fin.ext rfl) hne_rv
      · have hp_u_v : highPred u v = true := by
          simp only [highPred, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hduv, hpos_uv⟩
        change bag (par b) v = true
        dsimp only [par]
        rw [dif_pos hblt]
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
          simp only [Bool.or_eq_true, decide_eq_true_eq, highPred, Bool.and_eq_true]
          by_cases hwv : w = v
          · exact .inl hwv
          · right
            refine ⟨hsimp u w v hduw hduv hpos_uw hpos_uv hwv, ?_⟩
            change pos w < pos v
            have : pos w ≠ pos v := fun h => hwv (hinj _ _ h)
            omega
  have hbag_not_vroot : ∀ (b : Fin (n + 1)) (v : Fin n), bag b v = true → b ≠ vroot := by
    intro b v hbv heq; subst heq; simp [bag, vroot] at hbv
  have hbag_anc_and_iter : ∀ (d : Nat) (b : Fin (n + 1)) (v : Fin n),
      t.depth b ≤ d → bag b v = true →
      anc t (rootOf v) b ∧ ∀ k ≤ t.depth b - t.depth (rootOf v), bag (iterParent t k b) v = true := by
    intro d
    induction d with
    | zero =>
      intro b v hd0 hbv
      exact absurd (eq_root_of_depth_zero t (by omega)) (hbag_not_vroot b v hbv)
    | succ d' ih =>
      intro b v hd hbv
      by_cases hbr : b = rootOf v
      · subst hbr
        refine ⟨anc_refl t _, fun k hk => ?_⟩
        rw [Nat.sub_self] at hk
        have hk0 : k = 0 := by omega
        subst hk0; exact hbv
      · have hb_not_vr : b ≠ vroot := hbag_not_vroot b v hbv
        have hdp : t.depth (t.parent b) + 1 = t.depth b := t.depth_parent b hb_not_vr
        have hbag_p : bag (t.parent b) v = true := hbag_par b v hbv hbr
        obtain ⟨hanc_p, hpath_p⟩ := ih (t.parent b) v (by omega) hbag_p
        refine ⟨anc_trans t hanc_p (anc_parent t b), fun k hk => ?_⟩
        cases k with
        | zero => exact hbv
        | succ k' =>
          simp only [iterParent]
          apply hpath_p k'
          have := hanc_p.1; omega
  refine ⟨n + 1, t, bag, rootOf, ?_, ?_, ?_⟩
  · intro v
    refine ⟨by dsimp only [bag, rootOf]; simp [v.isLt],
      fun hx => (hbag_anc_and_iter _ _ v (Nat.le_refl _) hx).1, ?_⟩
    intro x y hx hanc_vy hanc_yx
    obtain ⟨_, hiter⟩ := hbag_anc_and_iter _ x v (Nat.le_refl _) hx
    rw [← hanc_yx.2]
    apply hiter
    have := hanc_vy.1; have := hanc_yx.1; omega
  · intro u v huv hg1
    have hduv : D u v = true := hcov1 u v huv hg1
    by_cases hlt : pos u < pos v
    · refine ⟨rootOf u, by dsimp only [bag, rootOf]; simp [u.isLt], ?_⟩
      dsimp only [bag, rootOf]
      simp only [u.isLt, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq, highPred, Bool.and_eq_true]
      exact .inr ⟨hduv, hlt⟩
    · have hlt_vu : pos v < pos u := by
        have : pos u ≠ pos v := fun h => huv (hinj _ _ h); omega
      refine ⟨rootOf v, ?_, by dsimp only [bag, rootOf]; simp [v.isLt]⟩
      dsimp only [bag, rootOf]
      simp only [v.isLt, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq, highPred, Bool.and_eq_true]
      exact .inr ⟨by rw [hsym]; exact hduv, hlt_vu⟩
  · intro b u v huv hbu hbv
    dsimp only [bag] at hbu hbv
    split at hbu
    case isFalse hge => cases hbu
    case isTrue hblt =>
      simp only [hblt, ↓reduceDIte] at hbv
      let z : Fin n := ⟨b.val, hblt⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, highPred, Bool.and_eq_true] at hbu hbv
      have hduv : D u v = true := by
        rcases hbu with rfl | ⟨hdzu, hpzu⟩
        · rcases hbv with rfl | ⟨hdzv, _⟩
          · exact absurd rfl huv
          · exact hdzv
        · rcases hbv with rfl | ⟨_, _⟩
          · rw [hsym]; exact hdzu
          · exact hsimp z u v hdzu ‹_› hpzu ‹_› huv
      exact hsub2 u v huv hduv

theorem hasTreeBagDecomp_iff_hasPEOSandwich {n : Nat} (G₁ G₂ : Fin n → Fin n → Bool) :
    HasTreeBagDecomp G₁ G₂ ↔ HasPEOSandwich G₁ G₂ :=
  ⟨hasTreeBagDecomp_imp_hasPEOSandwich, hasPEOSandwich_imp_hasTreeBagDecomp⟩

/-! ### Finite Posets, Cover & Comparability Graphs, Order Duality, and Lattices -/

structure IsPoset {q : Nat} (le : Fin q → Fin q → Bool) : Prop where
  refl : ∀ x : Fin q, le x x = true
  antisymm : ∀ x y : Fin q, le x y = true → le y x = true → x = y
  trans : ∀ x y z : Fin q, le x y = true → le y z = true → le x z = true

def posetLt {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  le x y && decide (x ≠ y)

theorem posetLt_iff {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetLt le x y = true ↔ le x y = true ∧ x ≠ y := by
  simp [posetLt]

theorem posetLt_irrefl {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) :
  posetLt le x x = false := by simp [posetLt]

theorem posetLt_trans {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {x y z : Fin q} (hxy : posetLt le x y = true) (hyz : posetLt le y z = true) :
    posetLt le x z = true := by
  rw [posetLt_iff] at hxy hyz ⊢
  refine ⟨hp.trans x y z hxy.1 hyz.1, fun hxz => ?_⟩
  subst hxz; exact hxy.2 (hp.antisymm x y hxy.1 hyz.1)

def posetDirCover {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  posetLt le x y && !((finList q).any (fun z => posetLt le x z && posetLt le z y))

theorem posetDirCover_iff {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetDirCover le x y = true ↔
      posetLt le x y = true ∧ ∀ z : Fin q, ¬ (posetLt le x z = true ∧ posetLt le z y = true) := by
  simp only [posetDirCover, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  exact ⟨fun ⟨hlt, hall⟩ => ⟨hlt, fun z h => hall z (mem_finList z) h⟩,
    fun ⟨hlt, hall⟩ => ⟨hlt, fun z _ => hall z⟩⟩

def posetCover {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  posetDirCover le x y || posetDirCover le y x

def posetComp {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  posetLt le x y || posetLt le y x

theorem posetCover_irrefl {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) :
    posetCover le x x = false := by simp [posetCover, posetDirCover, posetLt]

theorem posetCover_symm {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetCover le x y = posetCover le y x := Bool.or_comm _ _

theorem posetComp_irrefl {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) :
    posetComp le x x = false := by simp [posetComp, posetLt]

theorem posetComp_symm {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetComp le x y = posetComp le y x := Bool.or_comm _ _

def PosetChainBags {q : Nat} (le : Fin q → Fin q → Bool) : Prop :=
  HasTreeBagDecomp (posetCover le) (posetComp le)

theorem posetChainBags_iff_peo {q : Nat} (le : Fin q → Fin q → Bool) :
    PosetChainBags le ↔ HasPEOSandwich (posetCover le) (posetComp le) :=
  hasTreeBagDecomp_iff_hasPEOSandwich (posetCover le) (posetComp le)

/-- Dual partial order `leᵒᵖ`. -/
def flipLe {q : Nat} (le : Fin q → Fin q → Bool) : Fin q → Fin q → Bool :=
  fun x y => le y x

theorem isPoset_flipLe {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le) :
    IsPoset (flipLe le) where
  refl := hp.refl
  antisymm := fun x y hxy hyx => hp.antisymm x y hyx hxy
  trans := fun x y z hxy hyz => hp.trans z y x hyz hxy

theorem posetLt_flipLe {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetLt (flipLe le) x y = posetLt le y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [posetLt, flipLe, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h, hne⟩ => ⟨h, hne.symm⟩, fun ⟨h, hne⟩ => ⟨h, hne.symm⟩⟩

theorem posetDirCover_flipLe {q : Nat} (le : Fin q → Fin q → Bool) (x y : Fin q) :
    posetDirCover (flipLe le) x y = posetDirCover le y x := by
  apply Bool.eq_iff_iff.mpr
  rw [posetDirCover_iff, posetDirCover_iff, posetLt_flipLe]
  refine ⟨fun ⟨h, hall⟩ => ⟨h, fun z ⟨h1, h2⟩ => ?_⟩,
    fun ⟨h, hall⟩ => ⟨h, fun z ⟨h1, h2⟩ => ?_⟩⟩
  · apply hall z
    rw [posetLt_flipLe, posetLt_flipLe]
    exact ⟨h2, h1⟩
  · rw [posetLt_flipLe] at h1 h2
    exact hall z ⟨h2, h1⟩

theorem posetCover_flipLe {q : Nat} (le : Fin q → Fin q → Bool) :
    posetCover (flipLe le) = posetCover le := by
  funext x y
  dsimp only [posetCover]
  rw [posetDirCover_flipLe, posetDirCover_flipLe]
  exact Bool.or_comm _ _

theorem posetComp_flipLe {q : Nat} (le : Fin q → Fin q → Bool) :
    posetComp (flipLe le) = posetComp le := by
  funext x y
  dsimp only [posetComp]
  rw [posetLt_flipLe, posetLt_flipLe]
  exact Bool.or_comm _ _

/-- Least upper bound (`join`) predicate in `(Fin q, le)`. -/
def IsJoinOf {q : Nat} (le : Fin q → Fin q → Bool) (x y s : Fin q) : Prop :=
  le x s = true ∧ le y s = true ∧ ∀ z : Fin q, le x z = true → le y z = true → le s z = true

/-- Greatest lower bound (`meet`) predicate in `(Fin q, le)`. -/
def IsMeetOf {q : Nat} (le : Fin q → Fin q → Bool) (x y m : Fin q) : Prop :=
  le m x = true ∧ le m y = true ∧ ∀ z : Fin q, le z x = true → le z y = true → le z m = true

/-- Finite lattice predicate: partial order with all binary joins and all binary meets. -/
def IsLattice {q : Nat} (le : Fin q → Fin q → Bool) : Prop :=
  IsPoset le ∧
  (∀ x y : Fin q, ∃ s : Fin q, IsJoinOf le x y s) ∧
  (∀ x y : Fin q, ∃ m : Fin q, IsMeetOf le x y m)

/-! ## Section 2: Universal Bounded-Poset Lattice Necessity via Unseparated Bowties -/

/-- Internal walk in `D` from `u` to `v` with internal vertices `W`. -/
def IsDWalk {V : Type} (D : V → V → Bool) : V → List V → V → Prop
  | u, [], v => D u v = true
  | u, w :: ws, v => D u w = true ∧ IsDWalk D w ws v

theorem isDWalk_append {V : Type} {D : V → V → Bool} :
    ∀ {W₁ W₂ : List V} {u m v : V},
      IsDWalk D u W₁ m → IsDWalk D m W₂ v → IsDWalk D u (W₁ ++ m :: W₂) v
  | [], _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | _ :: _, _, _, _, _, ⟨h1, hr⟩, h2 => ⟨h1, isDWalk_append hr h2⟩

theorem isDWalk_rev {V : Type} {D : V → V → Bool} (hsym : ∀ a b, D a b = D b a) :
    ∀ {W : List V} {u v : V}, IsDWalk D u W v → IsDWalk D v W.reverse u
  | [], u, v, h => by simpa [IsDWalk, hsym u v] using h
  | w :: ws, u, v, ⟨huw, hrest⟩ => by
    simp only [List.reverse_cons]
    exact isDWalk_append (isDWalk_rev hsym hrest) (by dsimp only [IsDWalk]; rw [hsym]; exact huw)

theorem isDWalk_mono {n : Nat} {G₁ D : Fin n → Fin n → Bool}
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
        rw [hflt] at hmem; nomatch hmem
      refine ⟨[], ?_, fun _ hm => nomatch hm⟩
      dsimp only [IsDWalk, posetCover]; rw [hdir]; rfl
    | cons z zs =>
      cases c with
      | zero => rw [hflt] at hcnt; simp at hcnt
      | succ c' =>
        have hz_mem : z ∈ (finList q).filter (betweenPred le x y) := by
          rw [hflt]; exact List.mem_cons_self
        have hz_pred : betweenPred le x y z = true := (List.mem_filter.mp hz_mem).2
        have hxz : posetLt le x z = true := (Bool.and_eq_true _ _).mp hz_pred |>.1
        have hzy : posetLt le z y = true := (Bool.and_eq_true _ _).mp hz_pred |>.2
        have hlt_xz : ((finList q).filter (betweenPred le x z)).length <
            ((finList q).filter (betweenPred le x y)).length := by
          refine filter_length_lt_of_strict (fun w hw => ?_) (mem_finList z) ?_ hz_pred
          · dsimp only [betweenPred] at hw ⊢
            rw [Bool.and_eq_true] at hw ⊢
            exact ⟨hw.1, posetLt_trans hp hw.2 hzy⟩
          · dsimp only [betweenPred]; rw [posetLt_irrefl, Bool.and_false]
        have hlt_zy : ((finList q).filter (betweenPred le z y)).length <
            ((finList q).filter (betweenPred le x y)).length := by
          refine filter_length_lt_of_strict (fun w hw => ?_) (mem_finList z) ?_ hz_pred
          · dsimp only [betweenPred] at hw ⊢
            rw [Bool.and_eq_true] at hw ⊢
            exact ⟨posetLt_trans hp hxz hw.1, hw.2⟩
          · dsimp only [betweenPred]; rw [posetLt_irrefl, Bool.false_and]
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

theorem exists_cover_walk {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {x y : Fin q} (hxy : posetLt le x y = true) :
    ∃ W : List (Fin q),
      IsDWalk (posetCover le) x W y ∧
      ∀ z ∈ W, posetLt le x z = true ∧ posetLt le z y = true :=
  exists_cover_walk_aux hp _ (Nat.le_refl _) hxy

/-- Linear consecutive pair predicate along a list. -/
def LinearConsec {V : Type} : List V → V → V → Prop
  | [], _, _ => False
  | [_], _, _ => False
  | z₁ :: z₂ :: zs, x, y =>
      (x = z₁ ∧ y = z₂) ∨ (x = z₂ ∧ y = z₁) ∨ LinearConsec (z₂ :: zs) x y

theorem linearConsec_symm {V : Type} :
    ∀ (L : List V) (x y : V), LinearConsec L x y → LinearConsec L y x
  | [], _, _, h => nomatch h
  | [_], _, _, h => nomatch h
  | _ :: _ :: zs, x, y, h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hr
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inr (linearConsec_symm _ x y hr))

theorem linearConsec_append_right {V : Type} :
    ∀ (A B : List V) (x y : V), LinearConsec A x y → LinearConsec (A ++ B) x y
  | [], _, _, _, h => nomatch h
  | [_], _, _, _, h => nomatch h
  | z₁ :: z₂ :: zs, B, x, y, h => by
    simp only [List.cons_append, LinearConsec] at h ⊢
    rcases h with h1 | h2 | hr
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (linearConsec_append_right (z₂ :: zs) B x y hr))

theorem linearConsec_append_left {V : Type} :
    ∀ (A B : List V) (x y : V), LinearConsec B x y → LinearConsec (A ++ B) x y
  | [], B, x, y, h => by simpa using h
  | [a], B, x, y, h => by
    cases B with
    | nil => nomatch h
    | cons b bs =>
      simp only [List.cons_append, List.nil_append, LinearConsec]
      exact .inr (.inr h)
  | a₁ :: a₂ :: as, B, x, y, h => by
    simp only [List.cons_append, LinearConsec]
    exact .inr (.inr (linearConsec_append_left (a₂ :: as) B x y h))

theorem linearConsec_reverse {V : Type} :
    ∀ (L : List V) (x y : V), LinearConsec L x y → LinearConsec L.reverse x y
  | [], _, _, h => nomatch h
  | [_], _, _, h => nomatch h
  | z₁ :: z₂ :: zs, x, y, h => by
    have hrev : (z₁ :: z₂ :: zs).reverse = (z₂ :: zs).reverse ++ [z₁] := by
      simp [List.reverse_cons]
    rw [hrev]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hr
    · have htail : (y :: zs).reverse = zs.reverse ++ [y] := by simp [List.reverse_cons]
      rw [htail, List.append_assoc]
      exact linearConsec_append_left zs.reverse [y, x] _ _ (.inr (.inl ⟨rfl, rfl⟩))
    · have htail : (x :: zs).reverse = zs.reverse ++ [x] := by simp [List.reverse_cons]
      rw [htail, List.append_assoc]
      exact linearConsec_append_left zs.reverse [x, y] _ _ (.inl ⟨rfl, rfl⟩)
    · exact linearConsec_append_right _ [z₁] x y (linearConsec_reverse (z₂ :: zs) x y hr)

/-- Cyclic consecutive pair predicate on `first :: rest`. -/
def CycConsecPair {V : Type} (first : V) : List V → V → V → Prop
  | [], _, _ => False
  | [z], x, y => (x = z ∧ y = first) ∨ (x = first ∧ y = z)
  | z₁ :: z₂ :: zs, x, y =>
      (x = z₁ ∧ y = z₂) ∨ (x = z₂ ∧ y = z₁) ∨ CycConsecPair first (z₂ :: zs) x y

theorem cycConsecPair_of_linearConsec {V : Type} (first : V) :
    ∀ (L : List V) (x y : V), LinearConsec L x y → CycConsecPair first L x y
  | [], _, _, h => nomatch h
  | [_], _, _, h => nomatch h
  | _ :: _ :: zs, x, y, h => by
    rcases h with h1 | h2 | hr
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (cycConsecPair_of_linearConsec first (_ :: zs) x y hr))

theorem cycConsecPair_wrap_tail {V : Type} (first : V) :
    ∀ (A : List V) (b : V) (W : List V) (x y : V),
      LinearConsec (b :: W ++ [first]) x y →
      CycConsecPair first (A ++ b :: W) x y
  | [], b, W, x, y, h => by
    induction W generalizing b with
    | nil =>
      simp only [List.nil_append, LinearConsec, CycConsecPair] at h ⊢
      rcases h with h1 | h2 | hf
      · exact .inl h1
      · exact .inr h2
      · nomatch hf
    | cons w ws ih =>
      simp only [List.cons_append, LinearConsec, CycConsecPair] at h ⊢
      rcases h with h1 | h2 | hr
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (ih w hr))
  | a :: as, b, W, x, y, h => by
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, CycConsecPair]
      exact .inr (.inr (cycConsecPair_wrap_tail first [] b W x y h))
    | cons a₂ as' =>
      simp only [List.cons_append, CycConsecPair]
      exact .inr (.inr (cycConsecPair_wrap_tail first (a₂ :: as') b W x y h))

/-- Helper translating `IsDWalk` around `first :: rest` (`IsDWalk D first rest first`) into `SimpleCycle`. -/
private theorem cycle_edges_of_closed_dwalk {V : Type} {D : V → V → Bool} (first : V) :
    ∀ (L : List V),
      (∀ (i : Nat), (hi : i + 1 < L.length) → D (L[i]'(by omega)) (L[i + 1]'hi) = true) →
      (∀ (hpos : 0 < L.length), D (L[L.length - 1]'(by omega)) first = true) →
      L.head? = some first →
      ∀ i (hi : i < L.length),
        D (L[i]'hi) (L[cycNext L.length i]'(cycNext_lt hi)) = true := by
  intro L hstep hlast hhead i hi
  unfold cycNext
  by_cases hwrap : i + 1 = L.length
  · simp only [hwrap, ↓reduceIte]
    cases L with
    | nil => nomatch hi
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hi_eq : i = (a :: as).length - 1 := by omega
      subst hi_eq
      exact hlast (by simp)
  · simp only [hwrap, ↓reduceIte]
    exact hstep i (by omega)

private theorem dwalk_step_and_last {V : Type} {D : V → V → Bool} :
    ∀ (u : V) (W : List V) (f : V), IsDWalk D u W f →
      (∀ (i : Nat) (hi : i + 1 < (u :: W).length),
        D ((u :: W)[i]'(by omega)) ((u :: W)[i + 1]'hi) = true) ∧
      D ((u :: W)[(u :: W).length - 1]'(by simp)) f = true
  | u, [], f, h => by
    refine ⟨fun i hi => ?_, by simpa using h⟩
    simp at hi
  | u, w :: ws, f, ⟨huw, hrest⟩ => by
    obtain ⟨hstep, hlast⟩ := dwalk_step_and_last w ws f hrest
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => simpa using huw
      | succ i' => exact hstep i' (Nat.lt_of_succ_lt_succ hi)
    · simpa using hlast

/-- On a `Nodup` list `cyc = first :: rest`, `CycConsecPair first cyc cyc[i] cyc[j]` rules out
`NonConsec cyc.length i j`. -/
private theorem cycConsecPair_index_rel {V : Type} (first : V) :
    ∀ (L : List V) (offset : Nat) (cyc : List V),
      cyc.Nodup →
      (∀ t (ht : t < L.length), ∃ (hc : offset + t < cyc.length),
        L[t]'ht = cyc[offset + t]'hc) →
      offset + L.length = cyc.length →
      cyc.head? = some first →
      ∀ {i j : Nat} (hi : i < cyc.length) (hj : j < cyc.length),
        i < j →
        CycConsecPair first L (cyc[i]'hi) (cyc[j]'hj) →
        j = i + 1 ∨ (i = 0 ∧ j + 1 = cyc.length)
  | [], _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | [z], offset, cyc, hnd, hmap, hlen, hhead, i, j, hi, hj, hij, h => by
    obtain ⟨hc0, hz_eq⟩ := hmap 0 (by simp)
    simp only [List.getElem_cons_zero] at hz_eq
    cases cyc with
    | nil => nomatch hi
    | cons c0 cs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hc0_zero : (c0 :: cs)[0]'(by simp) = c0 := rfl
      simp only [CycConsecPair] at h
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hz_eq] at hx; rw [← hc0_zero] at hy
        have hi_eq : i = offset + 0 :=
          Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hi hc0 hne hx
        have hj_eq : j = 0 :=
          Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hj (by simp) hne hy
        omega
      · rw [← hc0_zero] at hx; rw [hz_eq] at hy
        have hi_eq : i = 0 :=
          Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hi (by simp) hne hx
        have hj_eq : j = offset + 0 :=
          Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hj hc0 hne hy
        simp only [List.length_singleton] at hlen
        exact .inr ⟨hi_eq, by omega⟩
  | z₁ :: z₂ :: zs, offset, cyc, hnd, hmap, hlen, hhead, i, j, hi, hj, hij, h => by
    obtain ⟨hc0, hz1_eq⟩ := hmap 0 (by simp)
    obtain ⟨hc1, hz2_eq⟩ := hmap 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hz1_eq hz2_eq
    simp only [CycConsecPair] at h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | hr
    · rw [hz1_eq] at hx; rw [hz2_eq] at hy
      have hi_eq : i = offset + 0 :=
        Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hi hc0 hne hx
      have hj_eq : j = offset + 1 :=
        Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hj hc1 hne hy
      exact .inl (by omega)
    · rw [hz2_eq] at hx; rw [hz1_eq] at hy
      have hi_eq : i = offset + 1 :=
        Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hi hc1 hne hx
      have hj_eq : j = offset + 0 :=
        Classical.byContradiction fun hne => getElem_ne_of_nodup hnd hj hc0 hne hy
      omega
    · apply cycConsecPair_index_rel first (z₂ :: zs) (offset + 1) cyc hnd _ _ hhead hi hj hij hr
      · intro t ht
        obtain ⟨hct, heqt⟩ := hmap (t + 1) (by simp at ht ⊢; omega)
        have hidx : offset + 1 + t = offset + (t + 1) := by omega
        refine ⟨by omega, ?_⟩
        simpa [hidx] using heqt
      · simp at hlen ⊢; omega

theorem not_nonConsec_of_cycConsecPair {V : Type} {first : V} {rest : List V}
    (hnd : (first :: rest).Nodup)
    {i j : Nat} (hi : i < (first :: rest).length) (hj : j < (first :: rest).length)
    (hnc : NonConsec (first :: rest).length i j)
    (hcp : CycConsecPair first (first :: rest) ((first :: rest)[i]'hi) ((first :: rest)[j]'hj)) :
    False := by
  have hrel := cycConsecPair_index_rel first (first :: rest) 0 (first :: rest) hnd
    (fun t ht => ⟨by omega, by simp⟩) (by omega) rfl hi hj hnc.1 hcp
  rcases hrel with h1 | h2
  · exact hnc.2.1 h1
  · exact hnc.2.2 h2

/-- Induced (chordless) `D`-walk predicate from `u` to `v` with internal vertices `W`. -/
def IsInducedDWalk {V : Type} (D : V → V → Bool) (u : V) (W : List V) (v : V) : Prop :=
  IsDWalk D u W v ∧
  (u :: W ++ [v]).Nodup ∧
  ∀ x ∈ (u :: W ++ [v]), ∀ y ∈ (u :: W ++ [v]),
    D x y = true → LinearConsec (u :: W ++ [v]) x y

/-- Split `L` at any element `u ∈ L`: `L = A ++ u :: B` with `IsDWalk` suffix preserved. -/
private theorem split_dwalk_at_mem {V : Type} {D : V → V → Bool} :
    ∀ {W : List V} {s u v : V},
      u ∈ W → IsDWalk D s W v →
      ∃ B : List V, B.length < W.length ∧ (∀ z ∈ B, z ∈ W) ∧ IsDWalk D u B v
  | [], _, _, _, hm, _ => nomatch hm
  | w :: ws, s, u, v, hm, ⟨_, hrest⟩ => by
    rcases List.mem_cons.mp hm with rfl | hws
    · exact ⟨ws, Nat.lt_succ_self _, fun z hz => List.mem_cons_of_mem _ hz, hrest⟩
    · obtain ⟨B, hlen, hsub, hB⟩ := split_dwalk_at_mem hws hrest
      exact ⟨B, Nat.lt_trans hlen (Nat.lt_succ_self _),
        fun z hz => List.mem_cons_of_mem _ (hsub z hz), hB⟩

/-- Split `W` (`D u w₀ = true`) at the **last** element `wStar` satisfying `D u wStar = true`. -/
private theorem split_last_neighbor {V : Type} {D : V → V → Bool} (u : V) :
    ∀ {W : List V} {s v : V},
      IsDWalk D s W v →
      (∃ w ∈ W, D u w = true) →
      ∃ (wStar : V) (W₂ : List V),
        wStar ∈ W ∧
        W₂.length < W.length ∧
        (∀ z ∈ W₂, z ∈ W) ∧
        D u wStar = true ∧
        (∀ z ∈ W₂, D u z = false) ∧
        IsDWalk D wStar W₂ v
  | [], _, _, _, ⟨w, hm, _⟩ => nomatch hm
  | w :: ws, s, v, ⟨_, hrest⟩, hex => by
    by_cases hex_tail : ∃ z ∈ ws, D u z = true
    · obtain ⟨wStar, W₂, hm_ws, hlen, hsub, hdu, hfalse, hw⟩ :=
        split_last_neighbor u hrest hex_tail
      exact ⟨wStar, W₂, List.mem_cons_of_mem _ hm_ws,
        Nat.lt_trans hlen (Nat.lt_succ_self _),
        fun z hz => List.mem_cons_of_mem _ (hsub z hz), hdu, hfalse, hw⟩
    · obtain ⟨w', hm', hdu'⟩ := hex
      rcases List.mem_cons.mp hm' with rfl | hws'
      · refine ⟨w', ws, List.mem_cons_self, Nat.lt_succ_self _,
          fun z hz => List.mem_cons_of_mem _ hz, hdu', ?_, hrest⟩
        intro z hz
        apply Bool.eq_false_iff.mpr
        intro htrue
        exact hex_tail ⟨z, hz, htrue⟩
      · exact False.elim (hex_tail ⟨w', hws', hdu'⟩)

/-- **Induced Path Extraction (`exists_induced_dwalk`)**:
In any irreflexive symmetric graph `D`, every walk `IsDWalk D u W v` between `u ≠ v` can be
shortcut to an induced (chordless) `Nodup` path `W'` whose internal vertices form a subset of `W`. -/
theorem exists_induced_dwalk {V : Type} [DecidableEq V] {D : V → V → Bool}
    (hirr : ∀ a, D a a = false) (hsym : ∀ a b, D a b = D b a) :
    ∀ (k : Nat) {u v : V} {W : List V},
      W.length ≤ k → u ≠ v → IsDWalk D u W v →
      ∃ W' : List V, (∀ z ∈ W', z ∈ W) ∧ IsInducedDWalk D u W' v
  | k, u, v, W, hlen, huv, hwalk => by
    by_cases hduv : D u v = true
    · refine ⟨[], fun _ hm => False.elim (List.not_mem_nil hm), ?_⟩
      refine ⟨hduv, by simp [huv], ?_⟩
      intro x hx y hy hdxy
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx hy
      rcases hx with hx_eq | hx_eq | hnil
      · subst x
        rcases hy with hy_eq | hy_eq | hnil
        · subst y; rw [hirr] at hdxy; cases hdxy
        · subst y; exact .inl ⟨rfl, rfl⟩
        · nomatch hnil
      · subst x
        rcases hy with hy_eq | hy_eq | hnil
        · subst y; exact .inr (.inl ⟨rfl, rfl⟩)
        · subst y; rw [hirr] at hdxy; cases hdxy
        · nomatch hnil
      · nomatch hnil
    · have hduv_f : D u v = false := Bool.eq_false_iff.mpr hduv
      cases W with
      | nil => exact absurd hwalk hduv
      | cons w₀ ws =>
        cases k with
        | zero => simp at hlen
        | succ k' =>
          by_cases hu_mem : u ∈ (w₀ :: ws)
          · obtain ⟨B, hB_lt, hB_sub, hB_walk⟩ := split_dwalk_at_mem hu_mem hwalk
            obtain ⟨W', hW'_sub, hind⟩ :=
              exists_induced_dwalk hirr hsym k' (by omega) huv hB_walk
            exact ⟨W', fun z hz => hB_sub z (hW'_sub z hz), hind⟩
          · have hex : ∃ w ∈ (w₀ :: ws), D u w = true := ⟨w₀, List.mem_cons_self, hwalk.1⟩
            obtain ⟨wStar, W₂, hwStar_mem, hW₂_lt, hW₂_sub, hdu_wStar, hW₂_false, hW₂_walk⟩ :=
              split_last_neighbor u hwalk hex
            have hwStar_ne_v : wStar ≠ v := fun heq => by
              subst heq; rw [hdu_wStar] at hduv_f; cases hduv_f
            obtain ⟨W₂', hW₂'_sub, hw₂_walk, hw₂_nd, hw₂_consec⟩ :=
              exists_induced_dwalk hirr hsym k' (by omega) hwStar_ne_v hW₂_walk
            refine ⟨wStar :: W₂', ?_, ⟨hdu_wStar, hw₂_walk⟩, ?_, ?_⟩
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hzs
              · exact hwStar_mem
              · exact hW₂_sub z (hW₂'_sub z hzs)
            · simp only [List.cons_append]
              rw [List.nodup_cons]
              refine ⟨?_, hw₂_nd⟩
              intro hu_in
              simp only [List.mem_cons, List.mem_append] at hu_in
              rcases hu_in with rfl | hu_w2 | (rfl | hnil)
              · exact hu_mem hwStar_mem
              · exact hu_mem (hW₂_sub u (hW₂'_sub u hu_w2))
              · exact huv rfl
              · nomatch hnil
            · intro x hx y hy hdxy
              have hu_no_tail : ∀ z ∈ (W₂' ++ [v]), D u z = false := by
                intro z hz
                rcases List.mem_append.mp hz with hz2 | hzv
                · exact hW₂_false z (hW₂'_sub z hz2)
                · rcases List.mem_cons.mp hzv with rfl | hnil
                  · exact hduv_f
                  · nomatch hnil
              simp only [List.cons_append, List.mem_cons] at hx hy
              rcases hx with rfl | hx_rest
              · rcases hy with rfl | rfl | hy_tail
                · rw [hirr] at hdxy; cases hdxy
                · exact .inl ⟨rfl, rfl⟩
                · rw [hu_no_tail y hy_tail] at hdxy; cases hdxy
              · rcases hy with rfl | hy_rest
                · rcases hx_rest with rfl | hx_tail
                  · exact .inr (.inl ⟨rfl, rfl⟩)
                  · rw [hsym, hu_no_tail x hx_tail] at hdxy; cases hdxy
                · exact .inr (.inr (hw₂_consec x (List.mem_cons.mpr hx_rest) y (List.mem_cons.mpr hy_rest) hdxy))

/-! ### Unseparated Bowties and Tightening -/

/-- Unseparated 4-element bowtie `(a₁, a₂, b₁, b₂)` in `(Fin q, le)`:
`a₁, a₂` are incomparable lower bounds of incomparable `b₁, b₂`, with NO single separating
element `m` satisfying `a₁, a₂ ≤ m ≤ b₁, b₂`. -/
def IsUnsepBowtie {q : Nat} (le : Fin q → Fin q → Bool) (a₁ a₂ b₁ b₂ : Fin q) : Prop :=
  le a₁ b₁ = true ∧ le a₁ b₂ = true ∧ le a₂ b₁ = true ∧ le a₂ b₂ = true ∧
  le a₁ a₂ = false ∧ le a₂ a₁ = false ∧
  le b₁ b₂ = false ∧ le b₂ b₁ = false ∧
  ∀ m : Fin q, ¬ (le a₁ m = true ∧ le a₂ m = true ∧ le m b₁ = true ∧ le m b₂ = true)

/-- Tightened unseparated bowtie: `a₁, a₂` are maximal common lower bounds of `{b₁, b₂}`, and
`b₁, b₂` are minimal common upper bounds of `{a₁, a₂}`. -/
def IsTightBowtie {q : Nat} (le : Fin q → Fin q → Bool) (a₁ a₂ b₁ b₂ : Fin q) : Prop :=
  IsUnsepBowtie le a₁ a₂ b₁ b₂ ∧
  (∀ z : Fin q, posetLt le a₁ z = true → ¬ (le z b₁ = true ∧ le z b₂ = true)) ∧
  (∀ z : Fin q, posetLt le a₂ z = true → ¬ (le z b₁ = true ∧ le z b₂ = true)) ∧
  (∀ z : Fin q, posetLt le z b₁ = true → ¬ (le a₁ z = true ∧ le a₂ z = true)) ∧
  (∀ z : Fin q, posetLt le z b₂ = true → ¬ (le a₁ z = true ∧ le a₂ z = true))

private def downCount {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) : Nat :=
  ((finList q).filter (fun w => le w x)).length

private theorem downCount_le_of_le {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {x y : Fin q} (hxy : le x y = true) : downCount le x ≤ downCount le y := by
  dsimp only [downCount]
  have hle : ∀ l : List (Fin q),
      (l.filter (fun w => le w x)).length ≤ (l.filter (fun w => le w y)).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons w ws ih =>
      simp only [List.filter_cons]
      cases hwx : le w x with
      | false => cases le w y <;> simp <;> omega
      | true =>
        rw [hp.trans w x y hwx hxy]
        simp; omega
  exact hle (finList q)

private theorem downCount_lt_of_lt {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {x y : Fin q} (hxy : posetLt le x y = true) : downCount le x < downCount le y := by
  rw [posetLt_iff] at hxy
  dsimp only [downCount]
  refine filter_length_lt_of_strict (fun w hw => hp.trans w x y hw hxy.1) (mem_finList y) ?_ (hp.refl y)
  apply Bool.eq_false_iff.mpr
  intro hyx
  exact hxy.2 (hp.antisymm x y hxy.1 hyx)

private def bowtieGap {q : Nat} (le : Fin q → Fin q → Bool) (a₁ a₂ b₁ b₂ : Fin q) : Nat :=
  (downCount le b₁ - downCount le a₁) + (downCount le b₂ - downCount le a₂)

private theorem tighten_unsepBowtie_aux {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le) :
    ∀ (fuel : Nat) {a₁ a₂ b₁ b₂ : Fin q},
      bowtieGap le a₁ a₂ b₁ b₂ ≤ fuel →
      IsUnsepBowtie le a₁ a₂ b₁ b₂ →
      ∃ a₁' a₂' b₁' b₂' : Fin q, IsTightBowtie le a₁' a₂' b₁' b₂'
  | fuel, a₁, a₂, b₁, b₂, hgap, hub => by
    obtain ⟨h11, h12, h21, h22, ha12, ha21, hb12, hb21, hno_sep⟩ := hub
    have hdc11 := downCount_le_of_le hp h11
    have hdc22 := downCount_le_of_le hp h22
    -- Check tightening for `a₁`:
    by_cases hex_a1 : ∃ z : Fin q, posetLt le a₁ z = true ∧ le z b₁ = true ∧ le z b₂ = true
    · obtain ⟨z, hz_lt, hzb1, hzb2⟩ := hex_a1
      cases fuel with
      | zero =>
        have hlt := downCount_lt_of_lt hp hz_lt
        have hle := downCount_le_of_le hp hzb1
        dsimp [bowtieGap] at hgap; omega
      | succ f' =>
        have hlt := downCount_lt_of_lt hp hz_lt
        have hle := downCount_le_of_le hp hzb1
        have hz_a1 := (posetLt_iff le a₁ z).mp hz_lt |>.1
        have hza2 : le z a₂ = false := Bool.eq_false_iff.mpr fun h => by
          rw [hp.trans a₁ z a₂ hz_a1 h] at ha12; cases ha12
        have ha2z : le a₂ z = false := Bool.eq_false_iff.mpr fun h =>
          hno_sep z ⟨hz_a1, h, hzb1, hzb2⟩
        refine tighten_unsepBowtie_aux hp f' (a₁ := z) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
          (by dsimp [bowtieGap] at hgap ⊢; omega)
          ⟨hzb1, hzb2, h21, h22, hza2, ha2z, hb12, hb21, fun m ⟨hm1, hm2, hm3, hm4⟩ =>
            hno_sep m ⟨hp.trans a₁ z m hz_a1 hm1, hm2, hm3, hm4⟩⟩
    · by_cases hex_a2 : ∃ z : Fin q, posetLt le a₂ z = true ∧ le z b₁ = true ∧ le z b₂ = true
      · obtain ⟨z, hz_lt, hzb1, hzb2⟩ := hex_a2
        cases fuel with
        | zero =>
          have hlt := downCount_lt_of_lt hp hz_lt
          have hle := downCount_le_of_le hp hzb2
          dsimp [bowtieGap] at hgap; omega
        | succ f' =>
          have hlt := downCount_lt_of_lt hp hz_lt
          have hle := downCount_le_of_le hp hzb2
          have hz_a2 := (posetLt_iff le a₂ z).mp hz_lt |>.1
          have hza1 : le z a₁ = false := Bool.eq_false_iff.mpr fun h => by
            rw [hp.trans a₂ z a₁ hz_a2 h] at ha21; cases ha21
          have ha1z : le a₁ z = false := Bool.eq_false_iff.mpr fun h =>
            hno_sep z ⟨h, hz_a2, hzb1, hzb2⟩
          refine tighten_unsepBowtie_aux hp f' (a₁ := a₁) (a₂ := z) (b₁ := b₁) (b₂ := b₂)
            (by dsimp [bowtieGap] at hgap ⊢; omega)
            ⟨h11, h12, hzb1, hzb2, ha1z, hza1, hb12, hb21, fun m ⟨hm1, hm2, hm3, hm4⟩ =>
              hno_sep m ⟨hm1, hp.trans a₂ z m hz_a2 hm2, hm3, hm4⟩⟩
      · by_cases hex_b1 : ∃ z : Fin q, posetLt le z b₁ = true ∧ le a₁ z = true ∧ le a₂ z = true
        · obtain ⟨z, hz_lt, ha1z, ha2z⟩ := hex_b1
          cases fuel with
          | zero =>
            have hlt := downCount_lt_of_lt hp hz_lt
            have hle := downCount_le_of_le hp ha1z
            dsimp [bowtieGap] at hgap; omega
          | succ f' =>
            have hlt := downCount_lt_of_lt hp hz_lt
            have hle := downCount_le_of_le hp ha1z
            have hzb1 := (posetLt_iff le z b₁).mp hz_lt |>.1
            have hzb2 : le z b₂ = false := Bool.eq_false_iff.mpr fun h =>
              hno_sep z ⟨ha1z, ha2z, hzb1, h⟩
            have hb2z : le b₂ z = false := Bool.eq_false_iff.mpr fun h => by
              rw [hp.trans b₂ z b₁ h hzb1] at hb21; cases hb21
            refine tighten_unsepBowtie_aux hp f' (a₁ := a₁) (a₂ := a₂) (b₁ := z) (b₂ := b₂)
              (by dsimp [bowtieGap] at hgap ⊢; omega)
              ⟨ha1z, h12, ha2z, h22, ha12, ha21, hzb2, hb2z, fun m ⟨hm1, hm2, hm3, hm4⟩ =>
                hno_sep m ⟨hm1, hm2, hp.trans m z b₁ hm3 hzb1, hm4⟩⟩
        · by_cases hex_b2 : ∃ z : Fin q, posetLt le z b₂ = true ∧ le a₁ z = true ∧ le a₂ z = true
          · obtain ⟨z, hz_lt, ha1z, ha2z⟩ := hex_b2
            cases fuel with
            | zero =>
              have hlt := downCount_lt_of_lt hp hz_lt
              have hle := downCount_le_of_le hp ha2z
              dsimp [bowtieGap] at hgap; omega
            | succ f' =>
              have hlt := downCount_lt_of_lt hp hz_lt
              have hle := downCount_le_of_le hp ha2z
              have hzb2 := (posetLt_iff le z b₂).mp hz_lt |>.1
              have hzb1 : le z b₁ = false := Bool.eq_false_iff.mpr fun h =>
                hno_sep z ⟨ha1z, ha2z, h, hzb2⟩
              have hb1z : le b₁ z = false := Bool.eq_false_iff.mpr fun h => by
                rw [hp.trans b₁ z b₂ h hzb2] at hb12; cases hb12
              refine tighten_unsepBowtie_aux hp f' (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := z)
                (by dsimp [bowtieGap] at hgap ⊢; omega)
                ⟨h11, ha1z, h21, ha2z, ha12, ha21, hb1z, hzb1, fun m ⟨hm1, hm2, hm3, hm4⟩ =>
                  hno_sep m ⟨hm1, hm2, hm3, hp.trans m z b₂ hm4 hzb2⟩⟩
          · refine ⟨a₁, a₂, b₁, b₂, ⟨h11, h12, h21, h22, ha12, ha21, hb12, hb21, hno_sep⟩,
              fun z hz ⟨h1, h2⟩ => hex_a1 ⟨z, hz, h1, h2⟩,
              fun z hz ⟨h1, h2⟩ => hex_a2 ⟨z, hz, h1, h2⟩,
              fun z hz ⟨h1, h2⟩ => hex_b1 ⟨z, hz, h1, h2⟩,
              fun z hz ⟨h1, h2⟩ => hex_b2 ⟨z, hz, h1, h2⟩⟩

theorem tighten_unsepBowtie {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {a₁ a₂ b₁ b₂ : Fin q} (hub : IsUnsepBowtie le a₁ a₂ b₁ b₂) :
    ∃ a₁' a₂' b₁' b₂' : Fin q, IsTightBowtie le a₁' a₂' b₁' b₂' :=
  tighten_unsepBowtie_aux hp _ (Nat.le_refl _) hub

/-- Any tight bowtie `(a₁, a₂, b₁, b₂)` refutes `HasChordalSandwich (posetCover le) (posetComp le)`. -/
theorem tightBowtie_not_chordalSandwich {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {a₁ a₂ b₁ b₂ : Fin q} (htb : IsTightBowtie le a₁ a₂ b₁ b₂) :
    ¬ HasChordalSandwich (posetCover le) (posetComp le) := by
  rintro ⟨D, hirr, hsym, hchord, hcov_sub, hcomp_sub⟩
  obtain ⟨⟨h11, h12, h21, h22, ha12, ha21, hb12, hb21, _⟩, hmax_a1, hmax_a2, hmin_b1, hmin_b2⟩ := htb
  have hlt11 : posetLt le a₁ b₁ = true := by
    rw [posetLt_iff]; refine ⟨h11, fun heq => ?_⟩
    subst heq; rw [h12] at hb12; cases hb12
  have hlt12 : posetLt le a₁ b₂ = true := by
    rw [posetLt_iff]; refine ⟨h12, fun heq => ?_⟩
    subst heq; rw [h11] at hb21; cases hb21
  have hlt21 : posetLt le a₂ b₁ = true := by
    rw [posetLt_iff]; refine ⟨h21, fun heq => ?_⟩
    subst heq; rw [h22] at hb12; cases hb12
  have hlt22 : posetLt le a₂ b₂ = true := by
    rw [posetLt_iff]; refine ⟨h22, fun heq => ?_⟩
    subst heq; rw [h21] at hb21; cases hb21
  -- Extract induced `D`-walks inside the four open intervals `Iᵢⱼ`.
  have mkArm : ∀ {u v : Fin q}, posetLt le u v = true →
      ∃ W : List (Fin q),
        (∀ z ∈ W, posetLt le u z = true ∧ posetLt le z v = true) ∧
        IsInducedDWalk D u W v := by
    intro u v huv
    obtain ⟨W₀, hw0, hsub0⟩ := exists_cover_walk hp huv
    have hd0 : IsDWalk D u W₀ v := isDWalk_mono (posetCover_irrefl le) hcov_sub hw0
    have hne : u ≠ v := (posetLt_iff le u v).mp huv |>.2
    obtain ⟨W, hW_sub, hind⟩ := exists_induced_dwalk hirr hsym W₀.length (Nat.le_refl _) hne hd0
    exact ⟨W, fun z hz => hsub0 z (hW_sub z hz), hind⟩
  obtain ⟨W₁₁, hI₁₁, hd₁₁, hnd₁₁, hlin₁₁⟩ := mkArm hlt11
  obtain ⟨W₁₂, hI₁₂, hd₁₂, hnd₁₂, hlin₁₂⟩ := mkArm hlt12
  obtain ⟨W₂₁, hI₂₁, hd₂₁, hnd₂₁, hlin₂₁⟩ := mkArm hlt21
  obtain ⟨W₂₂, hI₂₂, hd₂₂, hnd₂₂, hlin₂₂⟩ := mkArm hlt22
  -- Establish key incomparability properties of internal vertices in `Iᵢⱼ`:
  -- Any `z` with `a₁ < z < b₁` has `¬(z ≤ b₂)`, `¬(b₂ ≤ z)`, `¬(a₂ ≤ z)`, `¬(z ≤ a₂)`.
  have incomp_I11_a2 : ∀ z ∈ W₁₁, le z a₂ = false ∧ le a₂ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₁₁ z hz
    have hza := (posetLt_iff le a₁ z).mp hz1 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => by rw [hp.trans a₁ z a₂ hza h] at ha12; cases ha12),
      Bool.eq_false_iff.mpr (fun h => hmin_b1 z hz2 ⟨hza, h⟩)⟩
  have incomp_I11_b2 : ∀ z ∈ W₁₁, le z b₂ = false ∧ le b₂ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₁₁ z hz
    have hzb := (posetLt_iff le z b₁).mp hz2 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => hmax_a1 z hz1 ⟨hzb, h⟩),
      Bool.eq_false_iff.mpr (fun h => by rw [hp.trans b₂ z b₁ h hzb] at hb21; cases hb21)⟩
  have incomp_I12_a2 : ∀ z ∈ W₁₂, le z a₂ = false ∧ le a₂ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₁₂ z hz
    have hza := (posetLt_iff le a₁ z).mp hz1 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => by rw [hp.trans a₁ z a₂ hza h] at ha12; cases ha12),
      Bool.eq_false_iff.mpr (fun h => hmin_b2 z hz2 ⟨hza, h⟩)⟩
  have incomp_I12_b1 : ∀ z ∈ W₁₂, le z b₁ = false ∧ le b₁ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₁₂ z hz
    have hzb := (posetLt_iff le z b₂).mp hz2 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => hmax_a1 z hz1 ⟨h, hzb⟩),
      Bool.eq_false_iff.mpr (fun h => by rw [hp.trans b₁ z b₂ h hzb] at hb12; cases hb12)⟩
  have incomp_I21_a1 : ∀ z ∈ W₂₁, le z a₁ = false ∧ le a₁ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₂₁ z hz
    have hza := (posetLt_iff le a₂ z).mp hz1 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => by rw [hp.trans a₂ z a₁ hza h] at ha21; cases ha21),
      Bool.eq_false_iff.mpr (fun h => hmin_b1 z hz2 ⟨h, hza⟩)⟩
  have incomp_I21_b2 : ∀ z ∈ W₂₁, le z b₂ = false ∧ le b₂ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₂₁ z hz
    have hzb := (posetLt_iff le z b₁).mp hz2 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => hmax_a2 z hz1 ⟨hzb, h⟩),
      Bool.eq_false_iff.mpr (fun h => by rw [hp.trans b₂ z b₁ h hzb] at hb21; cases hb21)⟩
  have incomp_I22_a1 : ∀ z ∈ W₂₂, le z a₁ = false ∧ le a₁ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₂₂ z hz
    have hza := (posetLt_iff le a₂ z).mp hz1 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => by rw [hp.trans a₂ z a₁ hza h] at ha21; cases ha21),
      Bool.eq_false_iff.mpr (fun h => hmin_b2 z hz2 ⟨h, hza⟩)⟩
  have incomp_I22_b1 : ∀ z ∈ W₂₂, le z b₁ = false ∧ le b₁ z = false := by
    intro z hz; obtain ⟨hz1, hz2⟩ := hI₂₂ z hz
    have hzb := (posetLt_iff le z b₂).mp hz2 |>.1
    exact ⟨Bool.eq_false_iff.mpr (fun h => hmax_a2 z hz1 ⟨h, hzb⟩),
      Bool.eq_false_iff.mpr (fun h => by rw [hp.trans b₁ z b₂ h hzb] at hb12; cases hb12)⟩
  -- Tag every vertex of `cyc` with its class:
  -- 0: a₁, 1: b₁, 2: a₂, 3: b₂, 4: W₁₁, 5: W₂₁, 6: W₂₂, 7: W₁₂.
  -- Prove that ANY `x, y` in `cyc` with `le x y = true` (and `x ≠ y`) must both lie in ONE of the
  -- four arms `arm₁₁ = a₁ :: W₁₁ ++ [b₁]`, `arm₂₁ = a₂ :: W₂₁ ++ [b₁]`,
  -- `arm₂₂ = a₂ :: W₂₂ ++ [b₂]`, or `arm₁₂ = a₁ :: W₁₂ ++ [b₂]`!
  let arm₁₁ : List (Fin q) := a₁ :: W₁₁ ++ [b₁]
  let arm₂₁ : List (Fin q) := a₂ :: W₂₁ ++ [b₁]
  let arm₂₂ : List (Fin q) := a₂ :: W₂₂ ++ [b₂]
  let arm₁₂ : List (Fin q) := a₁ :: W₁₂ ++ [b₂]
  let rest : List (Fin q) := W₁₁ ++ b₁ :: W₂₁.reverse ++ a₂ :: W₂₂ ++ b₂ :: W₁₂.reverse
  let cyc : List (Fin q) := a₁ :: rest
  -- Closed walk around `cyc`:
  have hwalk_cyc : IsDWalk D a₁ rest a₁ := by
    dsimp only [rest]
    have hw1 : IsDWalk D a₁ (W₁₁ ++ b₁ :: W₂₁.reverse) a₂ :=
      isDWalk_append hd₁₁ (isDWalk_rev hsym hd₂₁)
    have hw2 : IsDWalk D a₁ ((W₁₁ ++ b₁ :: W₂₁.reverse) ++ a₂ :: W₂₂) b₂ :=
      isDWalk_append hw1 hd₂₂
    exact isDWalk_append hw2 (isDWalk_rev hsym hd₁₂)
  -- Membership classification in `cyc`:
  have mem_cyc_cases : ∀ x ∈ cyc,
      x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ ∨ x ∈ W₁₁ ∨ x ∈ W₂₁ ∨ x ∈ W₂₂ ∨ x ∈ W₁₂ := by
    intro x hx
    dsimp only [cyc, rest] at hx
    rcases List.mem_cons.mp hx with rfl | h1
    · exact .inl rfl
    · rcases List.mem_append.mp h1 with h2 | h_end
      · rcases List.mem_append.mp h2 with h3 | ha2w
        · rcases List.mem_append.mp h3 with hw11 | hb1w
          · exact .inr (.inr (.inr (.inr (.inl hw11))))
          · rcases List.mem_cons.mp hb1w with rfl | hw21r
            · exact .inr (.inl rfl)
            · exact .inr (.inr (.inr (.inr (.inr (.inl (List.mem_reverse.mp hw21r))))))
        · rcases List.mem_cons.mp ha2w with rfl | hw22
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hw22))))))
      · rcases List.mem_cons.mp h_end with rfl | hw12r
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (List.mem_reverse.mp hw12r)))))))
  -- Distinctness & disjointness of the 8 pieces (for `cyc.Nodup`!):
  have hne_a1a2 : a₁ ≠ a₂ := fun h => by subst h; rw [hp.refl] at ha12; cases ha12
  have hne_b1b2 : b₁ ≠ b₂ := fun h => by subst h; rw [hp.refl] at hb12; cases hb12
  have hne_a1b1 : a₁ ≠ b₁ := (posetLt_iff le a₁ b₁).mp hlt11 |>.2
  have hne_a1b2 : a₁ ≠ b₂ := (posetLt_iff le a₁ b₂).mp hlt12 |>.2
  have hne_a2b1 : a₂ ≠ b₁ := (posetLt_iff le a₂ b₁).mp hlt21 |>.2
  have hne_a2b2 : a₂ ≠ b₂ := (posetLt_iff le a₂ b₂).mp hlt22 |>.2
  -- Cross-comparability helper: if `x, y ∈ cyc` and `le x y = true`, then both `x` and `y`
  -- belong to one of `arm₁₁, arm₂₁, arm₂₂, arm₁₂`!
  have same_arm_of_le : ∀ {x y : Fin q}, x ∈ cyc → y ∈ cyc → le x y = true →
      (x ∈ arm₁₁ ∧ y ∈ arm₁₁) ∨ (x ∈ arm₂₁ ∧ y ∈ arm₂₁) ∨
      (x ∈ arm₂₂ ∧ y ∈ arm₂₂) ∨ (x ∈ arm₁₂ ∧ y ∈ arm₁₂) := by
    intro x y hx hy hxy
    have hx_c := mem_cyc_cases x hx
    have hy_c := mem_cyc_cases y hy
    -- Helper: `a₁ ∈ arm₁₁`, `b₁ ∈ arm₁₁`, `z ∈ W₁₁ → z ∈ arm₁₁`, etc.
    have m11_a : a₁ ∈ arm₁₁ := List.mem_cons_self
    have m11_b : b₁ ∈ arm₁₁ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have m11_w : ∀ z ∈ W₁₁, z ∈ arm₁₁ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have m21_a : a₂ ∈ arm₂₁ := List.mem_cons_self
    have m21_b : b₁ ∈ arm₂₁ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have m21_w : ∀ z ∈ W₂₁, z ∈ arm₂₁ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have m22_a : a₂ ∈ arm₂₂ := List.mem_cons_self
    have m22_b : b₂ ∈ arm₂₂ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have m22_w : ∀ z ∈ W₂₂, z ∈ arm₂₂ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have m12_a : a₁ ∈ arm₁₂ := List.mem_cons_self
    have m12_b : b₂ ∈ arm₁₂ := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have m12_w : ∀ z ∈ W₁₂, z ∈ arm₁₂ := fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    rcases hx_c with hx_eq | hx_eq | hx_eq | hx_eq | hx11 | hx21 | hx22 | hx12
    · -- x = a₁
      subst x
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y; exact .inl ⟨m11_a, m11_a⟩
      · subst y; exact .inl ⟨m11_a, m11_b⟩
      · subst y; rw [ha12] at hxy; cases hxy
      · subst y; exact .inr (.inr (.inr ⟨m12_a, m12_b⟩))
      · exact .inl ⟨m11_a, m11_w _ hy11⟩
      · rw [(incomp_I21_a1 y hy21).2] at hxy; cases hxy
      · rw [(incomp_I22_a1 y hy22).2] at hxy; cases hxy
      · exact .inr (.inr (.inr ⟨m12_a, m12_w _ hy12⟩))
    · -- x = b₁: no element of `cyc` other than `b₁` has `b₁ ≤ y`!
      subst x
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y; exact absurd (hp.antisymm a₁ b₁ h11 hxy) hne_a1b1
      · subst y; exact .inl ⟨m11_b, m11_b⟩
      · subst y; exact absurd (hp.antisymm a₂ b₁ h21 hxy) hne_a2b1
      · subst y; rw [hb12] at hxy; cases hxy
      · have hyb := (posetLt_iff le y b₁).mp (hI₁₁ y hy11).2
        exact absurd (hp.antisymm y b₁ hyb.1 hxy) hyb.2
      · have hyb := (posetLt_iff le y b₁).mp (hI₂₁ y hy21).2
        exact absurd (hp.antisymm y b₁ hyb.1 hxy) hyb.2
      · rw [(incomp_I22_b1 y hy22).2] at hxy; cases hxy
      · rw [(incomp_I12_b1 y hy12).2] at hxy; cases hxy
    · -- x = a₂
      subst x
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y; rw [ha21] at hxy; cases hxy
      · subst y; exact .inr (.inl ⟨m21_a, m21_b⟩)
      · subst y; exact .inr (.inl ⟨m21_a, m21_a⟩)
      · subst y; exact .inr (.inr (.inl ⟨m22_a, m22_b⟩))
      · rw [(incomp_I11_a2 y hy11).2] at hxy; cases hxy
      · exact .inr (.inl ⟨m21_a, m21_w _ hy21⟩)
      · exact .inr (.inr (.inl ⟨m22_a, m22_w _ hy22⟩))
      · rw [(incomp_I12_a2 y hy12).2] at hxy; cases hxy
    · -- x = b₂
      subst x
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y; exact absurd (hp.antisymm a₁ b₂ h12 hxy) hne_a1b2
      · subst y; rw [hb21] at hxy; cases hxy
      · subst y; exact absurd (hp.antisymm a₂ b₂ h22 hxy) hne_a2b2
      · subst y; exact .inr (.inr (.inl ⟨m22_b, m22_b⟩))
      · rw [(incomp_I11_b2 y hy11).2] at hxy; cases hxy
      · rw [(incomp_I21_b2 y hy21).2] at hxy; cases hxy
      · have hyb := (posetLt_iff le y b₂).mp (hI₂₂ y hy22).2
        exact absurd (hp.antisymm y b₂ hyb.1 hxy) hyb.2
      · have hyb := (posetLt_iff le y b₂).mp (hI₁₂ y hy12).2
        exact absurd (hp.antisymm y b₂ hyb.1 hxy) hyb.2
    · -- x ∈ W₁₁ (`a₁ < x < b₁`)
      obtain ⟨hxa1, _⟩ := hI₁₁ x hx11
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y
        exact absurd (hp.antisymm a₁ x ((posetLt_iff le a₁ x).mp hxa1).1 hxy)
          ((posetLt_iff le a₁ x).mp hxa1).2
      · subst y; exact .inl ⟨m11_w _ hx11, m11_b⟩
      · subst y; rw [(incomp_I11_a2 x hx11).1] at hxy; cases hxy
      · subst y; rw [(incomp_I11_b2 x hx11).1] at hxy; cases hxy
      · exact .inl ⟨m11_w _ hx11, m11_w _ hy11⟩
      · have hya2 := (posetLt_iff le a₂ y).mp (hI₂₁ y hy21).1 |>.1
        have ha1y := hp.trans a₁ x y ((posetLt_iff le a₁ x).mp hxa1).1 hxy
        exact False.elim (hmin_b1 y (hI₂₁ y hy21).2 ⟨ha1y, hya2⟩)
      · have hyb2 := (posetLt_iff le y b₂).mp (hI₂₂ y hy22).2 |>.1
        have hxb2 := hp.trans x y b₂ hxy hyb2
        rw [(incomp_I11_b2 x hx11).1] at hxb2; cases hxb2
      · have hyb2 := (posetLt_iff le y b₂).mp (hI₁₂ y hy12).2 |>.1
        have hxb2 := hp.trans x y b₂ hxy hyb2
        rw [(incomp_I11_b2 x hx11).1] at hxb2; cases hxb2
    · -- x ∈ W₂₁ (`a₂ < x < b₁`)
      obtain ⟨hxa2, _⟩ := hI₂₁ x hx21
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y; rw [(incomp_I21_a1 x hx21).1] at hxy; cases hxy
      · subst y; exact .inr (.inl ⟨m21_w _ hx21, m21_b⟩)
      · subst y
        exact absurd (hp.antisymm a₂ x ((posetLt_iff le a₂ x).mp hxa2).1 hxy)
          ((posetLt_iff le a₂ x).mp hxa2).2
      · subst y; rw [(incomp_I21_b2 x hx21).1] at hxy; cases hxy
      · have hya1 := (posetLt_iff le a₁ y).mp (hI₁₁ y hy11).1 |>.1
        have ha2y := hp.trans a₂ x y ((posetLt_iff le a₂ x).mp hxa2).1 hxy
        exact False.elim (hmin_b1 y (hI₁₁ y hy11).2 ⟨hya1, ha2y⟩)
      · exact .inr (.inl ⟨m21_w _ hx21, m21_w _ hy21⟩)
      · have hyb2 := (posetLt_iff le y b₂).mp (hI₂₂ y hy22).2 |>.1
        have hxb2 := hp.trans x y b₂ hxy hyb2
        rw [(incomp_I21_b2 x hx21).1] at hxb2; cases hxb2
      · have hyb2 := (posetLt_iff le y b₂).mp (hI₁₂ y hy12).2 |>.1
        have hxb2 := hp.trans x y b₂ hxy hyb2
        rw [(incomp_I21_b2 x hx21).1] at hxb2; cases hxb2
    · -- x ∈ W₂₂ (`a₂ < x < b₂`)
      obtain ⟨hxa2, _⟩ := hI₂₂ x hx22
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y; rw [(incomp_I22_a1 x hx22).1] at hxy; cases hxy
      · subst y; rw [(incomp_I22_b1 x hx22).1] at hxy; cases hxy
      · subst y
        exact absurd (hp.antisymm a₂ x ((posetLt_iff le a₂ x).mp hxa2).1 hxy)
          ((posetLt_iff le a₂ x).mp hxa2).2
      · subst y; exact .inr (.inr (.inl ⟨m22_w _ hx22, m22_b⟩))
      · have hyb1 := (posetLt_iff le y b₁).mp (hI₁₁ y hy11).2 |>.1
        have hxb1 := hp.trans x y b₁ hxy hyb1
        rw [(incomp_I22_b1 x hx22).1] at hxb1; cases hxb1
      · have hyb1 := (posetLt_iff le y b₁).mp (hI₂₁ y hy21).2 |>.1
        have hxb1 := hp.trans x y b₁ hxy hyb1
        rw [(incomp_I22_b1 x hx22).1] at hxb1; cases hxb1
      · exact .inr (.inr (.inl ⟨m22_w _ hx22, m22_w _ hy22⟩))
      · have hya1 := (posetLt_iff le a₁ y).mp (hI₁₂ y hy12).1 |>.1
        have ha2y := hp.trans a₂ x y ((posetLt_iff le a₂ x).mp hxa2).1 hxy
        exact False.elim (hmin_b2 y (hI₁₂ y hy12).2 ⟨hya1, ha2y⟩)
    · -- x ∈ W₁₂ (`a₁ < x < b₂`)
      obtain ⟨hxa1, _⟩ := hI₁₂ x hx12
      rcases hy_c with hy_eq | hy_eq | hy_eq | hy_eq | hy11 | hy21 | hy22 | hy12
      · subst y
        exact absurd (hp.antisymm a₁ x ((posetLt_iff le a₁ x).mp hxa1).1 hxy)
          ((posetLt_iff le a₁ x).mp hxa1).2
      · subst y; rw [(incomp_I12_b1 x hx12).1] at hxy; cases hxy
      · subst y; rw [(incomp_I12_a2 x hx12).1] at hxy; cases hxy
      · subst y; exact .inr (.inr (.inr ⟨m12_w _ hx12, m12_b⟩))
      · have hyb1 := (posetLt_iff le y b₁).mp (hI₁₁ y hy11).2 |>.1
        have hxb1 := hp.trans x y b₁ hxy hyb1
        rw [(incomp_I12_b1 x hx12).1] at hxb1; cases hxb1
      · have hyb1 := (posetLt_iff le y b₁).mp (hI₂₁ y hy21).2 |>.1
        have hxb1 := hp.trans x y b₁ hxy hyb1
        rw [(incomp_I12_b1 x hx12).1] at hxb1; cases hxb1
      · have hya2 := (posetLt_iff le a₂ y).mp (hI₂₂ y hy22).1 |>.1
        have ha1y := hp.trans a₁ x y ((posetLt_iff le a₁ x).mp hxa1).1 hxy
        exact False.elim (hmin_b2 y (hI₂₂ y hy22).2 ⟨ha1y, hya2⟩)
      · exact .inr (.inr (.inr ⟨m12_w _ hx12, m12_w _ hy12⟩))
  -- Now prove `cyc.Nodup`!
  have hw11_nd : W₁₁.Nodup := nodup_append_left (List.nodup_cons.mp hnd₁₁).2
  have hw21_nd : W₂₁.reverse.Nodup := nodup_reverse_of_nodup (nodup_append_left (List.nodup_cons.mp hnd₂₁).2)
  have hw22_nd : W₂₂.Nodup := nodup_append_left (List.nodup_cons.mp hnd₂₂).2
  have hw12_nd : W₁₂.reverse.Nodup := nodup_reverse_of_nodup (nodup_append_left (List.nodup_cons.mp hnd₁₂).2)
  -- Helper: no element belongs to two distinct classes among `{a₁}, W₁₁, {b₁}, W₂₁, {a₂}, W₂₂, {b₂}, W₁₂`:
  have disj_11_rest : ∀ z ∈ (a₁ :: W₁₁), z ∉ (b₁ :: W₂₁.reverse ++ a₂ :: W₂₂ ++ b₂ :: W₁₂.reverse) := by
    intro z hz hmem
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hz hmem
    rcases hz with hz_eq | hz11
    · subst z
      rcases hmem with ((hm_eq | h21) | (hm_eq | h22)) | (hm_eq | h12)
      · exact hne_a1b1 hm_eq
      · have := (incomp_I21_a1 a₁ h21).1; rw [hp.refl] at this; cases this
      · exact hne_a1a2 hm_eq
      · have := (incomp_I22_a1 a₁ h22).1; rw [hp.refl] at this; cases this
      · exact hne_a1b2 hm_eq
      · exact ((posetLt_iff le a₁ a₁).mp (hI₁₂ a₁ h12).1).2 rfl
    · obtain ⟨ha1z, hzb1⟩ := hI₁₁ z hz11
      rcases hmem with ((hm_eq | h21) | (hm_eq | h22)) | (hm_eq | h12)
      · subst z; exact ((posetLt_iff le b₁ b₁).mp hzb1).2 rfl
      · exact hmin_b1 z hzb1 ⟨((posetLt_iff le a₁ z).mp ha1z).1,
          ((posetLt_iff le a₂ z).mp (hI₂₁ z h21).1).1⟩
      · subst z; have := (incomp_I11_a2 a₂ hz11).1; rw [hp.refl] at this; cases this
      · exact hmax_a1 z ha1z ⟨((posetLt_iff le z b₁).mp hzb1).1,
          ((posetLt_iff le z b₂).mp (hI₂₂ z h22).2).1⟩
      · subst z; have := (incomp_I11_b2 b₂ hz11).1; rw [hp.refl] at this; cases this
      · exact hmax_a1 z ha1z ⟨((posetLt_iff le z b₁).mp hzb1).1,
          ((posetLt_iff le z b₂).mp (hI₁₂ z h12).2).1⟩
  have disj_21_rest : ∀ z ∈ (b₁ :: W₂₁.reverse), z ∉ (a₂ :: W₂₂ ++ b₂ :: W₁₂.reverse) := by
    intro z hz hmem
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hz hmem
    rcases hz with hz_eq | hz21
    · subst z
      rcases hmem with (hm_eq | h22) | (hm_eq | h12)
      · exact hne_a2b1.symm hm_eq
      · have := (incomp_I22_b1 b₁ h22).1; rw [hp.refl] at this; cases this
      · exact hne_b1b2 hm_eq
      · have := (incomp_I12_b1 b₁ h12).1; rw [hp.refl] at this; cases this
    · obtain ⟨ha2z, hzb1⟩ := hI₂₁ z hz21
      rcases hmem with (hm_eq | h22) | (hm_eq | h12)
      · subst z; exact ((posetLt_iff le a₂ a₂).mp ha2z).2 rfl
      · exact hmax_a2 z ha2z ⟨((posetLt_iff le z b₁).mp hzb1).1,
          ((posetLt_iff le z b₂).mp (hI₂₂ z h22).2).1⟩
      · subst z; have := (incomp_I21_b2 b₂ hz21).1; rw [hp.refl] at this; cases this
      · exact hmax_a2 z ha2z ⟨((posetLt_iff le z b₁).mp hzb1).1,
          ((posetLt_iff le z b₂).mp (hI₁₂ z h12).2).1⟩
  have disj_22_rest : ∀ z ∈ (a₂ :: W₂₂), z ∉ (b₂ :: W₁₂.reverse) := by
    intro z hz hmem
    simp only [List.mem_cons, List.mem_reverse] at hz hmem
    rcases hz with hz_eq | hz22
    · subst z
      rcases hmem with hm_eq | h12
      · exact hne_a2b2 hm_eq
      · have := (incomp_I12_a2 a₂ h12).1; rw [hp.refl] at this; cases this
    · obtain ⟨ha2z, hzb2⟩ := hI₂₂ z hz22
      rcases hmem with hm_eq | h12
      · subst z; exact ((posetLt_iff le b₂ b₂).mp hzb2).2 rfl
      · exact hmin_b2 z hzb2 ⟨((posetLt_iff le a₁ z).mp (hI₁₂ z h12).1).1,
          ((posetLt_iff le a₂ z).mp ha2z).1⟩
  have hnd_p1 : (a₁ :: W₁₁).Nodup :=
    List.nodup_cons.mpr ⟨fun h => ((posetLt_iff le a₁ a₁).mp (hI₁₁ a₁ h).1).2 rfl, hw11_nd⟩
  have hnd_p2 : (b₁ :: W₂₁.reverse).Nodup :=
    List.nodup_cons.mpr ⟨fun h => ((posetLt_iff le b₁ b₁).mp (hI₂₁ b₁ (List.mem_reverse.mp h)).2).2 rfl, hw21_nd⟩
  have hnd_p3 : (a₂ :: W₂₂).Nodup :=
    List.nodup_cons.mpr ⟨fun h => ((posetLt_iff le a₂ a₂).mp (hI₂₂ a₂ h).1).2 rfl, hw22_nd⟩
  have hnd_p4 : (b₂ :: W₁₂.reverse).Nodup :=
    List.nodup_cons.mpr ⟨fun h => ((posetLt_iff le b₂ b₂).mp (hI₁₂ b₂ (List.mem_reverse.mp h)).2).2 rfl, hw12_nd⟩
  have hcyc_eq : cyc = (a₁ :: W₁₁) ++ ((b₁ :: W₂₁.reverse) ++ ((a₂ :: W₂₂) ++ (b₂ :: W₁₂.reverse))) := by
    dsimp [cyc, rest]; simp [List.append_assoc]
  have hcyc_nd : cyc.Nodup := by
    rw [hcyc_eq]
    refine nodup_append_of_disj hnd_p1 ?_ (fun z hz hm => disj_11_rest z hz (by simpa [List.append_assoc] using hm))
    refine nodup_append_of_disj hnd_p2 ?_ (fun z hz hm => disj_21_rest z hz (by simpa [List.append_assoc] using hm))
    exact nodup_append_of_disj hnd_p3 hnd_p4 disj_22_rest
  -- `SimpleCycle` on `cyc`:
  have hcyc_len : 4 ≤ cyc.length := by
    rw [hcyc_eq]; simp [List.length_append]; omega
  obtain ⟨hstep_cyc, hlast_cyc⟩ := dwalk_step_and_last a₁ rest a₁ hwalk_cyc
  have hcyc_simple : SimpleCycle (fun u v => D u v = true) cyc :=
    ⟨hcyc_len, hcyc_nd, cycle_edges_of_closed_dwalk a₁ cyc hstep_cyc (fun _ => hlast_cyc) rfl⟩
  -- Apply `Chordal` to get a non-consecutive chord `(i, j)` on `cyc`, and derive `False`!
  obtain ⟨i, j, hi, hj, hnc, hd_ij⟩ := hchord cyc hcyc_simple
  let x := cyc[i]'hi
  let y := cyc[j]'hj
  have hne_xy : x ≠ y := getElem_ne_of_nodup hcyc_nd hi hj (by have := hnc.1; omega)
  have hcomp_xy : posetComp le x y = true := hcomp_sub x y hne_xy hd_ij
  have hsame : (x ∈ arm₁₁ ∧ y ∈ arm₁₁) ∨ (x ∈ arm₂₁ ∧ y ∈ arm₂₁) ∨
      (x ∈ arm₂₂ ∧ y ∈ arm₂₂) ∨ (x ∈ arm₁₂ ∧ y ∈ arm₁₂) := by
    dsimp only [posetComp] at hcomp_xy
    rw [Bool.or_eq_true, posetLt_iff, posetLt_iff] at hcomp_xy
    rcases hcomp_xy with ⟨hle, _⟩ | ⟨hle, _⟩
    · exact same_arm_of_le (List.getElem_mem hi) (List.getElem_mem hj) hle
    · rcases same_arm_of_le (List.getElem_mem hj) (List.getElem_mem hi) hle with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h2, h1⟩
      · exact .inr (.inl ⟨h2, h1⟩)
      · exact .inr (.inr (.inl ⟨h2, h1⟩))
      · exact .inr (.inr (.inr ⟨h2, h1⟩))
  -- Translate `LinearConsec` on any of the 4 arms into `CycConsecPair a₁ cyc x y`!
  have hcp : CycConsecPair a₁ cyc x y := by
    rcases hsame with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
    · -- arm₁₁ = a₁ :: W₁₁ ++ [b₁], prefix of `cyc`:
      have hlin := hlin₁₁ x hx1 y hy1 hd_ij
      have hpre : cyc = arm₁₁ ++ (W₂₁.reverse ++ a₂ :: W₂₂ ++ b₂ :: W₁₂.reverse) := by
        dsimp [cyc, rest, arm₁₁]; simp [List.append_assoc]
      rw [hpre]
      exact cycConsecPair_of_linearConsec a₁ _ x y (linearConsec_append_right _ _ x y hlin)
    · -- arm₂₁ reversed = b₁ :: W₂₁.reverse ++ [a₂], middle slice of `cyc`:
      have hlin := linearConsec_reverse arm₂₁ x y (hlin₂₁ x hx1 y hy1 hd_ij)
      have hrev_eq : arm₂₁.reverse = b₁ :: W₂₁.reverse ++ [a₂] := by
        dsimp [arm₂₁]; simp [List.reverse_cons, List.reverse_append, List.append_assoc]
      rw [hrev_eq] at hlin
      have hmid : cyc = (a₁ :: W₁₁) ++ (b₁ :: W₂₁.reverse ++ [a₂]) ++ (W₂₂ ++ b₂ :: W₁₂.reverse) := by
        dsimp [cyc, rest]; simp [List.append_assoc]
      rw [hmid]
      exact cycConsecPair_of_linearConsec a₁ _ x y
        (linearConsec_append_right _ _ x y (linearConsec_append_left _ _ x y hlin))
    · -- arm₂₂ = a₂ :: W₂₂ ++ [b₂], middle slice of `cyc`:
      have hlin := hlin₂₂ x hx1 y hy1 hd_ij
      have hmid : cyc = (a₁ :: W₁₁ ++ b₁ :: W₂₁.reverse) ++ arm₂₂ ++ W₁₂.reverse := by
        dsimp [cyc, rest, arm₂₂]; simp [List.append_assoc]
      rw [hmid]
      exact cycConsecPair_of_linearConsec a₁ _ x y
        (linearConsec_append_right _ _ x y (linearConsec_append_left _ _ x y hlin))
    · -- arm₁₂ reversed = b₂ :: W₁₂.reverse ++ [a₁], wrapping tail of `cyc`!
      have hlin := linearConsec_reverse arm₁₂ x y (hlin₁₂ x hx1 y hy1 hd_ij)
      have hrev_eq : arm₁₂.reverse = b₂ :: W₁₂.reverse ++ [a₁] := by
        dsimp [arm₁₂]; simp [List.reverse_cons, List.reverse_append, List.append_assoc]
      rw [hrev_eq] at hlin
      have htail : cyc = (a₁ :: W₁₁ ++ b₁ :: W₂₁.reverse ++ a₂ :: W₂₂) ++ b₂ :: W₁₂.reverse := rfl
      rw [htail]
      exact cycConsecPair_wrap_tail a₁ _ b₂ W₁₂.reverse x y hlin
  exact not_nonConsec_of_cycConsecPair hcyc_nd hi hj hnc hcp

/-- In any finite poset `(Fin q, le)` with a top element `topElem`, if `(G₀(P), Comp(P))` admits a
chordal sandwich, then every pair `(x₀, y₀)` has a least upper bound (`IsJoinOf`). -/
theorem exists_join_of_chordalSandwich {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {topElem : Fin q} (htop : ∀ x : Fin q, le x topElem = true)
    (hcs : HasChordalSandwich (posetCover le) (posetComp le))
    (x₀ y₀ : Fin q) : ∃ s : Fin q, IsJoinOf le x₀ y₀ s := by
  let ubPred (z : Fin q) : Bool := le x₀ z && le y₀ z
  let ubs : List (Fin q) := (finList q).filter ubPred
  have hubs_ne : ubs ≠ [] := by
    intro hnil
    have hm : topElem ∈ ubs := List.mem_filter.mpr ⟨mem_finList topElem, by simp [ubPred, htop]⟩
    rw [hnil] at hm; nomatch hm
  obtain ⟨b₁, hb₁_mem, hb₁_min⟩ := exists_argmin_list (downCount le) hubs_ne
  have hb₁_ub : le x₀ b₁ = true ∧ le y₀ b₁ = true := by
    have hp1 := (List.mem_filter.mp hb₁_mem).2
    simpa [ubPred] using hp1
  let badPred (z : Fin q) : Bool := ubPred z && !le b₁ z
  let bads : List (Fin q) := (finList q).filter badPred
  cases hbads : bads with
  | nil =>
    refine ⟨b₁, hb₁_ub.1, hb₁_ub.2, fun z hxz hyz => ?_⟩
    apply Classical.byContradiction
    intro hnot
    have hfalse : le b₁ z = false := Bool.eq_false_iff.mpr hnot
    have hm : z ∈ bads := List.mem_filter.mpr ⟨mem_finList z, by simp [badPred, ubPred, hxz, hyz, hfalse]⟩
    rw [hbads] at hm; nomatch hm
  | cons d ds =>
    have hbads_ne : bads ≠ [] := by rw [hbads]; simp
    obtain ⟨b₂, hb₂_mem, _⟩ := exists_argmin_list (downCount le) hbads_ne
    have hb₂_bad := (List.mem_filter.mp hb₂_mem).2
    simp only [badPred, ubPred, Bool.and_eq_true, Bool.not_eq_true'] at hb₂_bad
    obtain ⟨⟨hx₀b₂, hy₀b₂⟩, hb₁b₂⟩ := hb₂_bad
    -- `b₁` is a minimal common upper bound of `(x₀, y₀)`:
    have hb₁_minimal : ∀ z : Fin q, le x₀ z = true → le y₀ z = true → posetLt le z b₁ = false := by
      intro z hxz hyz
      apply Bool.eq_false_iff.mpr; intro hlt
      have hz_mem : z ∈ ubs := List.mem_filter.mpr ⟨mem_finList z, by simp [ubPred, hxz, hyz]⟩
      have hle_dc := hb₁_min z hz_mem
      have hlt_dc := downCount_lt_of_lt hp hlt
      omega
    have hb₂b₁ : le b₂ b₁ = false := Bool.eq_false_iff.mpr fun hle => by
      have hne : b₂ ≠ b₁ := fun heq => by subst heq; rw [hp.refl] at hb₁b₂; cases hb₁b₂
      have hlt : posetLt le b₂ b₁ = true := (posetLt_iff le b₂ b₁).mpr ⟨hle, hne⟩
      rw [hb₁_minimal b₂ hx₀b₂ hy₀b₂] at hlt; cases hlt
    have hx₀y₀ : le x₀ y₀ = false := Bool.eq_false_iff.mpr fun hle => by
      by_cases heq : b₁ = y₀
      · subst heq; rw [hy₀b₂] at hb₁b₂; cases hb₁b₂
      · have hlt : posetLt le y₀ b₁ = true := (posetLt_iff le y₀ b₁).mpr ⟨hb₁_ub.2, Ne.symm heq⟩
        rw [hb₁_minimal y₀ hle (hp.refl y₀)] at hlt; cases hlt
    have hy₀x₀ : le y₀ x₀ = false := Bool.eq_false_iff.mpr fun hle => by
      by_cases heq : b₁ = x₀
      · subst heq; rw [hx₀b₂] at hb₁b₂; cases hb₁b₂
      · have hlt : posetLt le x₀ b₁ = true := (posetLt_iff le x₀ b₁).mpr ⟨hb₁_ub.1, Ne.symm heq⟩
        rw [hb₁_minimal x₀ (hp.refl x₀) hle] at hlt; cases hlt
    have hub : IsUnsepBowtie le x₀ y₀ b₁ b₂ := by
      refine ⟨hb₁_ub.1, hx₀b₂, hb₁_ub.2, hy₀b₂, hx₀y₀, hy₀x₀, hb₁b₂, hb₂b₁, fun m ⟨hm1, hm2, hm3, hm4⟩ => ?_⟩
      by_cases hmb1 : m = b₁
      · subst hmb1; rw [hm4] at hb₁b₂; cases hb₁b₂
      · have hlt : posetLt le m b₁ = true := (posetLt_iff le m b₁).mpr ⟨hm3, hmb1⟩
        rw [hb₁_minimal m hm1 hm2] at hlt; cases hlt
    obtain ⟨a₁', a₂', b₁', b₂', htb⟩ := tighten_unsepBowtie hp hub
    exact False.elim (tightBowtie_not_chordalSandwich hp htb hcs)

/-- **Universal Bounded-Poset Lattice Necessity (`bounded_poset_chordalSandwich_imp_lattice`)**:
Every finite bounded poset `(Fin q, le)` (with bottom `botElem` and top `topElem`, of arbitrary
order dimension) admitting a chordal sandwich `G₀(P) ⊆ D ⊆ Comp(P)` is a lattice (`IsLattice le`). -/
theorem bounded_poset_chordalSandwich_imp_lattice {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {botElem topElem : Fin q}
    (hbot : ∀ x : Fin q, le botElem x = true)
    (htop : ∀ x : Fin q, le x topElem = true)
    (hcs : HasChordalSandwich (posetCover le) (posetComp le)) :
    IsLattice le := by
  refine ⟨hp, exists_join_of_chordalSandwich hp htop hcs, fun x₀ y₀ => ?_⟩
  have hcs_dual : HasChordalSandwich (posetCover (flipLe le)) (posetComp (flipLe le)) := by
    rwa [posetCover_flipLe, posetComp_flipLe]
  obtain ⟨m, hm⟩ := exists_join_of_chordalSandwich (isPoset_flipLe hp) hbot hcs_dual x₀ y₀
  exact ⟨m, hm⟩

/-- Immediate corollary: `PosetChainBags le` on any finite bounded poset implies `IsLattice le`. -/
theorem bounded_poset_chainBags_imp_lattice {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {botElem topElem : Fin q}
    (hbot : ∀ x : Fin q, le botElem x = true)
    (htop : ∀ x : Fin q, le x topElem = true)
    (hcb : PosetChainBags le) : IsLattice le :=
  bounded_poset_chordalSandwich_imp_lattice hp hbot htop
    (hasPEOSandwich_imp_hasChordalSandwich ((posetChainBags_iff_peo le).mp hcb))

theorem posetChainBags_flipLe_iff {q : Nat} (le : Fin q → Fin q → Bool) :
    PosetChainBags (flipLe le) ↔ PosetChainBags le := by
  dsimp only [PosetChainBags]
  rw [posetCover_flipLe, posetComp_flipLe]

/-! ## Section 3: Order Dimension ≤ 2 and Kelly–Rival Left-Boundary Clique PEOs -/

/-- Dushnik–Miller order dimension at most `2`: `(Fin q, le)` is the intersection of two linear
orders induced by injective rankings `r₁, r₂ : Fin q → Nat`. -/
def HasDimLeTwo {q : Nat} (le : Fin q → Fin q → Bool) : Prop :=
  ∃ r₁ r₂ : Fin q → Nat,
    (∀ u v : Fin q, r₁ u = r₁ v → u = v) ∧
    (∀ u v : Fin q, r₂ u = r₂ v → u = v) ∧
    ∀ u v : Fin q, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v)

/-- Conjugate strict left-of order `w ≺_L u` (`r₁ w < r₁ u ∧ r₂ u < r₂ w`) on an order-dimension-`≤ 2`
realizer `(r₁, r₂)`. -/
def leftOf {q : Nat} (r₁ r₂ : Fin q → Nat) (w u : Fin q) : Prop :=
  r₁ w < r₁ u ∧ r₂ u < r₂ w

instance {q : Nat} (r₁ r₂ : Fin q → Nat) (w u : Fin q) : Decidable (leftOf r₁ r₂ w u) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem dim2_lt_coords {q : Nat} {le : Fin q → Fin q → Bool} {r₁ r₂ : Fin q → Nat}
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v)
    (hinj₂ : ∀ u v, r₂ u = r₂ v → u = v)
    (hdim : ∀ u v, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v))
    {x y : Fin q} (hlt : posetLt le x y = true) :
    r₁ x < r₁ y ∧ r₂ x < r₂ y := by
  obtain ⟨hle, hne⟩ := (posetLt_iff le x y).mp hlt
  rw [hdim] at hle
  obtain ⟨h1, h2⟩ := of_decide_eq_true hle
  have hne1 : r₁ x ≠ r₁ y := fun h => hne (hinj₁ x y h)
  have hne2 : r₂ x ≠ r₂ y := fun h => hne (hinj₂ x y h)
  exact ⟨by omega, by omega⟩

private theorem dim2_trichotomy {q : Nat} {le : Fin q → Fin q → Bool} {r₁ r₂ : Fin q → Nat}
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v)
    (hinj₂ : ∀ u v, r₂ u = r₂ v → u = v)
    (hdim : ∀ u v, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v))
    (u v : Fin q) :
    le u v = true ∨ le v u = true ∨ leftOf r₁ r₂ u v ∨ leftOf r₁ r₂ v u := by
  by_cases huv : u = v
  · subst huv
    left; rw [hdim]; exact decide_eq_true ⟨Nat.le_refl _, Nat.le_refl _⟩
  · have hne1 : r₁ u ≠ r₁ v := fun h => huv (hinj₁ u v h)
    have hne2 : r₂ u ≠ r₂ v := fun h => huv (hinj₂ u v h)
    by_cases h1 : r₁ u < r₁ v
    · by_cases h2 : r₂ u < r₂ v
      · left; rw [hdim]; exact decide_eq_true ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl ⟨h1, by omega⟩))
    · by_cases h2 : r₂ v < r₂ u
      · right; left; rw [hdim]; exact decide_eq_true ⟨by omega, by omega⟩
      · exact .inr (.inr (.inr ⟨by omega, by omega⟩))

/-- Left-boundary membership predicate of a subset `inS : Fin q → Bool`:
`u ∈ S` has no `w ∈ S` strictly to its left (`leftOf r₁ r₂ w u`). -/
def isLeftBoundary {q : Nat} (r₁ r₂ : Fin q → Nat) (inS : Fin q → Bool) (u : Fin q) : Bool :=
  inS u && (finList q).all (fun w => !(inS w && decide (leftOf r₁ r₂ w u)))

private theorem isLeftBoundary_iff {q : Nat} (r₁ r₂ : Fin q → Nat) (inS : Fin q → Bool) (u : Fin q) :
    isLeftBoundary r₁ r₂ inS u = true ↔
      inS u = true ∧ ∀ w : Fin q, inS w = true → ¬ leftOf r₁ r₂ w u := by
  simp only [isLeftBoundary, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨fun ⟨hu, hall⟩ => ⟨hu, fun w hw hlo => ?_⟩, fun ⟨hu, hall⟩ => ⟨hu, fun w _ => ?_⟩⟩
  · rcases hall w (mem_finList w) with hfalse | hnot
    · rw [hw] at hfalse; cases hfalse
    · exact hnot hlo
  · by_cases hw : inS w = true
    · exact .inr (hall w hw)
    · exact .inl (Bool.eq_false_iff.mpr hw)

private theorem isLeftBoundary_chain {q : Nat} {le : Fin q → Fin q → Bool} {r₁ r₂ : Fin q → Nat}
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v)
    (hinj₂ : ∀ u v, r₂ u = r₂ v → u = v)
    (hdim : ∀ u v, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v))
    {inS : Fin q → Bool} {u v : Fin q}
    (hu : isLeftBoundary r₁ r₂ inS u = true)
    (hv : isLeftBoundary r₁ r₂ inS v = true) :
    le u v = true ∨ le v u = true := by
  obtain ⟨hsu, hnu⟩ := (isLeftBoundary_iff r₁ r₂ inS u).mp hu
  obtain ⟨hsv, hnv⟩ := (isLeftBoundary_iff r₁ r₂ inS v).mp hv
  rcases dim2_trichotomy hinj₁ hinj₂ hdim u v with h1 | h2 | h3 | h4
  · exact .inl h1
  · exact .inr h2
  · exact False.elim (hnv u hsu h3)
  · exact False.elim (hnu v hsv h4)

private theorem isLeftBoundary_le_of_r1_le {q : Nat} {le : Fin q → Fin q → Bool} {r₁ r₂ : Fin q → Nat}
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v)
    (hinj₂ : ∀ u v, r₂ u = r₂ v → u = v)
    (hdim : ∀ u v, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v))
    {inS : Fin q → Bool} {u v : Fin q}
    (hu : isLeftBoundary r₁ r₂ inS u = true)
    (hv : isLeftBoundary r₁ r₂ inS v = true)
    (hr : r₁ u ≤ r₁ v) :
    le u v = true := by
  rcases isLeftBoundary_chain hinj₁ hinj₂ hdim hu hv with h1 | h2
  · exact h1
  · rw [hdim] at h2
    obtain ⟨hr_vu, _⟩ := of_decide_eq_true h2
    have heq : u = v := hinj₁ u v (by omega)
    subst heq; rw [hdim]; exact decide_eq_true ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem isLeftBoundary_mono {q : Nat} (r₁ r₂ : Fin q → Nat)
    {inS' inS : Fin q → Bool} (hsub : ∀ w, inS' w = true → inS w = true)
    {v : Fin q} (hv' : inS' v = true) (hb : isLeftBoundary r₁ r₂ inS v = true) :
    isLeftBoundary r₁ r₂ inS' v = true := by
  obtain ⟨_, hnv⟩ := (isLeftBoundary_iff r₁ r₂ inS v).mp hb
  exact (isLeftBoundary_iff r₁ r₂ inS' v).mpr ⟨hv', fun w hw' => hnv w (hsub w hw')⟩

/-- Strict sorting helper by an injective `Nat`-valued key. -/
private def insertByKey {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

private def sortByKey {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

private def StrictlySorted {α : Type} (key : α → Nat) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, key x < key y) ∧ StrictlySorted key xs

private theorem mem_insertByKey {α : Type} (key : α → Nat) (x z : α) :
    ∀ L : List α, z ∈ insertByKey key x L ↔ z = x ∨ z ∈ L
  | [] => by simp [insertByKey]
  | y :: ys => by
    simp only [insertByKey]
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertByKey key x z ys]
      exact ⟨fun h => h.elim (.inr ∘ .inl) (fun h2 => h2.elim .inl (.inr ∘ .inr)),
        fun h => h.elim (.inr ∘ .inl) (fun h2 => h2.elim .inl (.inr ∘ .inr))⟩

private theorem mem_sortByKey {α : Type} (key : α → Nat) (z : α) :
    ∀ L : List α, z ∈ sortByKey key L ↔ z ∈ L
  | [] => Iff.rfl
  | x :: xs => by
    simp only [sortByKey, mem_insertByKey, mem_sortByKey key z xs, List.mem_cons]

private theorem strictlySorted_insertByKey {α : Type} {key : α → Nat}
    (hinj : ∀ a b, key a = key b → a = b) :
    ∀ {x : α} {L : List α}, x ∉ L → StrictlySorted key L → StrictlySorted key (insertByKey key x L)
  | x, [], _, _ => ⟨fun _ hm => False.elim (List.not_mem_nil hm), trivial⟩
  | x, y :: ys, hx, ⟨hy_lt, hss⟩ => by
    simp only [List.mem_cons, not_or] at hx
    simp only [insertByKey]
    split
    case isTrue hle =>
      have hlt_xy : key x < key y := by
        have hne : key x ≠ key y := fun h => hx.1 (hinj x y h)
        omega
      refine ⟨fun z hz => ?_, hy_lt, hss⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hlt_xy
      · exact Nat.lt_trans hlt_xy (hy_lt z hzs)
    case isFalse hgt =>
      refine ⟨fun z hz => ?_, strictlySorted_insertByKey hinj hx.2 hss⟩
      rcases (mem_insertByKey key x z ys).mp hz with rfl | hzs
      · omega
      · exact hy_lt z hzs

private theorem strictlySorted_sortByKey {α : Type} {key : α → Nat}
    (hinj : ∀ a b, key a = key b → a = b) :
    ∀ {L : List α}, L.Nodup → StrictlySorted key (sortByKey key L)
  | [], _ => trivial
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    refine strictlySorted_insertByKey hinj ?_ (strictlySorted_sortByKey hinj hnd.2)
    intro hm
    exact hnd.1 ((mem_sortByKey key x xs).mp hm)

private theorem strictlySorted_filter {α : Type} {key : α → Nat} (p : α → Bool) :
    ∀ {L : List α}, StrictlySorted key L → StrictlySorted key (L.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hss⟩ => by
    simp only [List.filter_cons]
    split
    · exact ⟨fun y hy => hx y (List.mem_filter.mp hy).1, strictlySorted_filter p hss⟩
    · exact strictlySorted_filter p hss

private theorem strictlySorted_getElem_lt {α : Type} {key : α → Nat} :
    ∀ {L : List α}, StrictlySorted key L →
      ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
        i < j → key (L[i]'hi) < key (L[j]'hj)
  | [], _, _, _, hi, _, _ => nomatch hi
  | x :: xs, ⟨hx, hss⟩, i, j, hi, hj, hij => by
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hx _ (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact strictlySorted_getElem_lt hss (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (by omega)

private theorem list_mem_getElem {α : Type} :
    ∀ {L : List α} {w : α}, w ∈ L → ∃ (i : Nat) (hi : i < L.length), L[i]'hi = w
  | [], _, hm => nomatch hm
  | x :: xs, w, hm => by
    rcases List.mem_cons.mp hm with rfl | hxs
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨i, hi, heq⟩ := list_mem_getElem hxs
      exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

private theorem strictlySorted_first_eq {α : Type} {key : α → Nat} :
    ∀ {L : List α} {bot : α},
      StrictlySorted key L → bot ∈ L → (∀ z ∈ L, key bot ≤ key z) →
      ∃ (h0 : 0 < L.length), L[0]'h0 = bot
  | [], _, _, hm, _ => nomatch hm
  | x :: xs, bot, ⟨hx, _⟩, hm, hmin => by
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    simp only [List.getElem_cons_zero]
    rcases List.mem_cons.mp hm with rfl | hxs
    · rfl
    · have h1 := hx bot hxs
      have h2 := hmin x List.mem_cons_self
      omega

private theorem strictlySorted_last_eq {α : Type} {key : α → Nat} :
    ∀ {L : List α} {top : α},
      StrictlySorted key L → top ∈ L → (∀ z ∈ L, key z ≤ key top) →
      ∃ (hm : L.length - 1 < L.length), L[L.length - 1]'hm = top
  | [], _, _, hm, _ => nomatch hm
  | [x], top, _, hm, _ => by
    rcases List.mem_cons.mp hm with rfl | hnil
    · exact ⟨Nat.zero_lt_one, rfl⟩
    · nomatch hnil
  | x :: y :: ys, top, ⟨hx, hss⟩, hm, hmax => by
    have hxy : key x < key y := hx y List.mem_cons_self
    have hy_top : key y ≤ key top := hmax y (List.mem_cons_of_mem _ List.mem_cons_self)
    have htop_xs : top ∈ y :: ys := by
      rcases List.mem_cons.mp hm with rfl | hxs
      · omega
      · exact hxs
    obtain ⟨hm', heq⟩ := strictlySorted_last_eq hss htop_xs
      (fun z hz => hmax z (List.mem_cons_of_mem _ hz))
    refine ⟨by simp, ?_⟩
    simpa using heq

/-- Canonical `r₁`-sorted list of the left boundary of `inS`. -/
def bleftList {q : Nat} (r₁ r₂ : Fin q → Nat) (inS : Fin q → Bool) : List (Fin q) :=
  (sortByKey r₁ (finList q)).filter (isLeftBoundary r₁ r₂ inS)

private theorem mem_bleftList {q : Nat} (r₁ r₂ : Fin q → Nat) (inS : Fin q → Bool) (u : Fin q) :
    u ∈ bleftList r₁ r₂ inS ↔ isLeftBoundary r₁ r₂ inS u = true := by
  simp only [bleftList, List.mem_filter, mem_sortByKey]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_finList u, h⟩⟩

private theorem strictlySorted_bleftList {q : Nat} {r₁ : Fin q → Nat} (r₂ : Fin q → Nat)
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v) (inS : Fin q → Bool) :
    StrictlySorted r₁ (bleftList r₁ r₂ inS) :=
  strictlySorted_filter _ (strictlySorted_sortByKey hinj₁ (nodup_finList q))

/-- **Left-Shadow Lemma (`exists_bleft_left_or_eq`)**:
Every element `z` of `inS` either belongs to `bleftList r₁ r₂ inS` or has a witness
`w ∈ bleftList r₁ r₂ inS` strictly to its left (`leftOf r₁ r₂ w z`). -/
private theorem exists_bleft_left_or_eq {q : Nat} (r₁ r₂ : Fin q → Nat)
    {inS : Fin q → Bool} {z : Fin q} (hz : inS z = true) :
    ∃ w ∈ bleftList r₁ r₂ inS, w = z ∨ leftOf r₁ r₂ w z := by
  let candPred (w : Fin q) : Bool := inS w && decide (w = z ∨ leftOf r₁ r₂ w z)
  let cand := (finList q).filter candPred
  have hcand_ne : cand ≠ [] := by
    intro hnil
    have hm : z ∈ cand := List.mem_filter.mpr ⟨mem_finList z, by simp [candPred, hz]⟩
    rw [hnil] at hm; nomatch hm
  obtain ⟨w, hw_mem, hw_min⟩ := exists_argmin_list r₁ hcand_ne
  have hw_p := (List.mem_filter.mp hw_mem).2
  simp only [candPred, Bool.and_eq_true, decide_eq_true_eq] at hw_p
  obtain ⟨hsw, hrel⟩ := hw_p
  have hbw : isLeftBoundary r₁ r₂ inS w = true := by
    rw [isLeftBoundary_iff]
    refine ⟨hsw, fun w' hw' hlo' => ?_⟩
    have hrel' : w' = z ∨ leftOf r₁ r₂ w' z := by
      rcases hrel with rfl | hlo_wz
      · exact .inr hlo'
      · exact .inr ⟨Nat.lt_trans hlo'.1 hlo_wz.1, Nat.lt_trans hlo_wz.2 hlo'.2⟩
    have hm' : w' ∈ cand := List.mem_filter.mpr ⟨mem_finList w', by
      simp only [candPred, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw', hrel'⟩⟩
    have hle_min := hw_min w' hm'
    have := hlo'.1
    omega
  exact ⟨w, (mem_bleftList r₁ r₂ inS w).mpr hbw, hrel⟩

/-- Subposet directed cover relation inside `inS : Fin q → Bool`. -/
def subDirCover {q : Nat} (le : Fin q → Fin q → Bool) (inS : Fin q → Bool) (x y : Fin q) : Bool :=
  inS x && inS y && posetLt le x y &&
    !((finList q).any (fun z => inS z && posetLt le x z && posetLt le z y))

private theorem subDirCover_iff {q : Nat} (le : Fin q → Fin q → Bool) (inS : Fin q → Bool) (x y : Fin q) :
    subDirCover le inS x y = true ↔
      inS x = true ∧ inS y = true ∧ posetLt le x y = true ∧
      ∀ z : Fin q, inS z = true → ¬ (posetLt le x z = true ∧ posetLt le z y = true) := by
  simp only [subDirCover, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  refine ⟨fun ⟨⟨⟨hx, hy⟩, hlt⟩, hall⟩ => ⟨hx, hy, hlt, fun z hz ⟨h1, h2⟩ =>
      hall z (mem_finList z) ⟨⟨hz, h1⟩, h2⟩⟩,
    fun ⟨hx, hy, hlt, hall⟩ => ⟨⟨⟨hx, hy⟩, hlt⟩, fun z _ ⟨⟨hz, h1⟩, h2⟩ => hall z hz ⟨h1, h2⟩⟩⟩

/-- **Consecutive Left-Boundary Cover Lemma (`bleft_consec_cover`)**:
Every consecutive pair `(B[k], B[k+1])` along `B = bleftList r₁ r₂ inS` is a cover in `inS`. -/
private theorem bleft_consec_cover {q : Nat} {le : Fin q → Fin q → Bool} {r₁ r₂ : Fin q → Nat}
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v)
    (hinj₂ : ∀ u v, r₂ u = r₂ v → u = v)
    (hdim : ∀ u v, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v))
    (inS : Fin q → Bool) :
    let B := bleftList r₁ r₂ inS
    ∀ (k : Nat) (hk1 : k + 1 < B.length),
      subDirCover le inS (B[k]'(by omega)) (B[k + 1]'hk1) = true := by
  intro B k hk1
  have hss : StrictlySorted r₁ B := strictlySorted_bleftList r₂ hinj₁ inS
  have hk0 : k < B.length := by omega
  have hb_k : isLeftBoundary r₁ r₂ inS (B[k]'hk0) = true :=
    (mem_bleftList r₁ r₂ inS _).mp (List.getElem_mem hk0)
  have hb_k1 : isLeftBoundary r₁ r₂ inS (B[k + 1]'hk1) = true :=
    (mem_bleftList r₁ r₂ inS _).mp (List.getElem_mem hk1)
  have hr1_lt : r₁ (B[k]'hk0) < r₁ (B[k + 1]'hk1) :=
    strictlySorted_getElem_lt hss hk0 hk1 (by omega)
  have hle_kk1 : le (B[k]'hk0) (B[k + 1]'hk1) = true :=
    isLeftBoundary_le_of_r1_le hinj₁ hinj₂ hdim hb_k hb_k1 (by omega)
  have hne_kk1 : B[k]'hk0 ≠ B[k + 1]'hk1 := fun h => by rw [h] at hr1_lt; omega
  rw [subDirCover_iff]
  refine ⟨((isLeftBoundary_iff r₁ r₂ inS _).mp hb_k).1,
    ((isLeftBoundary_iff r₁ r₂ inS _).mp hb_k1).1,
    (posetLt_iff le _ _).mpr ⟨hle_kk1, hne_kk1⟩, ?_⟩
  intro z hz ⟨hlt1, hlt2⟩
  obtain ⟨hr1_kz, hr2_kz⟩ := dim2_lt_coords hinj₁ hinj₂ hdim hlt1
  obtain ⟨hr1_zk1, _⟩ := dim2_lt_coords hinj₁ hinj₂ hdim hlt2
  obtain ⟨w, hwB, hw_rel⟩ := exists_bleft_left_or_eq r₁ r₂ hz
  have hwB' : w ∈ B := hwB
  obtain ⟨i, hi, hBi⟩ := list_mem_getElem hwB'
  have hr1_wz : r₁ w ≤ r₁ z ∧ r₂ z ≤ r₂ w := by
    rcases hw_rel with rfl | ⟨h1, h2⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨by omega, by omega⟩
  have hi_le_k : i ≤ k := by
    apply Classical.byContradiction; intro hnot
    have hgt : k + 1 ≤ i := by omega
    by_cases heq_i : i = k + 1
    · subst heq_i
      have hbw_eq : B[k + 1]'hk1 = w := hBi
      rw [hbw_eq] at hr1_zk1
      have := hr1_wz.1; omega
    · have hlt_B := strictlySorted_getElem_lt hss hk1 hi (by omega)
      rw [hBi] at hlt_B
      have := hr1_wz.1; omega
  have hb_w : isLeftBoundary r₁ r₂ inS w = true := (mem_bleftList r₁ r₂ inS w).mp hwB
  have hr1_wk : r₁ w ≤ r₁ (B[k]'hk0) := by
    by_cases heq_ik : i = k
    · subst heq_ik
      have hbw_eq : B[i]'hk0 = w := hBi
      rw [hbw_eq]; exact Nat.le_refl _
    · have hlt_B := strictlySorted_getElem_lt hss hi hk0 (by omega)
      rw [hBi] at hlt_B; omega
  have hle_wk : le w (B[k]'hk0) = true :=
    isLeftBoundary_le_of_r1_le hinj₁ hinj₂ hdim hb_w hb_k hr1_wk
  rw [hdim] at hle_wk
  obtain ⟨_, hr2_wk⟩ := of_decide_eq_true hle_wk
  have := hr1_wz.2; omega

/-- Upper and lower branching predicates away from a designated neighbor in `inS`. -/
private def HasOtherUpper {q : Nat} (le : Fin q → Fin q → Bool) (inS : Fin q → Bool)
    (u v : Fin q) : Prop :=
  ∃ y : Fin q, inS y = true ∧ posetLt le u y = true ∧ le v y = false

private def HasOtherLower {q : Nat} (le : Fin q → Fin q → Bool) (inS : Fin q → Bool)
    (u w : Fin q) : Prop :=
  ∃ x : Fin q, inS x = true ∧ posetLt le x u = true ∧ le x w = false

/-- **Kelly–Rival Crossing Obstruction (`kelly_rival_no_cross`)**:
Along `B = bleftList r₁ r₂ inS` of any sublattice `inS` closed under binary joins `joinOp`,
`HasOtherUpper le inS B[k] B[k+1]` and `HasOtherLower le inS B[k+1] B[k]` cannot hold simultaneously! -/
private theorem kelly_rival_no_cross {q : Nat} {le : Fin q → Fin q → Bool} {r₁ r₂ : Fin q → Nat}
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v)
    (hinj₂ : ∀ u v, r₂ u = r₂ v → u = v)
    (hdim : ∀ u v, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v))
    {joinOp : Fin q → Fin q → Fin q}
    (hjoin : ∀ a b, IsJoinOf le a b (joinOp a b))
    {inS : Fin q → Bool}
    (hclosedJ : ∀ a b, inS a = true → inS b = true → inS (joinOp a b) = true) :
    let B := bleftList r₁ r₂ inS
    ∀ (k : Nat) (hk1 : k + 1 < B.length),
      ¬ (HasOtherUpper le inS (B[k]'(by omega)) (B[k + 1]'hk1) ∧
         HasOtherLower le inS (B[k + 1]'hk1) (B[k]'(by omega))) := by
  intro B k hk1 ⟨⟨y, hsy, hlt_ky, hnle_k1y⟩, ⟨x, hsx, hlt_xk1, hnle_xk⟩⟩
  have hk0 : k < B.length := by omega
  let bk := B[k]'hk0
  let bk1 := B[k + 1]'hk1
  have hcov := bleft_consec_cover hinj₁ hinj₂ hdim inS k hk1
  obtain ⟨hs_bk, hs_bk1, hlt_kk1, hno_mid⟩ := (subDirCover_iff le inS bk bk1).mp hcov
  have hb_k : isLeftBoundary r₁ r₂ inS bk = true :=
    (mem_bleftList r₁ r₂ inS bk).mp (List.getElem_mem hk0)
  have hb_k1 : isLeftBoundary r₁ r₂ inS bk1 = true :=
    (mem_bleftList r₁ r₂ inS bk1).mp (List.getElem_mem hk1)
  have hlo_k1_y : leftOf r₁ r₂ bk1 y := by
    rcases dim2_trichotomy hinj₁ hinj₂ hdim bk1 y with h1 | h2 | h3 | h4
    · rw [h1] at hnle_k1y; cases hnle_k1y
    · by_cases hy_eq : y = bk1
      · subst hy_eq
        have hrefl : le bk1 bk1 = true := by rw [hdim]; exact decide_eq_true ⟨Nat.le_refl _, Nat.le_refl _⟩
        rw [hrefl] at hnle_k1y; cases hnle_k1y
      · exact False.elim (hno_mid y hsy ⟨hlt_ky, (posetLt_iff le y bk1).mpr ⟨h2, hy_eq⟩⟩)
    · exact h3
    · exact False.elim (((isLeftBoundary_iff r₁ r₂ inS bk1).mp hb_k1).2 y hsy h4)
  have hlo_k_x : leftOf r₁ r₂ bk x := by
    rcases dim2_trichotomy hinj₁ hinj₂ hdim bk x with h1 | h2 | h3 | h4
    · by_cases hx_eq : x = bk
      · subst hx_eq
        have hrefl : le bk bk = true := by rw [hdim]; exact decide_eq_true ⟨Nat.le_refl _, Nat.le_refl _⟩
        rw [hrefl] at hnle_xk; cases hnle_xk
      · exact False.elim (hno_mid x hsx ⟨(posetLt_iff le bk x).mpr ⟨h1, Ne.symm hx_eq⟩, hlt_xk1⟩)
    · rw [h2] at hnle_xk; cases hnle_xk
    · exact h3
    · exact False.elim (((isLeftBoundary_iff r₁ r₂ inS bk).mp hb_k).2 x hsx h4)
  obtain ⟨_, hr2_ky⟩ := dim2_lt_coords hinj₁ hinj₂ hdim hlt_ky
  obtain ⟨hr1_xk1, _⟩ := dim2_lt_coords hinj₁ hinj₂ hdim hlt_xk1
  have hr1_k1_y : r₁ (B[k + 1]'hk1) < r₁ y := hlo_k1_y.1
  have hr2_x_k : r₂ x < r₂ (B[k]'hk0) := hlo_k_x.2
  have hle_xy : le x y = true := by
    rw [hdim]
    exact decide_eq_true ⟨by omega, by omega⟩
  let s := joinOp bk x
  obtain ⟨hle_ks, hle_xs, hjoin_min⟩ := hjoin bk x
  have hss_s : inS s = true := hclosedJ bk x hs_bk hsx
  have hle_sy : le s y = true := hjoin_min y ((posetLt_iff le bk y).mp hlt_ky).1 hle_xy
  have hle_sk1 : le s bk1 = true :=
    hjoin_min bk1 ((posetLt_iff le bk bk1).mp hlt_kk1).1 ((posetLt_iff le x bk1).mp hlt_xk1).1
  have hs_ne_bk : s ≠ bk := fun heq => by
    have h1 : le x bk = true := heq ▸ hle_xs
    change le x (B[k]'hk0) = true at h1
    rw [h1] at hnle_xk; cases hnle_xk
  have hs_ne_bk1 : s ≠ bk1 := fun heq => by
    have h1 : le bk1 y = true := heq ▸ hle_sy
    change le (B[k + 1]'hk1) y = true at h1
    rw [h1] at hnle_k1y; cases hnle_k1y
  exact hno_mid s hss_s ⟨(posetLt_iff le bk s).mpr ⟨hle_ks, Ne.symm hs_ne_bk⟩,
    (posetLt_iff le s bk1).mpr ⟨hle_sk1, hs_ne_bk1⟩⟩

/-- Combinatorial 1D scan for Kelly–Rival: given `¬ D 1`, `¬ U (m - 2)`, and `¬ (U k ∧ D (k + 1))`
for `1 ≤ k < m - 2` (with `3 ≤ m`), some `1 ≤ k ≤ m - 2` satisfies `¬ U k ∧ ¬ D k`. -/
private theorem exists_unbranched_index {m : Nat} (hm : 3 ≤ m) (U D : Nat → Prop)
    (hd1 : ¬ D 1) (hum : ¬ U (m - 2))
    (hcross : ∀ k, 1 ≤ k → k < m - 2 → ¬ (U k ∧ D (k + 1))) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ m - 2 ∧ ¬ U k ∧ ¬ D k := by
  have go : ∀ (rem k : Nat), 1 ≤ k → k + rem = m - 2 → ¬ D k →
      ∃ j : Nat, 1 ≤ j ∧ j ≤ m - 2 ∧ ¬ U j ∧ ¬ D j := by
    intro rem
    induction rem with
    | zero =>
      intro k hk1 hk_eq hndk
      have hkm : k = m - 2 := by omega
      subst hkm
      exact ⟨m - 2, hk1, Nat.le_refl _, hum, hndk⟩
    | succ rem' ih =>
      intro k hk1 hk_eq hndk
      by_cases huk : U k
      · have hndk1 : ¬ D (k + 1) := fun hd => hcross k hk1 (by omega) ⟨huk, hd⟩
        exact ih (k + 1) (by omega) (by omega) hndk1
      · exact ⟨k, hk1, by omega, huk, hndk⟩
  exact go (m - 3) 1 (Nat.le_refl 1) (by omega) hd1

/-- Bounded closed sublattice predicate inside `(Fin q, le)` with fixed bounds `bot₀, top₀`. -/
private structure IsBoundedSublattice {q : Nat} (joinOp meetOp : Fin q → Fin q → Fin q)
    (bot₀ top₀ : Fin q) (inS : Fin q → Bool) : Prop where
  bot_mem : inS bot₀ = true
  top_mem : inS top₀ = true
  closed_join : ∀ a b, inS a = true → inS b = true → inS (joinOp a b) = true
  closed_meet : ∀ a b, inS a = true → inS b = true → inS (meetOp a b) = true

/-- **Kelly–Rival Inductive Left-Boundary Clique PEO Theorem (`sublattice_peo_sandwich`)**:
Every bounded closed sublattice `inS` of an order-dimension-`≤ 2` finite lattice admits a
global PEO graph `(D, pos)` supported on `inS`, sandwiching `subDirCover le inS` inside
`posetComp le`, in which the entire left boundary `isLeftBoundary r₁ r₂ inS` forms a clique. -/
private theorem sublattice_peo_sandwich {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le)
    {r₁ r₂ : Fin q → Nat}
    (hinj₁ : ∀ u v, r₁ u = r₁ v → u = v)
    (hinj₂ : ∀ u v, r₂ u = r₂ v → u = v)
    (hdim : ∀ u v, le u v = decide (r₁ u ≤ r₁ v ∧ r₂ u ≤ r₂ v))
    {joinOp meetOp : Fin q → Fin q → Fin q}
    (hjoin : ∀ a b, IsJoinOf le a b (joinOp a b))
    (hmeet : ∀ a b, IsMeetOf le a b (meetOp a b))
    {bot₀ top₀ : Fin q}
    (hbot : ∀ x : Fin q, le bot₀ x = true)
    (htop : ∀ x : Fin q, le x top₀ = true) :
    ∀ (sz : Nat) {inS : Fin q → Bool},
      ((finList q).filter inS).length ≤ sz →
      IsBoundedSublattice joinOp meetOp bot₀ top₀ inS →
      ∃ (D : Fin q → Fin q → Bool) (pos : Fin q → Nat),
        IsPEO D pos ∧
        (∀ x y, D x y = true → inS x = true ∧ inS y = true) ∧
        (∀ x y, subDirCover le inS x y = true → D x y = true) ∧
        (∀ x y, x ≠ y → D x y = true → posetComp le x y = true) ∧
        (∀ x y, x ≠ y → isLeftBoundary r₁ r₂ inS x = true →
          isLeftBoundary r₁ r₂ inS y = true → D x y = true)
  | sz, inS, hsz, hsubL => by
    by_cases hallB : ∀ z : Fin q, inS z = true → isLeftBoundary r₁ r₂ inS z = true
    · -- Base case: `inS` equals its left boundary, so `inS` is a chain; complete graph on `inS` works!
      let D (x y : Fin q) : Bool := decide (x ≠ y) && inS x && inS y
      let pos (x : Fin q) : Nat := x.val
      refine ⟨D, pos, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun u => by simp [D],
          fun u v => by
            dsimp only [D]
            by_cases huv : u = v
            · subst huv; simp
            · have hvu : v ≠ u := Ne.symm huv
              simp [huv, hvu, Bool.and_comm],
          fun u v h => Fin.ext h,
          fun v u w hvu hvw _ _ huw => ?_⟩
        simp only [D, Bool.and_eq_true, decide_eq_true_eq] at hvu hvw ⊢
        exact ⟨⟨huw, hvu.2⟩, hvw.2⟩
      · intro x y hd
        simp only [D, Bool.and_eq_true] at hd
        exact ⟨hd.1.2, hd.2⟩
      · intro x y hcov
        obtain ⟨hx, hy, hlt, _⟩ := (subDirCover_iff le inS x y).mp hcov
        have hne : x ≠ y := ((posetLt_iff le x y).mp hlt).2
        simp [D, hne, hx, hy]
      · intro x y hne hd
        simp only [D, Bool.and_eq_true] at hd
        have hbx := hallB x hd.1.2
        have hby := hallB y hd.2
        rcases isLeftBoundary_chain hinj₁ hinj₂ hdim hbx hby with hle | hle
        · simp only [posetComp, Bool.or_eq_true]
          exact .inl ((posetLt_iff le x y).mpr ⟨hle, hne⟩)
        · simp only [posetComp, Bool.or_eq_true]
          exact .inr ((posetLt_iff le y x).mpr ⟨hle, hne.symm⟩)
      · intro x y hne hbx hby
        have hx := ((isLeftBoundary_iff r₁ r₂ inS x).mp hbx).1
        have hy := ((isLeftBoundary_iff r₁ r₂ inS y).mp hby).1
        simp [D, hne, hx, hy]
    · -- Inductive step: `inS` strictly contains `B := bleftList r₁ r₂ inS`!
      have hex_nonB : ∃ z₀ : Fin q, inS z₀ = true ∧ isLeftBoundary r₁ r₂ inS z₀ = false := by
        apply Classical.byContradiction; intro hno
        apply hallB; intro z hz
        apply Classical.byContradiction; intro hnb
        exact hno ⟨z, hz, Bool.eq_false_iff.mpr hnb⟩
      obtain ⟨z₀, hsz₀, hnb_z₀⟩ := hex_nonB
      let B := bleftList r₁ r₂ inS
      have hssB : StrictlySorted r₁ B := strictlySorted_bleftList r₂ hinj₁ inS
      -- `bot₀` and `top₀` both belong to `B`:
      have hb_bot : isLeftBoundary r₁ r₂ inS bot₀ = true := by
        rw [isLeftBoundary_iff]
        refine ⟨hsubL.bot_mem, fun w _ hlo => ?_⟩
        have hle_bw := hbot w
        rw [hdim] at hle_bw
        obtain ⟨h1, _⟩ := of_decide_eq_true hle_bw
        have := hlo.1; omega
      have hb_top : isLeftBoundary r₁ r₂ inS top₀ = true := by
        rw [isLeftBoundary_iff]
        refine ⟨hsubL.top_mem, fun w _ hlo => ?_⟩
        have hle_wt := htop w
        rw [hdim] at hle_wt
        obtain ⟨_, h2⟩ := of_decide_eq_true hle_wt
        have := hlo.2; omega
      have hbot_in_B : bot₀ ∈ B := (mem_bleftList r₁ r₂ inS bot₀).mpr hb_bot
      have htop_in_B : top₀ ∈ B := (mem_bleftList r₁ r₂ inS top₀).mpr hb_top
      have hr1_bot_le : ∀ z ∈ B, r₁ bot₀ ≤ r₁ z := fun z _ => by
        have hle := hbot z; rw [hdim] at hle; exact (of_decide_eq_true hle).1
      have hr1_le_top : ∀ z ∈ B, r₁ z ≤ r₁ top₀ := fun z _ => by
        have hle := htop z; rw [hdim] at hle; exact (of_decide_eq_true hle).1
      obtain ⟨hB0_lt, hB0_eq⟩ := strictlySorted_first_eq hssB hbot_in_B hr1_bot_le
      obtain ⟨hBm_lt, hBm_eq⟩ := strictlySorted_last_eq hssB htop_in_B hr1_le_top
      have hz₀_ne_bot : z₀ ≠ bot₀ := fun h => by subst h; rw [hb_bot] at hnb_z₀; cases hnb_z₀
      have hz₀_ne_top : z₀ ≠ top₀ := fun h => by subst h; rw [hb_top] at hnb_z₀; cases hnb_z₀
      have hlt_bot_z0 : posetLt le bot₀ z₀ = true :=
        (posetLt_iff le bot₀ z₀).mpr ⟨hbot z₀, hz₀_ne_bot.symm⟩
      have hlt_z0_top : posetLt le z₀ top₀ = true :=
        (posetLt_iff le z₀ top₀).mpr ⟨htop z₀, hz₀_ne_top⟩
      have hbot_ne_top : bot₀ ≠ top₀ := fun heq => by
        subst heq
        exact hz₀_ne_bot (hp.antisymm z₀ bot₀ (htop z₀) (hbot z₀))
      -- Prove `3 ≤ B.length`:
      have hB_pos : 0 < B.length := hB0_lt
      have hB_len3 : 3 ≤ B.length := by
        apply Classical.byContradiction; intro hlt3
        by_cases hlen1 : B.length = 1
        · have heq_idx : B.length - 1 = 0 := by omega
          have hbt : top₀ = bot₀ := by
            rw [← hBm_eq, ← hB0_eq]
            simp [heq_idx]
          exact hbot_ne_top hbt.symm
        · have hlen2 : (bleftList r₁ r₂ inS).length = 2 := by change B.length = 2; omega
          have hcov01 : subDirCover le inS (B[0]'(by omega)) (B[1]'(by omega)) = true :=
            bleft_consec_cover hinj₁ hinj₂ hdim inS 0 (by omega)
          obtain ⟨_, _, _, hno_mid⟩ := (subDirCover_iff le inS _ _).mp hcov01
          have hB1_eq : B[1]'(by omega) = top₀ := by
            have hidx : B.length - 1 = 1 := by omega
            simpa [hidx] using hBm_eq
          rw [hB0_eq, hB1_eq] at hno_mid
          exact hno_mid z₀ hsz₀ ⟨hlt_bot_z0, hlt_z0_top⟩
      -- Define `UPred` and `DPred` on `Nat` and apply `exists_unbranched_index`:
      let UPred (k : Nat) : Prop :=
        ∃ (hk1 : k + 1 < B.length), HasOtherUpper le inS (B[k]'(by omega)) (B[k + 1]'hk1)
      let DPred (k : Nat) : Prop :=
        ∃ (hk0 : k < B.length) (_ : 1 ≤ k), HasOtherLower le inS (B[k]'hk0) (B[k - 1]'(by omega))
      have hnd1 : ¬ DPred 1 := by
        intro ⟨hk0, _, x, hsx, hlt_x1, hnle_x0⟩
        have hcov01 := bleft_consec_cover hinj₁ hinj₂ hdim inS 0 hk0
        obtain ⟨_, _, _, hno_mid⟩ := (subDirCover_iff le inS _ _).mp hcov01
        simp only [Nat.sub_self] at hnle_x0
        rw [hB0_eq] at hnle_x0 hno_mid
        by_cases hxb : x = bot₀
        · subst hxb; rw [hp.refl] at hnle_x0; cases hnle_x0
        · exact hno_mid x hsx ⟨(posetLt_iff le bot₀ x).mpr ⟨hbot x, Ne.symm hxb⟩, hlt_x1⟩
      have hnum : ¬ UPred (B.length - 2) := by
        intro ⟨hk1, y, hsy, hlt_my, hnle_topy⟩
        have hidx : B.length - 2 + 1 = B.length - 1 := by omega
        have hcov_last := bleft_consec_cover hinj₁ hinj₂ hdim inS (B.length - 2) hk1
        obtain ⟨_, _, _, hno_mid⟩ := (subDirCover_iff le inS _ _).mp hcov_last
        have hblast_eq : B[B.length - 2 + 1]'hk1 = top₀ := by
          simpa [hidx] using hBm_eq
        rw [hblast_eq] at hnle_topy hno_mid
        by_cases hyt : y = top₀
        · subst hyt; rw [hp.refl] at hnle_topy; cases hnle_topy
        · exact hno_mid y hsy ⟨hlt_my, (posetLt_iff le y top₀).mpr ⟨htop y, hyt⟩⟩
      have hncross : ∀ k, 1 ≤ k → k < B.length - 2 → ¬ (UPred k ∧ DPred (k + 1)) := by
        intro k _ _ ⟨⟨hk1, hup⟩, ⟨_, _, hdn⟩⟩
        simp only [Nat.add_sub_cancel] at hdn
        exact kelly_rival_no_cross hinj₁ hinj₂ hdim hjoin hsubL.closed_join k hk1 ⟨hup, hdn⟩
      obtain ⟨k, hk1_le, hk_le_m2, hnU, hnD⟩ :=
        exists_unbranched_index hB_len3 UPred DPred hnd1 hnum hncross
      have hk1_lt : k + 1 < B.length := by omega
      have hk_lt : k < B.length := by omega
      have hkm1_lt : k - 1 < B.length := by omega
      let u := B[k]'hk_lt
      let wLow := B[k - 1]'hkm1_lt
      let vHigh := B[k + 1]'hk1_lt
      have hnUp : ¬ HasOtherUpper le inS u vHigh := fun h => hnU ⟨hk1_lt, h⟩
      have hnDn : ¬ HasOtherLower le inS u wLow := fun h => hnD ⟨hk_lt, hk1_le, h⟩
      have hb_u : isLeftBoundary r₁ r₂ inS u = true :=
        (mem_bleftList r₁ r₂ inS u).mp (List.getElem_mem hk_lt)
      have hsu : inS u = true := ((isLeftBoundary_iff r₁ r₂ inS u).mp hb_u).1
      have hb_wLow : isLeftBoundary r₁ r₂ inS wLow = true :=
        (mem_bleftList r₁ r₂ inS wLow).mp (List.getElem_mem hkm1_lt)
      have hb_vHigh : isLeftBoundary r₁ r₂ inS vHigh = true :=
        (mem_bleftList r₁ r₂ inS vHigh).mp (List.getElem_mem hk1_lt)
      have hswLow : inS wLow = true := ((isLeftBoundary_iff r₁ r₂ inS wLow).mp hb_wLow).1
      have hsvHigh : inS vHigh = true := ((isLeftBoundary_iff r₁ r₂ inS vHigh).mp hb_vHigh).1
      have hr1_0_k : r₁ (B[0]'hB0_lt) < r₁ u :=
        strictlySorted_getElem_lt hssB hB0_lt hk_lt (by omega)
      have hr1_k_m : r₁ u < r₁ (B[B.length - 1]'hBm_lt) :=
        strictlySorted_getElem_lt hssB hk_lt hBm_lt (by omega)
      have hu_ne_bot : u ≠ bot₀ := fun h => by rw [h, hB0_eq] at hr1_0_k; omega
      have hu_ne_top : u ≠ top₀ := fun h => by rw [h, hBm_eq] at hr1_k_m; omega
      have hr1_wLow_u : r₁ wLow < r₁ u :=
        strictlySorted_getElem_lt hssB hkm1_lt hk_lt (by omega)
      have hr1_u_vHigh : r₁ u < r₁ vHigh :=
        strictlySorted_getElem_lt hssB hk_lt hk1_lt (by omega)
      have hlt_wLow_u : posetLt le wLow u = true :=
        (posetLt_iff le wLow u).mpr
          ⟨isLeftBoundary_le_of_r1_le hinj₁ hinj₂ hdim hb_wLow hb_u (by omega),
           fun h => by rw [h] at hr1_wLow_u; omega⟩
      have hlt_u_vHigh : posetLt le u vHigh = true :=
        (posetLt_iff le u vHigh).mpr
          ⟨isLeftBoundary_le_of_r1_le hinj₁ hinj₂ hdim hb_u hb_vHigh (by omega),
           fun h => by rw [h] at hr1_u_vHigh; omega⟩
      -- Every upper neighbor `u < y` in `inS` satisfies `vHigh ≤ y`, and lower `x < u` satisfies `x ≤ wLow`:
      have hupper_dom : ∀ y : Fin q, inS y = true → posetLt le u y = true → le vHigh y = true := by
        intro y hsy hlty
        apply Classical.byContradiction; intro hnot
        exact hnUp ⟨y, hsy, hlty, Bool.eq_false_iff.mpr hnot⟩
      have hlower_dom : ∀ x : Fin q, inS x = true → posetLt le x u = true → le x wLow = true := by
        intro x hsx hltx
        apply Classical.byContradiction; intro hnot
        exact hnDn ⟨x, hsx, hltx, Bool.eq_false_iff.mpr hnot⟩
      -- Delete `u`:
      let inS' (z : Fin q) : Bool := inS z && decide (z ≠ u)
      have hsub_S' : ∀ z, inS' z = true → inS z = true := by
        intro z hz; simp only [inS', Bool.and_eq_true] at hz; exact hz.1
      have hsz_lt : ((finList q).filter inS').length < ((finList q).filter inS).length :=
        filter_length_lt_of_strict hsub_S' (mem_finList u) (by simp [inS']) hsu
      cases sz with
      | zero => omega
      | succ sz' =>
        have hsubL' : IsBoundedSublattice joinOp meetOp bot₀ top₀ inS' := {
          bot_mem := by simp [inS', hsubL.bot_mem, hu_ne_bot.symm]
          top_mem := by simp [inS', hsubL.top_mem, hu_ne_top.symm]
          closed_join := by
            intro a b ha' hb'
            simp only [inS', Bool.and_eq_true, decide_eq_true_eq] at ha' hb' ⊢
            refine ⟨hsubL.closed_join a b ha'.1 hb'.1, fun hju => ?_⟩
            obtain ⟨hle_aj, hle_bj, hmin_j⟩ := hjoin a b
            rw [hju] at hle_aj hle_bj hmin_j
            have hlt_au : posetLt le a u = true := (posetLt_iff le a u).mpr ⟨hle_aj, ha'.2⟩
            have hlt_bu : posetLt le b u = true := (posetLt_iff le b u).mpr ⟨hle_bj, hb'.2⟩
            have hle_uw : le u wLow = true :=
              hmin_j wLow (hlower_dom a ha'.1 hlt_au) (hlower_dom b hb'.1 hlt_bu)
            obtain ⟨hl_wu, hne_wu⟩ := (posetLt_iff le wLow u).mp hlt_wLow_u
            exact hne_wu (hp.antisymm wLow u hl_wu hle_uw)
          closed_meet := by
            intro a b ha' hb'
            simp only [inS', Bool.and_eq_true, decide_eq_true_eq] at ha' hb' ⊢
            refine ⟨hsubL.closed_meet a b ha'.1 hb'.1, fun hmu => ?_⟩
            obtain ⟨hle_ma, hle_mb, hmax_m⟩ := hmeet a b
            rw [hmu] at hle_ma hle_mb hmax_m
            have hlt_ua : posetLt le u a = true := (posetLt_iff le u a).mpr ⟨hle_ma, ha'.2.symm⟩
            have hlt_ub : posetLt le u b = true := (posetLt_iff le u b).mpr ⟨hle_mb, hb'.2.symm⟩
            have hle_vu : le vHigh u = true :=
              hmax_m vHigh (hupper_dom a ha'.1 hlt_ua) (hupper_dom b hb'.1 hlt_ub)
            obtain ⟨hl_uv, hne_uv⟩ := (posetLt_iff le u vHigh).mp hlt_u_vHigh
            exact hne_uv (hp.antisymm u vHigh hl_uv hle_vu)
        }
        obtain ⟨D', pos', hpeo', hsupp', hcov', hcomp', hcliq'⟩ :=
          sublattice_peo_sandwich hp hinj₁ hinj₂ hdim hjoin hmeet hbot htop sz' (by omega) hsubL'
        have hd'_u_left : ∀ z : Fin q, D' u z = false := fun z =>
          Bool.eq_false_iff.mpr fun hd => by
            have hu' := (hsupp' u z hd).1
            simp [inS'] at hu'
        have hd'_u_right : ∀ z : Fin q, D' z u = false := fun z => by
          rw [hpeo'.2.1 z u]; exact hd'_u_left z
        let uEdge (x y : Fin q) : Bool :=
          (decide (x = u ∧ y ≠ u) && isLeftBoundary r₁ r₂ inS y) ||
          (decide (y = u ∧ x ≠ u) && isLeftBoundary r₁ r₂ inS x)
        let D (x y : Fin q) : Bool := D' x y || uEdge x y
        let pos (x : Fin q) : Nat := if x = u then 0 else pos' x + 1
        refine ⟨D, pos, ?_, ?_, ?_, ?_, ?_⟩
        · -- `IsPEO D pos`:
          refine ⟨fun x => by simp [D, uEdge, hpeo'.1 x],
            fun x y => by
              dsimp only [D, uEdge]
              rw [hpeo'.2.1 x y, Bool.or_comm ((decide (x = u ∧ y ≠ u) && _)) _],
            fun x y hpeq => by
              dsimp only [pos] at hpeq
              by_cases hxu : x = u <;> by_cases hyu : y = u
              · rw [hxu, hyu]
              · simp [hxu, hyu] at hpeq
              · simp [hxu, hyu] at hpeq
              · simp only [hxu, hyu, ↓reduceIte] at hpeq
                exact hpeo'.2.2.1 x y (by omega),
            fun v a b hdva hdvb hpva hpvb hab => ?_⟩
          by_cases hvu : v = u
          · subst v
            have hau : a ≠ u := fun h => by subst h; dsimp [pos] at hpva; omega
            have hbu : b ≠ u := fun h => by subst h; dsimp [pos] at hpvb; omega
            dsimp only [D] at hdva hdvb
            rw [hd'_u_left a, Bool.false_or] at hdva
            rw [hd'_u_left b, Bool.false_or] at hdvb
            have hba : isLeftBoundary r₁ r₂ inS a = true := by
              simp only [uEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdva
              rcases hdva with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h.1 hau
            have hbb : isLeftBoundary r₁ r₂ inS b = true := by
              simp only [uEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdvb
              rcases hdvb with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h.1 hbu
            have hsa : inS a = true := ((isLeftBoundary_iff r₁ r₂ inS a).mp hba).1
            have hsb : inS b = true := ((isLeftBoundary_iff r₁ r₂ inS b).mp hbb).1
            have hba' : isLeftBoundary r₁ r₂ inS' a = true :=
              isLeftBoundary_mono r₁ r₂ hsub_S' (by simp [inS', hsa, hau]) hba
            have hbb' : isLeftBoundary r₁ r₂ inS' b = true :=
              isLeftBoundary_mono r₁ r₂ hsub_S' (by simp [inS', hsb, hbu]) hbb
            have hd'ab : D' a b = true := hcliq' a b hab hba' hbb'
            simp [D, hd'ab]
          · have hau : a ≠ u := fun h => by subst h; simp [pos, hvu] at hpva
            have hbu : b ≠ u := fun h => by subst h; simp [pos, hvu] at hpvb
            have hue_va : uEdge v a = false := by simp [uEdge, hvu, hau]
            have hue_vb : uEdge v b = false := by simp [uEdge, hvu, hbu]
            dsimp only [D] at hdva hdvb
            rw [hue_va, Bool.or_false] at hdva
            rw [hue_vb, Bool.or_false] at hdvb
            simp only [pos, hvu, hau, hbu, ↓reduceIte] at hpva hpvb
            have hd'ab : D' a b = true :=
              hpeo'.2.2.2 v a b hdva hdvb (by omega) (by omega) hab
            simp [D, hd'ab]
        · -- Support on `inS`:
          intro x y hd
          dsimp only [D] at hd
          rw [Bool.or_eq_true] at hd
          rcases hd with hd' | hue
          · obtain ⟨hx', hy'⟩ := hsupp' x y hd'
            exact ⟨hsub_S' x hx', hsub_S' y hy'⟩
          · simp only [uEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hue
            rcases hue with ⟨⟨rfl, _⟩, hby⟩ | ⟨⟨rfl, _⟩, hbx⟩
            · exact ⟨hsu, ((isLeftBoundary_iff r₁ r₂ inS y).mp hby).1⟩
            · exact ⟨((isLeftBoundary_iff r₁ r₂ inS x).mp hbx).1, hsu⟩
        · -- Sub-cover sandwich lower bound:
          intro x y hcov
          obtain ⟨hsx, hsy, hlt_xy, hno_mid⟩ := (subDirCover_iff le inS x y).mp hcov
          by_cases hxu : x = u
          · subst x
            have hle_vy : le vHigh y = true := hupper_dom y hsy hlt_xy
            have hy_eq : y = vHigh := by
              apply Classical.byContradiction; intro hne
              exact hno_mid vHigh hsvHigh ⟨hlt_u_vHigh, (posetLt_iff le vHigh y).mpr ⟨hle_vy, Ne.symm hne⟩⟩
            subst y
            have hne_vu : vHigh ≠ u := fun h => by rw [h] at hr1_u_vHigh; omega
            dsimp only [D, uEdge]
            rw [Bool.or_eq_true]; right
            rw [Bool.or_eq_true]; left
            simp [hne_vu, hb_vHigh]
          · by_cases hyu : y = u
            · subst y
              have hle_xw : le x wLow = true := hlower_dom x hsx hlt_xy
              have hx_eq : x = wLow := by
                apply Classical.byContradiction; intro hne
                exact hno_mid wLow hswLow ⟨(posetLt_iff le x wLow).mpr ⟨hle_xw, hne⟩, hlt_wLow_u⟩
              subst x
              have hne_wu : wLow ≠ u := fun h => by rw [h] at hr1_wLow_u; omega
              dsimp only [D, uEdge]
              rw [Bool.or_eq_true]; right
              rw [Bool.or_eq_true]; right
              simp [hne_wu, hb_wLow]
            · have hcov_S' : subDirCover le inS' x y = true := by
                rw [subDirCover_iff]
                refine ⟨by simp [inS', hsx, hxu], by simp [inS', hsy, hyu], hlt_xy, ?_⟩
                intro z hz' hmid
                exact hno_mid z (hsub_S' z hz') hmid
              have hd' : D' x y = true := hcov' x y hcov_S'
              simp [D, hd']
        · -- Comparability upper bound:
          intro x y hne hd
          dsimp only [D] at hd
          rw [Bool.or_eq_true] at hd
          rcases hd with hd' | hue
          · exact hcomp' x y hne hd'
          · have hbx_y : isLeftBoundary r₁ r₂ inS x = true ∧ isLeftBoundary r₁ r₂ inS y = true := by
              simp only [uEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hue
              rcases hue with ⟨⟨rfl, _⟩, hby⟩ | ⟨⟨rfl, _⟩, hbx⟩
              · exact ⟨hb_u, hby⟩
              · exact ⟨hbx, hb_u⟩
            rcases isLeftBoundary_chain hinj₁ hinj₂ hdim hbx_y.1 hbx_y.2 with hle | hle
            · simp only [posetComp, Bool.or_eq_true]
              exact .inl ((posetLt_iff le x y).mpr ⟨hle, hne⟩)
            · simp only [posetComp, Bool.or_eq_true]
              exact .inr ((posetLt_iff le y x).mpr ⟨hle, hne.symm⟩)
        · -- Left-boundary clique:
          intro x y hne hbx hby
          by_cases hxu : x = u
          · subst x
            dsimp only [D, uEdge]
            rw [Bool.or_eq_true]; right
            rw [Bool.or_eq_true]; left
            simp [hne.symm, hby]
          · by_cases hyu : y = u
            · subst y
              dsimp only [D, uEdge]
              rw [Bool.or_eq_true]; right
              rw [Bool.or_eq_true]; right
              simp [hne, hbx]
            · have hsx := ((isLeftBoundary_iff r₁ r₂ inS x).mp hbx).1
              have hsy := ((isLeftBoundary_iff r₁ r₂ inS y).mp hby).1
              have hbx' := isLeftBoundary_mono r₁ r₂ hsub_S' (by simp [inS', hsx, hxu]) hbx
              have hby' := isLeftBoundary_mono r₁ r₂ hsub_S' (by simp [inS', hsy, hyu]) hby
              have hd' := hcliq' x y hne hbx' hby'
              simp [D, hd']

/-- Computable binary join selector on a finite lattice `(Fin q, le)`. -/
private def isJoinBool {q : Nat} (le : Fin q → Fin q → Bool) (x y s : Fin q) : Bool :=
  le x s && le y s && (finList q).all (fun z => !(le x z && le y z) || le s z)

private def isMeetBool {q : Nat} (le : Fin q → Fin q → Bool) (x y m : Fin q) : Bool :=
  le m x && le m y && (finList q).all (fun z => !(le z x && le z y) || le z m)

private theorem isJoinBool_iff {q : Nat} (le : Fin q → Fin q → Bool) (x y s : Fin q) :
    isJoinBool le x y s = true ↔ IsJoinOf le x y s := by
  simp only [isJoinBool, IsJoinOf, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hall⟩ => ⟨h1, h2, fun z hxz hyz => ?_⟩,
    fun ⟨h1, h2, hall⟩ => ⟨⟨h1, h2⟩, fun z _ => ?_⟩⟩
  · rcases hall z (mem_finList z) with hn | hs
    · rcases hn with hx | hy
      · rw [hxz] at hx; cases hx
      · rw [hyz] at hy; cases hy
    · exact hs
  · by_cases hxy : le x z = true ∧ le y z = true
    · exact .inr (hall z hxy.1 hxy.2)
    · left
      by_cases hx : le x z = true
      · exact .inr (Bool.eq_false_iff.mpr fun hy => hxy ⟨hx, hy⟩)
      · exact .inl (Bool.eq_false_iff.mpr hx)

private theorem isMeetBool_iff {q : Nat} (le : Fin q → Fin q → Bool) (x y m : Fin q) :
    isMeetBool le x y m = true ↔ IsMeetOf le x y m := by
  simp only [isMeetBool, IsMeetOf, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hall⟩ => ⟨h1, h2, fun z hzx hzy => ?_⟩,
    fun ⟨h1, h2, hall⟩ => ⟨⟨h1, h2⟩, fun z _ => ?_⟩⟩
  · rcases hall z (mem_finList z) with hn | hm
    · rcases hn with hx | hy
      · rw [hzx] at hx; cases hx
      · rw [hzy] at hy; cases hy
    · exact hm
  · by_cases hxy : le z x = true ∧ le z y = true
    · exact .inr (hall z hxy.1 hxy.2)
    · left
      by_cases hx : le z x = true
      · exact .inr (Bool.eq_false_iff.mpr fun hy => hxy ⟨hx, hy⟩)
      · exact .inl (Bool.eq_false_iff.mpr hx)

private theorem fold_op_bound {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    (op : Fin q → Fin q → Fin q)
    (hop : ∀ a b, le a (op a b) = true ∧ le b (op a b) = true) :
    ∀ (acc : Fin q) (L : List (Fin q)),
      le acc (L.foldl op acc) = true ∧ ∀ x ∈ L, le x (L.foldl op acc) = true
  | acc, [] => ⟨hp.refl acc, fun _ hm => nomatch hm⟩
  | acc, y :: ys => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := fold_op_bound hp op hop (op acc y) ys
    obtain ⟨ha, hy⟩ := hop acc y
    refine ⟨hp.trans _ _ _ ha h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact hp.trans _ _ _ hy h1
    · exact h2 x hxs

/-- **Planar / Order-Dimension-`≤ 2` Lattice Sufficiency (`dim2_lattice_hasPEOSandwich`)**:
Every finite lattice `(Fin q, le)` of order dimension at most `2` admits a PEO sandwich
`G₀(L) ⊆ D ⊆ Comp(L)` (and hence `PosetChainBags le`). -/
theorem dim2_lattice_hasPEOSandwich {q : Nat} {le : Fin q → Fin q → Bool}
    (hlat : IsLattice le) (hdim2 : HasDimLeTwo le) :
    HasPEOSandwich (posetCover le) (posetComp le) := by
  cases q with
  | zero =>
    exact ⟨fun x _ => Fin.elim0 x, fun x => Fin.elim0 x,
      ⟨fun x => Fin.elim0 x, fun x _ => Fin.elim0 x, fun x _ _ => Fin.elim0 x,
       fun x _ _ _ _ _ _ _ => Fin.elim0 x⟩,
      fun x _ _ _ => Fin.elim0 x, fun x _ _ _ => Fin.elim0 x⟩
  | succ q' =>
    obtain ⟨hp, hex_join, hex_meet⟩ := hlat
    obtain ⟨r₁, r₂, hinj₁, hinj₂, hdim⟩ := hdim2
    let joinOp (x y : Fin (q' + 1)) : Fin (q' + 1) :=
      match (finList (q' + 1)).find? (isJoinBool le x y) with
      | some s => s
      | none => x
    let meetOp (x y : Fin (q' + 1)) : Fin (q' + 1) :=
      match (finList (q' + 1)).find? (isMeetBool le x y) with
      | some m => m
      | none => x
    have hjoin : ∀ x y, IsJoinOf le x y (joinOp x y) := by
      intro x y
      dsimp only [joinOp]
      cases hfind : (finList (q' + 1)).find? (isJoinBool le x y) with
      | some s =>
        exact (isJoinBool_iff le x y s).mp (List.find?_some hfind)
      | none =>
        obtain ⟨s₀, hs₀⟩ := hex_join x y
        have hfalse := (List.find?_eq_none.mp hfind) s₀ (mem_finList s₀)
        exact absurd ((isJoinBool_iff le x y s₀).mpr hs₀) hfalse
    have hmeet : ∀ x y, IsMeetOf le x y (meetOp x y) := by
      intro x y
      dsimp only [meetOp]
      cases hfind : (finList (q' + 1)).find? (isMeetBool le x y) with
      | some m =>
        exact (isMeetBool_iff le x y m).mp (List.find?_some hfind)
      | none =>
        obtain ⟨m₀, hm₀⟩ := hex_meet x y
        have hfalse := (List.find?_eq_none.mp hfind) m₀ (mem_finList m₀)
        exact absurd ((isMeetBool_iff le x y m₀).mpr hm₀) hfalse
    let e0 : Fin (q' + 1) := ⟨0, Nat.zero_lt_succ q'⟩
    let top₀ : Fin (q' + 1) := (finList (q' + 1)).foldl joinOp e0
    let bot₀ : Fin (q' + 1) := (finList (q' + 1)).foldl meetOp e0
    have htop : ∀ x, le x top₀ = true := fun x =>
      (fold_op_bound hp joinOp (fun a b => ⟨(hjoin a b).1, (hjoin a b).2.1⟩) e0 (finList _)).2 x (mem_finList x)
    have hbot : ∀ x, le bot₀ x = true := fun x =>
      (fold_op_bound (isPoset_flipLe hp) meetOp (fun a b => ⟨(hmeet a b).1, (hmeet a b).2.1⟩) e0 (finList _)).2 x (mem_finList x)
    let allS : Fin (q' + 1) → Bool := fun _ => true
    have hsubAll : IsBoundedSublattice joinOp meetOp bot₀ top₀ allS :=
      ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    obtain ⟨D, pos, hpeo, _, hcov_dir, hcomp, _⟩ :=
      sublattice_peo_sandwich hp hinj₁ hinj₂ hdim hjoin hmeet hbot htop
        ((finList (q' + 1)).filter allS).length (Nat.le_refl _) hsubAll
    refine ⟨D, pos, hpeo, ?_, hcomp⟩
    intro u v _ hcov
    dsimp only [posetCover] at hcov
    rw [Bool.or_eq_true] at hcov
    have dir_to_sub : ∀ a b, posetDirCover le a b = true → subDirCover le allS a b = true := by
      intro a b hd
      obtain ⟨hlt, hno⟩ := (posetDirCover_iff le a b).mp hd
      exact (subDirCover_iff le allS a b).mpr ⟨rfl, rfl, hlt, fun z _ => hno z⟩
    rcases hcov with h1 | h2
    · exact hcov_dir u v (dir_to_sub u v h1)
    · rw [hpeo.2.1 u v]
      exact hcov_dir v u (dir_to_sub v u h2)

/-- **Planar Bounded Poset Chain-Bag Dichotomy (`dim2_bounded_poset_chainBags_iff_lattice`)**:
For any finite bounded poset `(Fin q, le)` of order dimension at most `2` (in particular, any
planar bounded poset), `PosetChainBags le ↔ IsLattice le`, and equivalently `HasPEOSandwich`
and `HasChordalSandwich` all collapse to `IsLattice le`. -/
theorem dim2_bounded_poset_chainBags_iff_lattice {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {botElem topElem : Fin q}
    (hbot : ∀ x : Fin q, le botElem x = true)
    (htop : ∀ x : Fin q, le x topElem = true)
    (hdim2 : HasDimLeTwo le) :
    PosetChainBags le ↔ IsLattice le :=
  ⟨bounded_poset_chainBags_imp_lattice hp hbot htop,
   fun hlat => (posetChainBags_iff_peo le).mpr (dim2_lattice_hasPEOSandwich hlat hdim2)⟩

theorem dim2_bounded_poset_chordalSandwich_iff_lattice {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {botElem topElem : Fin q}
    (hbot : ∀ x : Fin q, le botElem x = true)
    (htop : ∀ x : Fin q, le x topElem = true)
    (hdim2 : HasDimLeTwo le) :
    HasChordalSandwich (posetCover le) (posetComp le) ↔ IsLattice le :=
  ⟨bounded_poset_chordalSandwich_imp_lattice hp hbot htop,
   fun hlat => hasPEOSandwich_imp_hasChordalSandwich (dim2_lattice_hasPEOSandwich hlat hdim2)⟩

/-! ## Section 4: FCA Galois Polarity, Transpose Duality, and Interval Bigraphs -/

/-- Induced `2k`-cycle (`BipartiteHole`) in a bipartite incidence matrix `inc : R → C → Bool`,
matching `NPCompleteness.BipartiteHole`. -/
def BipartiteHole {R C : Type} (inc : R → C → Bool) (k : Nat) (r : Nat → R) (c : Nat → C) : Prop :=
  (∀ i j, i < j → j < k → r i ≠ r j ∧ c i ≠ c j) ∧
  ∀ i j, i < k → j < k → (inc (r i) (c j) = true ↔ i = j ∨ i = cycNext k j)

/-- Chordal-bipartite predicate: no induced `2k`-cycle for any `k ≥ 3`. -/
def ChordalBipartite {R C : Type} (inc : R → C → Bool) : Prop :=
  ∀ k (r : Nat → R) (c : Nat → C), 3 ≤ k → ¬ BipartiteHole inc k r c

/-- `inc` is `Γ`-free (totally balanced) under injective row/column keys `rKey`, `cKey`:
no `rKey r₁ < rKey r₂` and `cKey c₁ < cKey c₂` form the `[[1, 1], [1, 0]]` submatrix. -/
def IsGammaFree {R C : Type} (inc : R → C → Bool) (rKey : R → Nat) (cKey : C → Nat) : Prop :=
  (∀ r₁ r₂, rKey r₁ = rKey r₂ → r₁ = r₂) ∧
  (∀ c₁ c₂, cKey c₁ = cKey c₂ → c₁ = c₂) ∧
  ∀ r₁ r₂ c₁ c₂, rKey r₁ < rKey r₂ → cKey c₁ < cKey c₂ →
    inc r₁ c₁ = true → inc r₁ c₂ = true → inc r₂ c₁ = true → inc r₂ c₂ = true

/-- **Totally Balanced `⟹` Chordal Bipartite (`chordalBipartite_of_gammaFree`)**. -/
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

/-! ### 4A. Boolean Vectors, Concept Intents, and FCA Galois Transpose Duality -/

/-- Computable extensional equality check on `Fin n → Bool`. -/
def boolVecEq {n : Nat} (x y : Fin n → Bool) : Bool :=
  (finList n).all (fun c => x c == y c)

theorem boolVecEq_iff {n : Nat} (x y : Fin n → Bool) :
    boolVecEq x y = true ↔ x = y := by
  unfold boolVecEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext c
    exact beq_iff_eq.mp (h c (mem_finList c))
  · intro h
    subst h
    intro c _
    exact beq_self_eq_true (x c)

instance boolVecDecEq {n : Nat} : DecidableEq (Fin n → Bool) :=
  fun x y =>
    if h : boolVecEq x y = true then
      isTrue ((boolVecEq_iff x y).mp h)
    else
      isFalse (fun heq => h ((boolVecEq_iff x y).mpr heq))

/-- Pointwise conjunction (column-set intersection) of two Boolean vectors. -/
def rowAnd {α : Type} (r₁ r₂ : α → Bool) : α → Bool :=
  fun c => r₁ c && r₂ c

/-- Iterated intersection of a list of Boolean vectors starting from `acc`. -/
def foldRowAnd {α : Type} (acc : α → Bool) : List (α → Bool) → α → Bool
  | [] => acc
  | r :: rs => foldRowAnd (rowAnd acc r) rs

theorem foldRowAnd_eq_true_iff {α : Type} :
    ∀ (S : List (α → Bool)) (acc : α → Bool) (c : α),
      foldRowAnd acc S c = true ↔ acc c = true ∧ ∀ r ∈ S, r c = true
  | [], acc, c => by
    simp [foldRowAnd]
  | r :: rs, acc, c => by
    simp only [foldRowAnd]
    rw [foldRowAnd_eq_true_iff rs (rowAnd acc r) c]
    simp only [rowAnd, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨ha, hr⟩, hrs⟩ => ⟨ha, hr, hrs⟩, fun ⟨ha, hr, hrs⟩ => ⟨⟨ha, hr⟩, hrs⟩⟩

/-- Row-intersection intent predicate matching `NPCompleteness.IsIntent`. -/
def IsIntent {α : Type} (top : α → Bool) (rows : List (α → Bool)) (x : α → Bool) : Prop :=
  ∃ S : List (α → Bool), (∀ r ∈ S, r ∈ rows) ∧ foldRowAnd top S = x

/-- Boolean subset inclusion (`x ⊆ y`). -/
def BoolSub {α : Type} (x y : α → Bool) : Prop :=
  ∀ c, x c = true → y c = true

/-- Strict Boolean subset inclusion (`x ⊂neq y`). -/
def BoolStrictSub {α : Type} (x y : α → Bool) : Prop :=
  BoolSub x y ∧ x ≠ y

/-- Computable Boolean subset check on `Fin n → Bool`. -/
def boolSubBool {n : Nat} (x y : Fin n → Bool) : Bool :=
  (finList n).all (fun c => !x c || y c)

theorem boolSubBool_iff {n : Nat} (x y : Fin n → Bool) :
    boolSubBool x y = true ↔ BoolSub x y := by
  unfold boolSubBool BoolSub
  rw [List.all_eq_true]
  constructor
  · intro h c hxc
    have hc := h c (mem_finList c)
    rw [hxc] at hc
    exact hc
  · intro h c _
    cases hxc : x c with
    | false => rfl
    | true =>
      have hyc := h c hxc
      rw [hyc]
      rfl

theorem boolSub_refl {α : Type} (x : α → Bool) : BoolSub x x :=
  fun _ h => h

theorem boolSub_trans {α : Type} {x y z : α → Bool}
    (h₁ : BoolSub x y) (h₂ : BoolSub y z) : BoolSub x z :=
  fun c hc => h₂ c (h₁ c hc)

theorem boolSub_antisymm {α : Type} {x y : α → Bool}
    (h₁ : BoolSub x y) (h₂ : BoolSub y x) : x = y := by
  funext c
  exact Bool.eq_iff_iff.mpr ⟨h₁ c, h₂ c⟩

/-- Row-intersection intent predicate of a binary matrix `A : Fin nR → Fin nC → Bool`,
matching `NPCompleteness.IsIntentOf`. -/
def IsIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (x : Fin nC → Bool) : Prop :=
  IsIntent (fun _ => true) ((finList nR).map A) x

/-- Directed Hasse cover edge `x ≺ y` in the row-intersection intent lattice of `A`,
matching `NPCompleteness.IsIntentCover`. -/
def IsIntentCover {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (x y : Fin nC → Bool) : Prop :=
  IsIntentOf A x ∧ IsIntentOf A y ∧ BoolStrictSub x y ∧
  ∀ z : Fin nC → Bool, IsIntentOf A z → ¬ (BoolStrictSub x z ∧ BoolStrictSub z y)

/-- **`CHAIN-BAGS(A)` (`MatrixChainBags A`)**, matching `NPCompleteness.MatrixChainBags` verbatim. -/
def MatrixChainBags {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m)
    (bag : Fin m → (Fin nC → Bool) → Bool)
    (rootOf : (Fin nC → Bool) → Fin m),
    (∀ x : Fin nC → Bool, IsIntentOf A x → Root t (fun b => bag b x = true) (rootOf x)) ∧
    (∀ x y : Fin nC → Bool, IsIntentCover A x y → ∃ b : Fin m, bag b x = true ∧ bag b y = true) ∧
    (∀ (b : Fin m) (x y : Fin nC → Bool), IsIntentOf A x → IsIntentOf A y →
      bag b x = true → bag b y = true → BoolSub x y ∨ BoolSub y x)

/-- Matrix transpose `Aᵀ : Fin nC → Fin nR → Bool`. -/
def transposeMatrix {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Fin nC → Fin nR → Bool :=
  fun j i => A i j

/-- FCA extent operator `U' = { i ∈ Fin nR | U ⊆ A i }`. -/
def extentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (U : Fin nC → Bool) : Fin nR → Bool :=
  fun i => boolSubBool U (A i)

theorem extentOf_eq_true_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (U : Fin nC → Bool) (i : Fin nR) :
    extentOf A U i = true ↔ BoolSub U (A i) :=
  boolSubBool_iff U (A i)

/-- FCA intent-of-extent operator `E' = ⋂_{i : E i = true} A i`. -/
def intentOfExtent {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (E : Fin nR → Bool) : Fin nC → Bool :=
  foldRowAnd (fun _ => true) (((finList nR).filter E).map A)

theorem intentOfExtent_eq_true_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (E : Fin nR → Bool) (j : Fin nC) :
    intentOfExtent A E j = true ↔ ∀ i : Fin nR, E i = true → A i j = true := by
  unfold intentOfExtent
  rw [foldRowAnd_eq_true_iff]
  constructor
  · intro ⟨_, hall⟩ i hi
    exact hall (A i) (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨mem_finList i, hi⟩, rfl⟩)
  · intro hall
    refine ⟨rfl, fun r hr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact hall i (List.mem_filter.mp hi).2

theorem extentOf_transpose {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (E : Fin nR → Bool) :
    extentOf (transposeMatrix A) E = intentOfExtent A E := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [extentOf_eq_true_iff, intentOfExtent_eq_true_iff]
  rfl

theorem galois_sub_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (U : Fin nC → Bool) (E : Fin nR → Bool) :
    BoolSub U (intentOfExtent A E) ↔ BoolSub E (extentOf A U) := by
  constructor
  · intro h i hi
    exact (extentOf_eq_true_iff A U i).mpr
      (fun j hj => (intentOfExtent_eq_true_iff A E j).mp (h j hj) i hi)
  · intro h j hj
    exact (intentOfExtent_eq_true_iff A E j).mpr
      (fun i hi => (extentOf_eq_true_iff A U i).mp (h i hi) j hj)

/-- FCA closure operator `U'' = intentOfExtent A (extentOf A U)`. -/
def intentClosure {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (U : Fin nC → Bool) : Fin nC → Bool :=
  intentOfExtent A (extentOf A U)

theorem boolSub_intentClosure {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (U : Fin nC → Bool) :
    BoolSub U (intentClosure A U) :=
  (galois_sub_iff A U (extentOf A U)).mpr (boolSub_refl _)

theorem extentOf_antitone {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {U V : Fin nC → Bool} (h : BoolSub U V) :
    BoolSub (extentOf A V) (extentOf A U) := by
  intro i hi
  exact (extentOf_eq_true_iff A U i).mpr
    (boolSub_trans h ((extentOf_eq_true_iff A V i).mp hi))

theorem intentClosure_mono {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {U V : Fin nC → Bool} (h : BoolSub U V) :
    BoolSub (intentClosure A U) (intentClosure A V) := by
  unfold intentClosure
  rw [← extentOf_transpose, ← extentOf_transpose]
  exact extentOf_antitone (transposeMatrix A) (extentOf_antitone A h)

theorem isIntentOf_intentOfExtent {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (E : Fin nR → Bool) :
    IsIntentOf A (intentOfExtent A E) := by
  refine ⟨((finList nR).filter E).map A, ?_, rfl⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact List.mem_map.mpr ⟨i, (List.mem_filter.mp hi).1, rfl⟩

theorem isIntentOf_iff_intentClosure_eq {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (U : Fin nC → Bool) :
    IsIntentOf A U ↔ intentClosure A U = U := by
  constructor
  · intro ⟨S, hSrows, hSfold⟩
    apply boolSub_antisymm _ (boolSub_intentClosure A U)
    intro j hj
    rw [← hSfold]
    apply (foldRowAnd_eq_true_iff S (fun _ => true) j).mpr
    refine ⟨rfl, fun r hr => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hSrows r hr)
    have hi : extentOf A U i = true := by
      apply (extentOf_eq_true_iff A U i).mpr
      intro c hc
      rw [← hSfold] at hc
      exact ((foldRowAnd_eq_true_iff S (fun _ => true) c).mp hc).2 (A i) hr
    exact (intentOfExtent_eq_true_iff A (extentOf A U) j).mp hj i hi
  · intro heq
    rw [← heq]
    exact isIntentOf_intentOfExtent A (extentOf A U)

theorem isIntentOf_transpose_extent {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (U : Fin nC → Bool) :
    IsIntentOf (transposeMatrix A) (extentOf A U) := by
  have heq : extentOf A U = intentOfExtent (transposeMatrix A) U :=
    extentOf_transpose (transposeMatrix A) U
  rw [heq]
  exact isIntentOf_intentOfExtent (transposeMatrix A) U

theorem extentOf_transpose_extent {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {U : Fin nC → Bool} (hU : IsIntentOf A U) :
    extentOf (transposeMatrix A) (extentOf A U) = U := by
  rw [extentOf_transpose]
  exact (isIntentOf_iff_intentClosure_eq A U).mp hU

theorem extentOf_sub_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {U V : Fin nC → Bool} (hU : IsIntentOf A U) (hV : IsIntentOf A V) :
    BoolSub U V ↔ BoolSub (extentOf A V) (extentOf A U) := by
  constructor
  · exact extentOf_antitone A
  · intro h
    have h2 := extentOf_antitone (transposeMatrix A) h
    rw [extentOf_transpose_extent A hU, extentOf_transpose_extent A hV] at h2
    exact h2

theorem isIntentCover_transpose_extent {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {x y : Fin nR → Bool} (hcov : IsIntentCover (transposeMatrix A) x y) :
    IsIntentCover A (extentOf (transposeMatrix A) y) (extentOf (transposeMatrix A) x) := by
  obtain ⟨hx, hy, ⟨hxy, hne⟩, hno⟩ := hcov
  have hy' : IsIntentOf A (extentOf (transposeMatrix A) y) :=
    isIntentOf_transpose_extent (transposeMatrix A) y
  have hx' : IsIntentOf A (extentOf (transposeMatrix A) x) :=
    isIntentOf_transpose_extent (transposeMatrix A) x
  have hsub' : BoolSub (extentOf (transposeMatrix A) y) (extentOf (transposeMatrix A) x) :=
    extentOf_antitone (transposeMatrix A) hxy
  have hne' : extentOf (transposeMatrix A) y ≠ extentOf (transposeMatrix A) x := by
    intro heq
    have hback := congrArg (extentOf A) heq
    have hy_inv : extentOf A (extentOf (transposeMatrix A) y) = y :=
      extentOf_transpose_extent (transposeMatrix A) hy
    have hx_inv : extentOf A (extentOf (transposeMatrix A) x) = x :=
      extentOf_transpose_extent (transposeMatrix A) hx
    rw [hy_inv, hx_inv] at hback
    exact hne hback.symm
  refine ⟨hy', hx', ⟨hsub', hne'⟩, fun z hz ⟨⟨hyz, hnez1⟩, ⟨hzx, hnez2⟩⟩ => ?_⟩
  let z' := extentOf A z
  have hz' : IsIntentOf (transposeMatrix A) z' := isIntentOf_transpose_extent A z
  have hz_inv : extentOf (transposeMatrix A) z' = z := extentOf_transpose_extent A hz
  have hxz' : BoolSub x z' := by
    have h1 := extentOf_antitone A hzx
    have hx_inv : extentOf A (extentOf (transposeMatrix A) x) = x :=
      extentOf_transpose_extent (transposeMatrix A) hx
    rw [hx_inv] at h1
    exact h1
  have hz'y : BoolSub z' y := by
    have h1 := extentOf_antitone A hyz
    have hy_inv : extentOf A (extentOf (transposeMatrix A) y) = y :=
      extentOf_transpose_extent (transposeMatrix A) hy
    rw [hy_inv] at h1
    exact h1
  have hnez1' : x ≠ z' := fun heq => by
    rw [heq, hz_inv] at hnez2
    exact hnez2 rfl
  have hnez2' : z' ≠ y := fun heq => by
    rw [← heq, hz_inv] at hnez1
    exact hnez1 rfl
  exact hno z' hz' ⟨⟨hxz', hnez1'⟩, ⟨hz'y, hnez2'⟩⟩

theorem matrixChainBags_imp_transpose {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hcb : MatrixChainBags A) :
    MatrixChainBags (transposeMatrix A) := by
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩ := hcb
  refine ⟨m, t,
    fun b E => bag b (extentOf (transposeMatrix A) E),
    fun E => rootOf (extentOf (transposeMatrix A) E),
    ?_, ?_, ?_⟩
  · intro E _
    exact hroot (extentOf (transposeMatrix A) E) (isIntentOf_transpose_extent (transposeMatrix A) E)
  · intro x y hxy
    obtain ⟨b, hby, hbx⟩ := hcov _ _ (isIntentCover_transpose_extent A hxy)
    exact ⟨b, hbx, hby⟩
  · intro b x y hx hy hbx hby
    have hx' : IsIntentOf A (extentOf (transposeMatrix A) x) :=
      isIntentOf_transpose_extent (transposeMatrix A) x
    have hy' : IsIntentOf A (extentOf (transposeMatrix A) y) :=
      isIntentOf_transpose_extent (transposeMatrix A) y
    rcases hchain b _ _ hx' hy' hbx hby with h1 | h2
    · exact .inr ((extentOf_sub_iff (transposeMatrix A) hy hx).mpr h1)
    · exact .inl ((extentOf_sub_iff (transposeMatrix A) hx hy).mpr h2)

/-- **FCA Galois Transpose Duality (`matrixChainBags_transpose_iff`)**:
Because `(U ↦ extentOf A U, E ↦ extentOf Aᵀ E)` is an order-reversing isomorphism between the
intent lattice of `A` and the intent lattice of `Aᵀ`, reversing every Hasse cover and every chain,
`MatrixChainBags (transposeMatrix A) ↔ MatrixChainBags A`. -/
theorem matrixChainBags_transpose_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    MatrixChainBags (transposeMatrix A) ↔ MatrixChainBags A :=
  ⟨matrixChainBags_imp_transpose, matrixChainBags_imp_transpose⟩

/-! ### 4B. Finite Concept-Intent Lattice `(IntentIdx A, intentPosetLe A)` -/

/-- Prepend a Boolean value at coordinate `0` of `Fin (n + 1) → Bool`. -/
def prependBool {n : Nat} (b : Bool) (v : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j => if hj : j.val = 0 then b else v ⟨j.val - 1, by omega⟩

private theorem prependBool_inj {n : Nat} {b₁ b₂ : Bool} {v₁ v₂ : Fin n → Bool}
    (h : prependBool b₁ v₁ = prependBool b₂ v₂) : b₁ = b₂ ∧ v₁ = v₂ := by
  have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
  dsimp only [prependBool] at h0
  refine ⟨h0, funext fun i => ?_⟩
  have hi := congrFun h ⟨i.val + 1, by omega⟩
  dsimp only [prependBool] at hi
  have hne : ¬ (i.val + 1 = 0) := by omega
  simp only [hne, ↓reduceDIte] at hi
  have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
  rw [hidx] at hi
  exact hi

/-- Canonical duplicate-free enumeration of all `2^n` Boolean vectors `Fin n → Bool`. -/
def allBoolVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun x => Fin.elim0 x]
  | n + 1 => (allBoolVecs n).map (prependBool false) ++ (allBoolVecs n).map (prependBool true)

theorem mem_allBoolVecs : ∀ {n : Nat} (v : Fin n → Bool), v ∈ allBoolVecs n
  | 0, v => by
    have heq : v = (fun x : Fin 0 => Fin.elim0 x) := funext (fun x => Fin.elim0 x)
    rw [heq]
    exact List.Mem.head _
  | n + 1, v => by
    let v' : Fin n → Bool := fun i => v ⟨i.val + 1, by omega⟩
    have hv : prependBool (v ⟨0, Nat.zero_lt_succ n⟩) v' = v := by
      funext j
      dsimp only [prependBool, v']
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceDIte]
        have hj0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
        rw [hj0]
      · simp only [hj, ↓reduceDIte]
        have hjj : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp; omega)
        rw [hjj]
    have hmem' : v' ∈ allBoolVecs n := mem_allBoolVecs v'
    dsimp only [allBoolVecs]
    rw [← hv]
    cases hb : v ⟨0, Nat.zero_lt_succ n⟩ with
    | false =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨v', hmem', rfl⟩)
    | true =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v', hmem', rfl⟩)

private theorem nodup_append_disj {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂ → False) → (l₁ ++ l₂).Nodup
  | [], _, _, h₂, _ => h₂
  | a :: as, l₂, ha, h₂, hdisj => by
    obtain ⟨hna, has_nd⟩ := List.nodup_cons.mp ha
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨?_, nodup_append_disj has_nd h₂ (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    rintro (h1 | h2)
    · exact hna h1
    · exact hdisj a (List.Mem.head _) h2

theorem nodup_allBoolVecs : ∀ (n : Nat), (allBoolVecs n).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩
  | n + 1 => by
    dsimp only [allBoolVecs]
    have ih := nodup_allBoolVecs n
    have h1 : ((allBoolVecs n).map (prependBool false)).Nodup :=
      nodup_map_of_inj (fun _ _ h => (prependBool_inj h).2) ih
    have h2 : ((allBoolVecs n).map (prependBool true)).Nodup :=
      nodup_map_of_inj (fun _ _ h => (prependBool_inj h).2) ih
    exact nodup_append_disj h1 h2 (fun w hw1 hw2 => by
      obtain ⟨u1, _, rfl⟩ := List.mem_map.mp hw1
      obtain ⟨u2, _, heq⟩ := List.mem_map.mp hw2
      have hb := (prependBool_inj heq).1
      cases hb)

/-- Duplicate-free list of all row-intersection intents of `A`. -/
def intentList {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : List (Fin nC → Bool) :=
  (allBoolVecs nC).filter (fun U => decide (intentClosure A U = U))

theorem mem_intentList_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (U : Fin nC → Bool) :
    U ∈ intentList A ↔ IsIntentOf A U := by
  unfold intentList
  rw [List.mem_filter, decide_eq_true_eq, ← isIntentOf_iff_intentClosure_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_allBoolVecs U, h⟩⟩

theorem nodup_intentList {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    (intentList A).Nodup :=
  (nodup_allBoolVecs nC).filter _

/-- Finite index type `Fin |(intentList A)|` of the concept-intent lattice of `A`. -/
abbrev IntentIdx {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Type :=
  Fin (intentList A).length

/-- The `u`-th intent of `A`. -/
def intentAt {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (u : IntentIdx A) : Fin nC → Bool :=
  (intentList A)[u.val]'u.isLt

/-- Subset partial order on `IntentIdx A`. -/
def intentPosetLe {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (u v : IntentIdx A) : Bool :=
  boolSubBool (intentAt A u) (intentAt A v)

theorem intentPosetLe_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (u v : IntentIdx A) :
    intentPosetLe A u v = true ↔ BoolSub (intentAt A u) (intentAt A v) :=
  boolSubBool_iff (intentAt A u) (intentAt A v)

theorem intentAt_isIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (u : IntentIdx A) :
    IsIntentOf A (intentAt A u) :=
  (mem_intentList_iff A (intentAt A u)).mp (List.getElem_mem u.isLt)

theorem intentAt_inj {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {u v : IntentIdx A} (h : intentAt A u = intentAt A v) : u = v := by
  apply Classical.byContradiction
  intro hne
  have hval : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
  exact getElem_ne_of_nodup (nodup_intentList A) u.isLt v.isLt hval h

theorem exists_intentIdx_of_isIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {U : Fin nC → Bool} (hU : IsIntentOf A U) :
    ∃ u : IntentIdx A, intentAt A u = U := by
  obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem ((mem_intentList_iff A U).mpr hU)
  exact ⟨⟨idx, hlt⟩, heq⟩

theorem intentPoset_isPoset {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    IsPoset (intentPosetLe A) where
  refl u := (intentPosetLe_iff A u u).mpr (boolSub_refl _)
  antisymm u v huv hvu := intentAt_inj A
    (boolSub_antisymm ((intentPosetLe_iff A u v).mp huv) ((intentPosetLe_iff A v u).mp hvu))
  trans u v w huv hvw := (intentPosetLe_iff A u w).mpr
    (boolSub_trans ((intentPosetLe_iff A u v).mp huv) ((intentPosetLe_iff A v w).mp hvw))

theorem intentPoset_isLattice {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    IsLattice (intentPosetLe A) := by
  refine ⟨intentPoset_isPoset A, ?_, ?_⟩
  · intro u v
    let joinU : Fin nC → Bool := intentClosure A (fun j => intentAt A u j || intentAt A v j)
    have hjoinInt : IsIntentOf A joinU :=
      isIntentOf_intentOfExtent A (extentOf A (fun j => intentAt A u j || intentAt A v j))
    obtain ⟨s, hs⟩ := exists_intentIdx_of_isIntentOf A hjoinInt
    refine ⟨s, ?_, ?_, ?_⟩
    · apply (intentPosetLe_iff A u s).mpr
      rw [hs]
      exact boolSub_trans
        (fun j hj => by rw [Bool.or_eq_true]; exact .inl hj)
        (boolSub_intentClosure A _)
    · apply (intentPosetLe_iff A v s).mpr
      rw [hs]
      exact boolSub_trans
        (fun j hj => by rw [Bool.or_eq_true]; exact .inr hj)
        (boolSub_intentClosure A _)
    · intro z huz hvz
      apply (intentPosetLe_iff A s z).mpr
      rw [hs]
      have hub : BoolSub (fun j => intentAt A u j || intentAt A v j) (intentAt A z) := by
        intro j hj
        rw [Bool.or_eq_true] at hj
        rcases hj with h1 | h2
        · exact (intentPosetLe_iff A u z).mp huz j h1
        · exact (intentPosetLe_iff A v z).mp hvz j h2
      have hmono := intentClosure_mono A hub
      rw [(isIntentOf_iff_intentClosure_eq A (intentAt A z)).mp (intentAt_isIntentOf A z)] at hmono
      exact hmono
  · intro u v
    let meetU : Fin nC → Bool := rowAnd (intentAt A u) (intentAt A v)
    have hmeetInt : IsIntentOf A meetU := by
      apply (isIntentOf_iff_intentClosure_eq A meetU).mpr
      apply boolSub_antisymm _ (boolSub_intentClosure A meetU)
      intro j hj
      have hmu : BoolSub (intentClosure A meetU) (intentAt A u) := by
        have h1 := intentClosure_mono A (U := meetU) (fun c hc => (Bool.and_eq_true _ _).mp hc |>.1)
        rw [(isIntentOf_iff_intentClosure_eq A (intentAt A u)).mp (intentAt_isIntentOf A u)] at h1
        exact h1
      have hmv : BoolSub (intentClosure A meetU) (intentAt A v) := by
        have h1 := intentClosure_mono A (U := meetU) (fun c hc => (Bool.and_eq_true _ _).mp hc |>.2)
        rw [(isIntentOf_iff_intentClosure_eq A (intentAt A v)).mp (intentAt_isIntentOf A v)] at h1
        exact h1
      exact Bool.and_eq_true _ _ |>.mpr ⟨hmu j hj, hmv j hj⟩
    obtain ⟨m, hm⟩ := exists_intentIdx_of_isIntentOf A hmeetInt
    refine ⟨m, ?_, ?_, ?_⟩
    · apply (intentPosetLe_iff A m u).mpr
      rw [hm]
      exact fun c hc => (Bool.and_eq_true _ _).mp hc |>.1
    · apply (intentPosetLe_iff A m v).mpr
      rw [hm]
      exact fun c hc => (Bool.and_eq_true _ _).mp hc |>.2
    · intro z hzu hzv
      apply (intentPosetLe_iff A z m).mpr
      rw [hm]
      intro c hc
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨(intentPosetLe_iff A z u).mp hzu c hc, (intentPosetLe_iff A z v).mp hzv c hc⟩

theorem posetDirCover_intentPoset_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (u v : IntentIdx A) :
    posetDirCover (intentPosetLe A) u v = true ↔
      IsIntentCover A (intentAt A u) (intentAt A v) := by
  rw [posetDirCover_iff]
  constructor
  · intro ⟨hlt, hno⟩
    obtain ⟨hle, hne⟩ := (posetLt_iff (intentPosetLe A) u v).mp hlt
    refine ⟨intentAt_isIntentOf A u, intentAt_isIntentOf A v,
      ⟨(intentPosetLe_iff A u v).mp hle, fun heq => hne (intentAt_inj A heq)⟩,
      fun z hz ⟨⟨huz, hne1⟩, ⟨hzv, hne2⟩⟩ => ?_⟩
    obtain ⟨w, rfl⟩ := exists_intentIdx_of_isIntentOf A hz
    exact hno w
      ⟨(posetLt_iff (intentPosetLe A) u w).mpr
        ⟨(intentPosetLe_iff A u w).mpr huz, fun heq => hne1 (congrArg (intentAt A) heq)⟩,
       (posetLt_iff (intentPosetLe A) w v).mpr
        ⟨(intentPosetLe_iff A w v).mpr hzv, fun heq => hne2 (congrArg (intentAt A) heq)⟩⟩
  · intro ⟨_, _, ⟨huv, hne⟩, hno⟩
    refine ⟨(posetLt_iff (intentPosetLe A) u v).mpr
      ⟨(intentPosetLe_iff A u v).mpr huv, fun heq => hne (congrArg (intentAt A) heq)⟩,
      fun w ⟨huw, hwv⟩ => ?_⟩
    obtain ⟨h1, hne1⟩ := (posetLt_iff (intentPosetLe A) u w).mp huw
    obtain ⟨h2, hne2⟩ := (posetLt_iff (intentPosetLe A) w v).mp hwv
    exact hno (intentAt A w) (intentAt_isIntentOf A w)
      ⟨⟨(intentPosetLe_iff A u w).mp h1, fun heq => hne1 (intentAt_inj A heq)⟩,
       ⟨(intentPosetLe_iff A w v).mp h2, fun heq => hne2 (intentAt_inj A heq)⟩⟩

/-- Equivalence between `MatrixChainBags A` and `PosetChainBags (intentPosetLe A)`. -/
theorem matrixChainBags_iff_intentPosetChainBags {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    MatrixChainBags A ↔ PosetChainBags (intentPosetLe A) := by
  constructor
  · intro ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩
    refine ⟨m, t, fun b u => bag b (intentAt A u), fun u => rootOf (intentAt A u), ?_, ?_, ?_⟩
    · intro u
      exact hroot (intentAt A u) (intentAt_isIntentOf A u)
    · intro u v _ hcv
      dsimp only [posetCover] at hcv
      rw [Bool.or_eq_true] at hcv
      rcases hcv with h1 | h2
      · exact hcov _ _ ((posetDirCover_intentPoset_iff A u v).mp h1)
      · obtain ⟨b, hbv, hbu⟩ := hcov _ _ ((posetDirCover_intentPoset_iff A v u).mp h2)
        exact ⟨b, hbu, hbv⟩
    · intro b u v hne hbu hbv
      dsimp only [posetComp]
      rw [Bool.or_eq_true]
      rcases hchain b _ _ (intentAt_isIntentOf A u) (intentAt_isIntentOf A v) hbu hbv with h1 | h2
      · exact .inl ((posetLt_iff (intentPosetLe A) u v).mpr
          ⟨(intentPosetLe_iff A u v).mpr h1, hne⟩)
      · exact .inr ((posetLt_iff (intentPosetLe A) v u).mpr
          ⟨(intentPosetLe_iff A v u).mpr h2, hne.symm⟩)
  · intro ⟨m, t, bag', rootOf', hroot', hcov', hchain'⟩
    let bag : Fin m → (Fin nC → Bool) → Bool :=
      fun b U => (finList (intentList A).length).any (fun u => decide (intentAt A u = U) && bag' b u)
    let rootOf : (Fin nC → Bool) → Fin m :=
      fun U =>
        match ((finList (intentList A).length).filter (fun u => decide (intentAt A u = U))).head? with
        | some u => rootOf' u
        | none => t.root
    have hbag_eq : ∀ (b : Fin m) (u : IntentIdx A), bag b (intentAt A u) = bag' b u := by
      intro b u
      apply Bool.eq_iff_iff.mpr
      dsimp only [bag]
      rw [List.any_eq_true]
      constructor
      · intro ⟨u', _, hand⟩
        obtain ⟨heq, hbu'⟩ := Bool.and_eq_true _ _ |>.mp hand
        have hu' : u' = u := intentAt_inj A (decide_eq_true_eq.mp heq)
        subst hu'
        exact hbu'
      · intro hbu
        exact ⟨u, mem_finList u, Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true rfl, hbu⟩⟩
    have hroot_eq : ∀ u : IntentIdx A, rootOf (intentAt A u) = rootOf' u := by
      intro u
      dsimp only [rootOf]
      cases hfl : (finList (intentList A).length).filter
          (fun w => decide (intentAt A w = intentAt A u)) with
      | nil =>
        have hmem : u ∈ (finList (intentList A).length).filter
            (fun w => decide (intentAt A w = intentAt A u)) :=
          List.mem_filter.mpr ⟨mem_finList u, decide_eq_true rfl⟩
        rw [hfl] at hmem
        cases hmem
      | cons w ws =>
        have hw : w ∈ (finList (intentList A).length).filter
            (fun z => decide (intentAt A z = intentAt A u)) := by
          rw [hfl]
          exact List.Mem.head _
        have hwu : w = u := intentAt_inj A (decide_eq_true_eq.mp (List.mem_filter.mp hw).2)
        subst hwu
        rfl
    refine ⟨m, t, bag, rootOf, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, rfl⟩ := exists_intentIdx_of_isIntentOf A hx
      rw [hroot_eq u]
      have hr := hroot' u
      exact ⟨by rw [hbag_eq]; exact hr.mem,
        fun {b} hb => hr.above (by rw [hbag_eq] at hb; exact hb),
        fun {b₁ b₂} hb₁ ha₁ ha₂ => by
          rw [hbag_eq] at hb₁ ⊢
          exact hr.path hb₁ ha₁ ha₂⟩
    · intro x y hxy
      obtain ⟨u, rfl⟩ := exists_intentIdx_of_isIntentOf A hxy.1
      obtain ⟨v, rfl⟩ := exists_intentIdx_of_isIntentOf A hxy.2.1
      have hdir : posetDirCover (intentPosetLe A) u v = true :=
        (posetDirCover_intentPoset_iff A u v).mpr hxy
      have hne : u ≠ v := fun heq => by
        subst heq
        exact hxy.2.2.1.2 rfl
      have hcv : posetCover (intentPosetLe A) u v = true := by
        dsimp only [posetCover]
        rw [Bool.or_eq_true]
        exact .inl hdir
      obtain ⟨b, hbu, hbv⟩ := hcov' u v hne hcv
      exact ⟨b, by rw [hbag_eq]; exact hbu, by rw [hbag_eq]; exact hbv⟩
    · intro b x y hx hy hbx hby
      obtain ⟨u, rfl⟩ := exists_intentIdx_of_isIntentOf A hx
      obtain ⟨v, rfl⟩ := exists_intentIdx_of_isIntentOf A hy
      by_cases huv : u = v
      · subst huv
        exact .inl (boolSub_refl _)
      · rw [hbag_eq] at hbx hby
        have hcp := hchain' b u v huv hbx hby
        dsimp only [posetComp] at hcp
        rw [Bool.or_eq_true] at hcp
        rcases hcp with h1 | h2
        · exact .inl ((intentPosetLe_iff A u v).mp ((posetLt_iff (intentPosetLe A) u v).mp h1).1)
        · exact .inr ((intentPosetLe_iff A v u).mp ((posetLt_iff (intentPosetLe A) v u).mp h2).1)

/-! ### 4C. Integer Extremum Helpers and Coordinate Dimension-2 Criterion -/

private def maxIntOn {α : Type} (f : α → Int) : α → List α → Int
  | a, [] => f a
  | a, b :: bs =>
    let m := maxIntOn f b bs
    if f a ≤ m then m else f a

private theorem le_maxIntOn {α : Type} (f : α → Int) :
    ∀ (a : α) (bs : List α) (x : α), x ∈ a :: bs → f x ≤ maxIntOn f a bs
  | a, [], x, hx => by
    rcases List.mem_singleton.mp hx with rfl
    exact Int.le_refl _
  | a, b :: bs, x, hx => by
    dsimp only [maxIntOn]
    rcases List.mem_cons.mp hx with rfl | hmem
    · split <;> omega
    · have ih := le_maxIntOn f b bs x hmem
      split <;> omega

private theorem exists_mem_eq_maxIntOn {α : Type} (f : α → Int) :
    ∀ (a : α) (bs : List α), ∃ x ∈ a :: bs, f x = maxIntOn f a bs
  | a, [] => ⟨a, List.Mem.head _, rfl⟩
  | a, b :: bs => by
    dsimp only [maxIntOn]
    by_cases hle : f a ≤ maxIntOn f b bs
    · simp only [hle, ↓reduceIte]
      obtain ⟨w, hw, heq⟩ := exists_mem_eq_maxIntOn f b bs
      exact ⟨w, List.Mem.tail a hw, heq⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨a, List.Mem.head _, rfl⟩

private def minIntOn {α : Type} (f : α → Int) : α → List α → Int
  | a, [] => f a
  | a, b :: bs =>
    let m := minIntOn f b bs
    if f a ≤ m then f a else m

private theorem minIntOn_le {α : Type} (f : α → Int) :
    ∀ (a : α) (bs : List α) (x : α), x ∈ a :: bs → minIntOn f a bs ≤ f x
  | a, [], x, hx => by
    rcases List.mem_singleton.mp hx with rfl
    exact Int.le_refl _
  | a, b :: bs, x, hx => by
    dsimp only [minIntOn]
    rcases List.mem_cons.mp hx with rfl | hmem
    · split <;> omega
    · have ih := minIntOn_le f b bs x hmem
      split <;> omega

private theorem exists_mem_eq_minIntOn {α : Type} (f : α → Int) :
    ∀ (a : α) (bs : List α), ∃ x ∈ a :: bs, f x = minIntOn f a bs
  | a, [] => ⟨a, List.Mem.head _, rfl⟩
  | a, b :: bs => by
    dsimp only [minIntOn]
    by_cases hle : f a ≤ minIntOn f b bs
    · simp only [hle, ↓reduceIte]
      exact ⟨a, List.Mem.head _, rfl⟩
    · simp only [hle, ↓reduceIte]
      obtain ⟨w, hw, heq⟩ := exists_mem_eq_minIntOn f b bs
      exact ⟨w, List.Mem.tail a hw, heq⟩

/-- Any finite poset `(Fin q, le)` represented as componentwise `Int × Int` dominance
`(x₁ u ≤ x₁ v ∧ x₂ u ≤ x₂ v)` has order dimension at most `2`. -/
theorem hasDimLeTwo_of_intCoords {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) (x₁ x₂ : Fin q → Int)
    (hiff : ∀ u v : Fin q, le u v = true ↔ x₁ u ≤ x₁ v ∧ x₂ u ≤ x₂ v) :
    HasDimLeTwo le := by
  cases q with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  | succ q' =>
    let z₀ : Fin (q' + 1) := ⟨0, Nat.zero_lt_succ q'⟩
    let zs : List (Fin (q' + 1)) := (finList q').map Fin.succ
    have hmem_z : ∀ u : Fin (q' + 1), u ∈ z₀ :: zs := fun u => mem_finList u
    let min₁ : Int := minIntOn x₁ z₀ zs
    let min₂ : Int := minIntOn x₂ z₀ zs
    let a₁ : Fin (q' + 1) → Nat := fun u => (x₁ u - min₁).toNat
    let a₂ : Fin (q' + 1) → Nat := fun u => (x₂ u - min₂).toNat
    have hmin₁ : ∀ u, min₁ ≤ x₁ u := fun u => minIntOn_le x₁ z₀ zs u (hmem_z u)
    have hmin₂ : ∀ u, min₂ ≤ x₂ u := fun u => minIntOn_le x₂ z₀ zs u (hmem_z u)
    have ha₁_iff : ∀ u v, a₁ u ≤ a₁ v ↔ x₁ u ≤ x₁ v := by
      intro u v
      have h1 := hmin₁ u
      have h2 := hmin₁ v
      dsimp only [a₁]
      omega
    have ha₂_iff : ∀ u v, a₂ u ≤ a₂ v ↔ x₂ u ≤ x₂ v := by
      intro u v
      have h1 := hmin₂ u
      have h2 := hmin₂ v
      dsimp only [a₂]
      omega
    let M : Nat := 1 + (maxIntOn (fun w => ((a₁ w + a₂ w : Nat) : Int)) z₀ zs).toNat
    have hM : ∀ u : Fin (q' + 1), a₁ u < M ∧ a₂ u < M := by
      intro u
      have hm := le_maxIntOn (fun w => ((a₁ w + a₂ w : Nat) : Int)) z₀ zs u (hmem_z u)
      dsimp only [M] at hm ⊢
      omega
    refine ⟨fun u => a₁ u * M + a₂ u, fun u => a₂ u * M + a₁ u, ?_, ?_, ?_⟩
    · intro u v heq
      obtain ⟨ha1, ha2⟩ := lex_pair_inj (hM u).2 (hM v).2 heq
      have hx1 : x₁ u ≤ x₁ v ∧ x₁ v ≤ x₁ u :=
        ⟨(ha₁_iff u v).mp (Nat.le_of_eq ha1), (ha₁_iff v u).mp (Nat.le_of_eq ha1.symm)⟩
      have hx2 : x₂ u ≤ x₂ v ∧ x₂ v ≤ x₂ u :=
        ⟨(ha₂_iff u v).mp (Nat.le_of_eq ha2), (ha₂_iff v u).mp (Nat.le_of_eq ha2.symm)⟩
      exact hp.antisymm u v ((hiff u v).mpr ⟨hx1.1, hx2.1⟩) ((hiff v u).mpr ⟨hx1.2, hx2.2⟩)
    · intro u v heq
      obtain ⟨ha2, ha1⟩ := lex_pair_inj (hM u).1 (hM v).1 heq
      have hx1 : x₁ u ≤ x₁ v ∧ x₁ v ≤ x₁ u :=
        ⟨(ha₁_iff u v).mp (Nat.le_of_eq ha1), (ha₁_iff v u).mp (Nat.le_of_eq ha1.symm)⟩
      have hx2 : x₂ u ≤ x₂ v ∧ x₂ v ≤ x₂ u :=
        ⟨(ha₂_iff u v).mp (Nat.le_of_eq ha2), (ha₂_iff v u).mp (Nat.le_of_eq ha2.symm)⟩
      exact hp.antisymm u v ((hiff u v).mpr ⟨hx1.1, hx2.1⟩) ((hiff v u).mpr ⟨hx1.2, hx2.2⟩)
    · intro u v
      apply Bool.eq_iff_iff.mpr
      dsimp only
      rw [decide_eq_true_eq, hiff, ← ha₁_iff, ← ha₂_iff]
      constructor
      · intro ⟨h1, h2⟩
        constructor
        · by_cases hlt : a₁ u < a₁ v
          · have hm : (a₁ u + 1) * M ≤ a₁ v * M := Nat.mul_le_mul_right M hlt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hb := (hM u).2
            omega
          · have heq : a₁ u = a₁ v := by omega
            rw [heq]
            omega
        · by_cases hlt : a₂ u < a₂ v
          · have hm : (a₂ u + 1) * M ≤ a₂ v * M := Nat.mul_le_mul_right M hlt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hb := (hM u).1
            omega
          · have heq : a₂ u = a₂ v := by omega
            rw [heq]
            omega
      · intro ⟨hr1, hr2⟩
        exact ⟨lex_pair_le_first (hM u).2 (hM v).2 hr1,
               lex_pair_le_first (hM u).1 (hM v).1 hr2⟩

/-! ### 4D. Interval Bigraphs: Chordal Bipartiteness, Order Dimension `≤ 2`, and `MatrixChainBags` -/

/-- Nonempty closed integer interval `[lo, hi]` with `lo ≤ hi`. -/
structure IntInterval where
  lo : Int
  hi : Int
  valid : lo ≤ hi

/-- Boolean intersection predicate for two closed integer intervals. -/
def intervalsMeet (I J : IntInterval) : Bool :=
  decide (I.lo ≤ J.hi ∧ J.lo ≤ I.hi)

theorem intervalsMeet_iff (I J : IntInterval) :
    intervalsMeet I J = true ↔ I.lo ≤ J.hi ∧ J.lo ≤ I.hi := by
  unfold intervalsMeet
  exact decide_eq_true_iff

theorem intervalsMeet_symm (I J : IntInterval) :
    intervalsMeet I J = intervalsMeet J I := by
  apply Bool.eq_iff_iff.mpr
  rw [intervalsMeet_iff, intervalsMeet_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- Bipartite incidence matrix of an interval bigraph given by row intervals `rowIv`
and column intervals `colIv` (Harary–Kabell–McMorris 1982; Müller 1997). -/
def intervalBigraphMatrix {nR nC : Nat}
    (rowIv : Fin nR → IntInterval) (colIv : Fin nC → IntInterval) :
    Fin nR → Fin nC → Bool :=
  fun i j => intervalsMeet (rowIv i) (colIv j)

theorem transpose_intervalBigraphMatrix {nR nC : Nat}
    (rowIv : Fin nR → IntInterval) (colIv : Fin nC → IntInterval) :
    transposeMatrix (intervalBigraphMatrix rowIv colIv) = intervalBigraphMatrix colIv rowIv := by
  funext j i
  exact intervalsMeet_symm (rowIv i) (colIv j)

/-- **Interval Bigraphs `⟹` Chordal Bipartite (`intervalBigraph_chordalBipartite`)**:
Every interval bigraph has zero induced `2k`-cycles for all `k ≥ 3`. -/
theorem intervalBigraph_chordalBipartite {nR nC : Nat}
    (rowIv : Fin nR → IntInterval) (colIv : Fin nC → IntInterval) :
    ChordalBipartite (intervalBigraphMatrix rowIv colIv) := by
  intro k r c hk ⟨_, hedge⟩
  cases k with
  | zero => omega
  | succ k' =>
    let z₀ : Fin (k' + 1) := ⟨0, Nat.zero_lt_succ k'⟩
    let zs : List (Fin (k' + 1)) := (finList k').map Fin.succ
    obtain ⟨t₀, _, ht₀⟩ :=
      exists_mem_eq_maxIntOn (fun t : Fin (k' + 1) => (rowIv (r t.val)).lo) z₀ zs
    let i₀ := t₀.val
    have hi₀ : i₀ < k' + 1 := t₀.isLt
    have hmax_lo : ∀ i < k' + 1, (rowIv (r i)).lo ≤ (rowIv (r i₀)).lo := by
      intro i hi
      have hm := le_maxIntOn (fun t : Fin (k' + 1) => (rowIv (r t.val)).lo) z₀ zs
        ⟨i, hi⟩ (mem_finList ⟨i, hi⟩)
      dsimp only at ht₀ hm
      rw [← ht₀] at hm
      exact hm
    let j₁ := i₀
    let j₂ := cycPrev (k' + 1) i₀
    have hj₁ : j₁ < k' + 1 := hi₀
    have hj₂ : j₂ < k' + 1 := cycPrev_lt hi₀
    have hr0_c1 := (intervalsMeet_iff _ _).mp ((hedge i₀ j₁ hi₀ hj₁).mpr (.inl rfl))
    have hr0_c2 := (intervalsMeet_iff _ _).mp
      ((hedge i₀ j₂ hi₀ hj₂).mpr (.inr (cycNext_prev hi₀).symm))
    by_cases hclo : (colIv (c j₂)).lo ≤ (colIv (c j₁)).lo
    · let i₁ := cycNext (k' + 1) i₀
      have hi₁ : i₁ < k' + 1 := cycNext_lt hi₀
      have hi₁_ne : i₀ ≠ i₁ := by unfold i₁ cycNext; split <;> omega
      have hr1_c1 := (intervalsMeet_iff _ _).mp ((hedge i₁ j₁ hi₁ hj₁).mpr (.inr rfl))
      have hchord : intervalBigraphMatrix rowIv colIv (r i₁) (c j₂) = true :=
        (intervalsMeet_iff _ _).mpr ⟨Int.le_trans (hmax_lo i₁ hi₁) hr0_c2.1,
                                     Int.le_trans hclo hr1_c1.2⟩
      have hmem := (hedge i₁ j₂ hi₁ hj₂).mp hchord
      rw [cycNext_prev hi₀] at hmem
      rcases hmem with h1 | h2
      · change (if i₀ + 1 = k' + 1 then 0 else i₀ + 1) =
            (if i₀ = 0 then k' + 1 - 1 else i₀ - 1) at h1
        split at h1 <;> split at h1 <;> omega
      · exact hi₁_ne h2.symm
    · let i₂ := j₂
      have hi₂ : i₂ < k' + 1 := hj₂
      have hi₂_ne : i₀ ≠ i₂ := by unfold i₂ j₂ cycPrev; split <;> omega
      have hr2_c2 := (intervalsMeet_iff _ _).mp ((hedge i₂ j₂ hi₂ hj₂).mpr (.inl rfl))
      have hclo2 : (colIv (c j₁)).lo ≤ (colIv (c j₂)).lo := by omega
      have hchord : intervalBigraphMatrix rowIv colIv (r i₂) (c j₁) = true :=
        (intervalsMeet_iff _ _).mpr ⟨Int.le_trans (hmax_lo i₂ hi₂) hr0_c1.1,
                                     Int.le_trans hclo2 hr2_c2.2⟩
      have hmem := (hedge i₂ j₁ hi₂ hj₁).mp hchord
      rcases hmem with h1 | h2
      · exact hi₂_ne h1.symm
      · change (if i₀ = 0 then k' + 1 - 1 else i₀ - 1) =
            (if i₀ + 1 = k' + 1 then 0 else i₀ + 1) at h2
        split at h2 <;> split at h2 <;> omega

/-- **Interval Bigraph Concept-Lattice Dimension Theorem (`intervalBigraph_intentPoset_hasDimLeTwo`)**:
For every interval bigraph `A = intervalBigraphMatrix rowIv colIv`, the row-extent dominance
coordinates `(- max_{i ∈ ext(U)} (rowIv i).lo, min_{i ∈ ext(U)} (rowIv i).hi)` embed the concept
intent lattice `(IntentIdx A, intentPosetLe A)` into `(ℤ², ≤ × ≤)`, so its order dimension is
at most `2` (hence its Hasse diagram is planar by Baker–Fishburn–Roberts 1971). -/
theorem intervalBigraph_intentPoset_hasDimLeTwo {nR nC : Nat}
    (rowIv : Fin nR → IntInterval) (colIv : Fin nC → IntInterval) :
    HasDimLeTwo (intentPosetLe (intervalBigraphMatrix rowIv colIv)) := by
  let A := intervalBigraphMatrix rowIv colIv
  cases nR with
  | zero =>
    apply hasDimLeTwo_of_intCoords (intentPoset_isPoset A) (fun _ => 0) (fun _ => 0)
    intro u v
    have hall_true : ∀ w : IntentIdx A, intentAt A w = fun _ => true := by
      intro w
      rw [← (isIntentOf_iff_intentClosure_eq A (intentAt A w)).mp (intentAt_isIntentOf A w)]
      rfl
    rw [intentPosetLe_iff, hall_true u, hall_true v]
    exact ⟨fun _ => ⟨Int.le_refl _, Int.le_refl _⟩, fun _ => boolSub_refl _⟩
  | succ nR' =>
    let r₀ : Fin (nR' + 1) := ⟨0, Nat.zero_lt_succ nR'⟩
    let rs : List (Fin (nR' + 1)) := (finList nR').map Fin.succ
    let topX₁ : Int := (- minIntOn (fun i => (rowIv i).lo) r₀ rs) + 1
    let topX₂ : Int := (maxIntOn (fun i => (rowIv i).hi) r₀ rs) + 1
    let extL : IntentIdx A → List (Fin (nR' + 1)) :=
      fun u => (finList (nR' + 1)).filter (extentOf A (intentAt A u))
    let x₁ : IntentIdx A → Int := fun u =>
      match extL u with
      | [] => topX₁
      | e :: es => - (maxIntOn (fun i => (rowIv i).lo) e es)
    let x₂ : IntentIdx A → Int := fun u =>
      match extL u with
      | [] => topX₂
      | e :: es => minIntOn (fun i => (rowIv i).hi) e es
    have hlt_top : ∀ e (es : List (Fin (nR' + 1))),
        - (maxIntOn (fun i => (rowIv i).lo) e es) < topX₁ ∧
        minIntOn (fun i => (rowIv i).hi) e es < topX₂ := by
      intro e es
      have he_r : e ∈ r₀ :: rs := mem_finList e
      have hlo1 : minIntOn (fun i => (rowIv i).lo) r₀ rs ≤ (rowIv e).lo :=
        minIntOn_le (fun i => (rowIv i).lo) r₀ rs e he_r
      have hlo2 : (rowIv e).lo ≤ maxIntOn (fun i => (rowIv i).lo) e es :=
        le_maxIntOn (fun i => (rowIv i).lo) e es e (List.Mem.head _)
      have hhi1 : minIntOn (fun i => (rowIv i).hi) e es ≤ (rowIv e).hi :=
        minIntOn_le (fun i => (rowIv i).hi) e es e (List.Mem.head _)
      have hhi2 : (rowIv e).hi ≤ maxIntOn (fun i => (rowIv i).hi) r₀ rs :=
        le_maxIntOn (fun i => (rowIv i).hi) r₀ rs e he_r
      dsimp only [topX₁, topX₂]
      omega
    have hempty_top : ∀ u : IntentIdx A, extL u = [] → intentAt A u = fun _ => true := by
      intro u hemp
      rw [← (isIntentOf_iff_intentClosure_eq A (intentAt A u)).mp (intentAt_isIntentOf A u)]
      unfold intentClosure intentOfExtent
      change foldRowAnd (fun _ => true) ((extL u).map A) = fun _ => true
      rw [hemp]
      rfl
    apply hasDimLeTwo_of_intCoords (intentPoset_isPoset A) x₁ x₂
    intro u v
    rw [intentPosetLe_iff]
    dsimp only [x₁, x₂]
    cases hu : extL u with
    | nil =>
      cases hv : extL v with
      | nil =>
        simp only []
        rw [hempty_top u hu, hempty_top v hv]
        exact ⟨fun _ => ⟨Int.le_refl _, Int.le_refl _⟩, fun _ => boolSub_refl _⟩
      | cons e₂ es₂ =>
        simp only []
        have hlt := (hlt_top e₂ es₂).1
        constructor
        · intro hsub
          have hut := hempty_top u hu
          have hvt : intentAt A v = fun _ => true := by
            funext j
            apply Bool.eq_iff_iff.mpr
            refine ⟨fun _ => rfl, fun _ => ?_⟩
            have huj : intentAt A u j = true := by rw [hut]
            exact hsub j huj
          have huv_eq : u = v := intentAt_inj A (by rw [hut, hvt])
          subst huv_eq
          rw [hu] at hv
          cases hv
        · intro ⟨h1, _⟩
          omega
    | cons e₁ es₁ =>
      cases hv : extL v with
      | nil =>
        simp only []
        have hlt := hlt_top e₁ es₁
        rw [hempty_top v hv]
        exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ _ _ => rfl⟩
      | cons e₂ es₂ =>
        simp only []
        constructor
        · intro hsub
          have hant : BoolSub (extentOf A (intentAt A v)) (extentOf A (intentAt A u)) :=
            extentOf_antitone A hsub
          have hmem_sub : ∀ w ∈ e₂ :: es₂, w ∈ e₁ :: es₁ := by
            intro w hw
            have hwv : w ∈ extL v := by rw [hv]; exact hw
            have hwu : w ∈ extL u :=
              List.mem_filter.mpr ⟨mem_finList w, hant w (List.mem_filter.mp hwv).2⟩
            rw [hu] at hwu
            exact hwu
          obtain ⟨w₁, hw₁, heq₁⟩ := exists_mem_eq_maxIntOn (fun i => (rowIv i).lo) e₂ es₂
          obtain ⟨w₂, hw₂, heq₂⟩ := exists_mem_eq_minIntOn (fun i => (rowIv i).hi) e₂ es₂
          have hle₁ := le_maxIntOn (fun i => (rowIv i).lo) e₁ es₁ w₁ (hmem_sub w₁ hw₁)
          have hle₂ := minIntOn_le (fun i => (rowIv i).hi) e₁ es₁ w₂ (hmem_sub w₂ hw₂)
          dsimp only at heq₁ heq₂ hle₁ hle₂
          omega
        · intro ⟨h1, h2⟩ j huj
          have hcl_u : intentClosure A (intentAt A u) j = true := by
            rw [(isIntentOf_iff_intentClosure_eq A (intentAt A u)).mp (intentAt_isIntentOf A u)]
            exact huj
          have hall_u := (intentOfExtent_eq_true_iff A (extentOf A (intentAt A u)) j).mp hcl_u
          obtain ⟨i₁, hi₁, heq₁⟩ := exists_mem_eq_maxIntOn (fun i => (rowIv i).lo) e₁ es₁
          obtain ⟨i₂, hi₂, heq₂⟩ := exists_mem_eq_minIntOn (fun i => (rowIv i).hi) e₁ es₁
          have hi₁_ext : extentOf A (intentAt A u) i₁ = true := by
            have hm : i₁ ∈ extL u := by rw [hu]; exact hi₁
            exact (List.mem_filter.mp hm).2
          have hi₂_ext : extentOf A (intentAt A u) i₂ = true := by
            have hm : i₂ ∈ extL u := by rw [hu]; exact hi₂
            exact (List.mem_filter.mp hm).2
          have hm₁ := (intervalsMeet_iff (rowIv i₁) (colIv j)).mp (hall_u i₁ hi₁_ext)
          have hm₂ := (intervalsMeet_iff (rowIv i₂) (colIv j)).mp (hall_u i₂ hi₂_ext)
          rw [← (isIntentOf_iff_intentClosure_eq A (intentAt A v)).mp (intentAt_isIntentOf A v)]
          apply (intentOfExtent_eq_true_iff A (extentOf A (intentAt A v)) j).mpr
          intro i hi_ext
          have hi_mem : i ∈ e₂ :: es₂ := by
            have hm : i ∈ extL v := List.mem_filter.mpr ⟨mem_finList i, hi_ext⟩
            rw [hv] at hm
            exact hm
          have hlo_i := le_maxIntOn (fun w => (rowIv w).lo) e₂ es₂ i hi_mem
          have hhi_i := minIntOn_le (fun w => (rowIv w).hi) e₂ es₂ i hi_mem
          apply (intervalsMeet_iff (rowIv i) (colIv j)).mpr
          have hji₁ := hm₁.1
          have hji₂ := hm₂.2
          dsimp only at heq₁ heq₂ hlo_i hhi_i
          omega

/-- **Interval Bigraph Chain-Bag Theorem (`intervalBigraph_hasChainBags`)**:
Every interval bigraph `A = intervalBigraphMatrix rowIv colIv` satisfies `MatrixChainBags A`
(`w(A) = 1`). -/
theorem intervalBigraph_hasChainBags {nR nC : Nat}
    (rowIv : Fin nR → IntInterval) (colIv : Fin nC → IntInterval) :
    MatrixChainBags (intervalBigraphMatrix rowIv colIv) :=
  (matrixChainBags_iff_intentPosetChainBags _).mpr
    ((posetChainBags_iff_peo _).mpr
      (dim2_lattice_hasPEOSandwich
        (intentPoset_isLattice _)
        (intervalBigraph_intentPoset_hasDimLeTwo rowIv colIv)))

/-- Row-convex / consecutive-ones matrix predicate: there exists an injective column ordering
`π : Fin nC → Nat` under which the `true` entries in every row form a contiguous interval. -/
def IsRowIntervalMatrix {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Prop :=
  ∃ π : Fin nC → Nat,
    (∀ j₁ j₂ : Fin nC, π j₁ = π j₂ → j₁ = j₂) ∧
    ∀ (i : Fin nR) (j₁ j₂ j₃ : Fin nC),
      π j₁ < π j₂ → π j₂ < π j₃ → A i j₁ = true → A i j₃ = true → A i j₂ = true

/-- Column-convex / consecutive-ones-on-columns matrix predicate. -/
def IsColIntervalMatrix {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Prop :=
  IsRowIntervalMatrix (transposeMatrix A)

/-- Biconvex matrix predicate (both row-convex and column-convex). -/
def IsBiconvexMatrix {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Prop :=
  IsRowIntervalMatrix A ∧ IsColIntervalMatrix A

/-- Every row-convex (consecutive-ones) matrix is an interval bigraph (with degenerate point
column intervals `[π j, π j]` and `[-1, -1]` for empty rows). -/
theorem rowInterval_eq_intervalBigraph {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hrow : IsRowIntervalMatrix A) :
    ∃ (rowIv : Fin nR → IntInterval) (colIv : Fin nC → IntInterval),
      A = intervalBigraphMatrix rowIv colIv := by
  obtain ⟨π, hπ_inj, hconv⟩ := hrow
  let colIv : Fin nC → IntInterval :=
    fun j => ⟨(π j : Int), (π j : Int), Int.le_refl _⟩
  let rowIv : Fin nR → IntInterval := fun i =>
    match (finList nC).filter (A i) with
    | [] => ⟨-1, -1, Int.le_refl _⟩
    | j₀ :: js =>
      ⟨minIntOn (fun j => (π j : Int)) j₀ js,
       maxIntOn (fun j => (π j : Int)) j₀ js,
       Int.le_trans
         (minIntOn_le (fun j => (π j : Int)) j₀ js j₀ (List.Mem.head _))
         (le_maxIntOn (fun j => (π j : Int)) j₀ js j₀ (List.Mem.head _))⟩
  refine ⟨rowIv, colIv, funext fun i => funext fun j => ?_⟩
  apply Bool.eq_iff_iff.mpr
  dsimp only [intervalBigraphMatrix, rowIv, colIv]
  cases hfl : (finList nC).filter (A i) with
  | nil =>
    rw [intervalsMeet_iff]
    simp only []
    constructor
    · intro hai
      have hmem : j ∈ (finList nC).filter (A i) := List.mem_filter.mpr ⟨mem_finList j, hai⟩
      rw [hfl] at hmem
      cases hmem
    · intro ⟨_, h2⟩
      omega
  | cons j₀ js =>
    rw [intervalsMeet_iff]
    simp only []
    constructor
    · intro hai
      have hmem : j ∈ j₀ :: js := by
        have hm : j ∈ (finList nC).filter (A i) := List.mem_filter.mpr ⟨mem_finList j, hai⟩
        rw [hfl] at hm
        exact hm
      exact ⟨minIntOn_le (fun w => (π w : Int)) j₀ js j hmem,
             le_maxIntOn (fun w => (π w : Int)) j₀ js j hmem⟩
    · intro ⟨hlo, hhi⟩
      obtain ⟨j₁, hj₁, heq₁⟩ := exists_mem_eq_minIntOn (fun w => (π w : Int)) j₀ js
      obtain ⟨j₃, hj₃, heq₃⟩ := exists_mem_eq_maxIntOn (fun w => (π w : Int)) j₀ js
      have ha₁ : A i j₁ = true := by
        have hm : j₁ ∈ (finList nC).filter (A i) := by rw [hfl]; exact hj₁
        exact (List.mem_filter.mp hm).2
      have ha₃ : A i j₃ = true := by
        have hm : j₃ ∈ (finList nC).filter (A i) := by rw [hfl]; exact hj₃
        exact (List.mem_filter.mp hm).2
      have hp1 : π j₁ ≤ π j := by omega
      have hp3 : π j ≤ π j₃ := by omega
      by_cases he1 : π j₁ = π j
      · rw [← hπ_inj j₁ j he1]
        exact ha₁
      · by_cases he3 : π j = π j₃
        · rw [hπ_inj j j₃ he3]
          exact ha₃
        · exact hconv i j₁ j j₃ (by omega) (by omega) ha₁ ha₃

theorem colInterval_eq_intervalBigraph {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hcol : IsColIntervalMatrix A) :
    ∃ (rowIv : Fin nR → IntInterval) (colIv : Fin nC → IntInterval),
      A = intervalBigraphMatrix rowIv colIv := by
  obtain ⟨colIv, rowIv, heq⟩ := rowInterval_eq_intervalBigraph hcol
  refine ⟨rowIv, colIv, ?_⟩
  have htr := congrArg transposeMatrix heq
  rw [transpose_intervalBigraphMatrix] at htr
  exact htr

theorem rowInterval_chordalBipartite {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hrow : IsRowIntervalMatrix A) : ChordalBipartite A := by
  obtain ⟨rowIv, colIv, rfl⟩ := rowInterval_eq_intervalBigraph hrow
  exact intervalBigraph_chordalBipartite rowIv colIv

theorem rowInterval_hasChainBags {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hrow : IsRowIntervalMatrix A) : MatrixChainBags A := by
  obtain ⟨rowIv, colIv, rfl⟩ := rowInterval_eq_intervalBigraph hrow
  exact intervalBigraph_hasChainBags rowIv colIv

theorem colInterval_chordalBipartite {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hcol : IsColIntervalMatrix A) : ChordalBipartite A := by
  obtain ⟨rowIv, colIv, rfl⟩ := colInterval_eq_intervalBigraph hcol
  exact intervalBigraph_chordalBipartite rowIv colIv

theorem colInterval_hasChainBags {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hcol : IsColIntervalMatrix A) : MatrixChainBags A :=
  (matrixChainBags_transpose_iff A).mp (rowInterval_hasChainBags hcol)

theorem biconvex_hasChainBags {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (hbic : IsBiconvexMatrix A) : MatrixChainBags A :=
  rowInterval_hasChainBags hbic.1

/-! ## Section 5: Sharp Separation from Totally Balanced (`Γ`-Free) Matrices -/

/-- Computable check that `A : Fin nR → Fin nC → Bool` is `Γ`-free under standard `(Fin.val, Fin.val)`
row and column orderings. -/
private def isGammaFreeStdBool {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Bool :=
  (finList nR).all fun r₁ =>
    (finList nR).all fun r₂ =>
      (finList nC).all fun c₁ =>
        (finList nC).all fun c₂ =>
          !(decide (r₁.val < r₂.val) && decide (c₁.val < c₂.val) &&
            A r₁ c₁ && A r₁ c₂ && A r₂ c₁) || A r₂ c₂

private theorem isGammaFree_of_stdBool {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    (h : isGammaFreeStdBool A = true) : IsGammaFree A Fin.val Fin.val := by
  refine ⟨fun _ _ hv => Fin.ext hv, fun _ _ hv => Fin.ext hv, ?_⟩
  intro r₁ r₂ c₁ c₂ hr hc h11 h12 h21
  unfold isGammaFreeStdBool at h
  have h1 := List.all_eq_true.mp h r₁ (mem_finList r₁)
  have h2 := List.all_eq_true.mp h1 r₂ (mem_finList r₂)
  have h3 := List.all_eq_true.mp h2 c₁ (mem_finList c₁)
  have h4 := List.all_eq_true.mp h3 c₂ (mem_finList c₂)
  have hdr : decide (r₁.val < r₂.val) = true := decide_eq_true hr
  have hdc : decide (c₁.val < c₂.val) = true := decide_eq_true hc
  rw [hdr, hdc, h11, h12, h21] at h4
  exact h4

/-- Necessary `C₄`-chord condition on any chordal simple graph. -/
private def NoSquare {V : Type} (E : V → V → Prop) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    E a b → E b c → E c d → E d a → E a c ∨ E b d

private theorem chordal_noSquare {n : Nat} {D : Fin n → Fin n → Bool}
    (hirr : ∀ u, D u u = false) (_hsym : ∀ u v, D u v = D v u)
    (hch : Chordal (fun u v => D u v = true)) :
    NoSquare (fun u v => D u v = true) := by
  intro a b c d hac hbd hab hbc hcd hda
  have hab_ne : a ≠ b := fun h => by subst h; rw [hirr] at hab; cases hab
  have hbc_ne : b ≠ c := fun h => by subst h; rw [hirr] at hbc; cases hbc
  have hcd_ne : c ≠ d := fun h => by subst h; rw [hirr] at hcd; cases hcd
  have hda_ne : d ≠ a := fun h => by subst h; rw [hirr] at hda; cases hda
  have hnd : ([a, b, c, d] : List (Fin n)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, not_false, List.Pairwise.nil⟩
    · rintro (rfl | rfl | rfl)
      · exact hab_ne rfl
      · exact hac rfl
      · exact hda_ne.symm rfl
    · rintro (rfl | rfl)
      · exact hbc_ne rfl
      · exact hbd rfl
    · rintro rfl
      exact hcd_ne rfl
  have hsc : SimpleCycle (fun u v => D u v = true) [a, b, c, d] := by
    refine ⟨Nat.le_refl 4, hnd, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => exact hab
    | 1 => exact hbc
    | 2 => exact hcd
    | 3 => exact hda
    | i + 4 => omega
  obtain ⟨i, j, hi, hj, ⟨hij, hj1, hwrap⟩, hchord⟩ := hch [a, b, c, d] hsc
  simp only [List.length_cons, List.length_nil] at hi hj hij hj1 hwrap
  match i, j with
  | 0, 2 => exact .inl hchord
  | 1, 3 => exact .inr hchord
  | 0, 0 | 0, 1 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
  | i + 4, _ => omega
  | _, j + 4 => omega

/-- Computable check for `IsIntentCover A U V`. -/
private def isIntentCoverBool {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (U V : Fin nC → Bool) : Bool :=
  boolVecEq (intentClosure A U) U &&
  boolVecEq (intentClosure A V) V &&
  boolSubBool U V &&
  !boolVecEq U V &&
  (allBoolVecs nC).all fun Z =>
    !(boolVecEq (intentClosure A Z) Z &&
      boolSubBool U Z && !boolVecEq U Z &&
      boolSubBool Z V && !boolVecEq Z V)

private theorem isIntentCover_of_bool {nR nC : Nat} {A : Fin nR → Fin nC → Bool}
    {U V : Fin nC → Bool} (h : isIntentCoverBool A U V = true) :
    IsIntentCover A U V := by
  unfold isIntentCoverBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hU, hV⟩, hsub⟩, hne⟩, hall⟩ := h
  refine ⟨(isIntentOf_iff_intentClosure_eq A U).mpr ((boolVecEq_iff _ _).mp hU),
    (isIntentOf_iff_intentClosure_eq A V).mpr ((boolVecEq_iff _ _).mp hV),
    ⟨(boolSubBool_iff U V).mp hsub, fun heq => by
      rw [(boolVecEq_iff U V).mpr heq] at hne; cases hne⟩,
    fun Z hZ ⟨⟨hUZ, hne1⟩, ⟨hZV, hne2⟩⟩ => ?_⟩
  have hz := hall Z (mem_allBoolVecs Z)
  have bZ : boolVecEq (intentClosure A Z) Z = true :=
    (boolVecEq_iff _ _).mpr ((isIntentOf_iff_intentClosure_eq A Z).mp hZ)
  have bUZ : boolSubBool U Z = true := (boolSubBool_iff U Z).mpr hUZ
  have bZV : boolSubBool Z V = true := (boolSubBool_iff Z V).mpr hZV
  have bn1 : boolVecEq U Z = false :=
    Bool.eq_false_iff.mpr (fun h1 => hne1 ((boolVecEq_iff U Z).mp h1))
  have bn2 : boolVecEq Z V = false :=
    Bool.eq_false_iff.mpr (fun h2 => hne2 ((boolVecEq_iff Z V).mp h2))
  rw [bZ, bUZ, bn1, bZV, bn2] at hz
  cases hz

/-- Explicit `6 × 6` `Γ`-free (totally balanced) witness matrix separating totally balanced
chordal-bipartite matrices from interval bigraphs, order-dimension-`≤ 2` concept lattices,
and chain-bag decomposable contexts (`MatrixChainBags`). -/
def gammaFreeWitness6Row : Nat → Nat → Bool
  | 0, 0 => true | 0, 3 => true
  | 1, 1 => true | 1, 3 => true
  | 2, 2 => true | 2, 4 => true
  | 3, 0 => true | 3, 2 => true | 3, 3 => true | 3, 4 => true
  | 4, 1 => true | 4, 3 => true | 4, 4 => true | 4, 5 => true
  | 5, 4 => true | 5, 5 => true
  | _, _ => false

/-- The `6 × 6` `Γ`-free witness matrix `W₆ : Fin 6 → Fin 6 → Bool`. -/
def gammaFreeWitness6 : Fin 6 → Fin 6 → Bool :=
  fun i j => gammaFreeWitness6Row i.val j.val

/-- `gammaFreeWitness6` is `Γ`-free (totally balanced) in standard row/column order. -/
theorem gammaFreeWitness6_isGammaFree :
    IsGammaFree gammaFreeWitness6 Fin.val Fin.val :=
  isGammaFree_of_stdBool (by decide)

/-- `gammaFreeWitness6` is chordal bipartite. -/
theorem gammaFreeWitness6_chordalBipartite :
    ChordalBipartite gammaFreeWitness6 :=
  chordalBipartite_of_gammaFree gammaFreeWitness6_isGammaFree

private def w6Hub : Fin 6 → Bool := fun j => j.val == 3 || j.val == 4
private def w6L1  : Fin 6 → Bool := fun j => j.val == 4
private def w6L2  : Fin 6 → Bool := fun j => j.val == 3
private def w6H1  : Fin 6 → Bool := gammaFreeWitness6 ⟨4, by decide⟩
private def w6H2  : Fin 6 → Bool := gammaFreeWitness6 ⟨3, by decide⟩
private def w6E11 : Fin 6 → Bool := gammaFreeWitness6 ⟨5, by decide⟩
private def w6E12 : Fin 6 → Bool := gammaFreeWitness6 ⟨2, by decide⟩
private def w6E21 : Fin 6 → Bool := gammaFreeWitness6 ⟨1, by decide⟩
private def w6E22 : Fin 6 → Bool := gammaFreeWitness6 ⟨0, by decide⟩

/-- **Sharp `Γ`-Free Non-Chain-Bag Theorem (`gammaFreeWitness6_not_chainBags`)**:
Although `gammaFreeWitness6` is `Γ`-free (totally balanced) and chordal bipartite, its 11-element
concept-intent lattice contains a 4-ear chordal obstruction around hub `{3, 4}`, so
`¬ MatrixChainBags gammaFreeWitness6`. -/
theorem gammaFreeWitness6_not_chainBags :
    ¬ MatrixChainBags gammaFreeWitness6 := by
  intro hcb
  have hp : PosetChainBags (intentPosetLe gammaFreeWitness6) :=
    (matrixChainBags_iff_intentPosetChainBags gammaFreeWitness6).mp hcb
  have hsand : HasChordalSandwich
      (posetCover (intentPosetLe gammaFreeWitness6))
      (posetComp (intentPosetLe gammaFreeWitness6)) :=
    hasPEOSandwich_imp_hasChordalSandwich ((posetChainBags_iff_peo _).mp hp)
  obtain ⟨D, hirr, hsym, hch, hcov, hcomp⟩ := hsand
  have hnsq := chordal_noSquare hirr hsym hch
  let E : (Fin 6 → Bool) → (Fin 6 → Bool) → Prop :=
    fun X Y => ∃ u v : IntentIdx gammaFreeWitness6,
      intentAt gammaFreeWitness6 u = X ∧ intentAt gammaFreeWitness6 v = Y ∧ D u v = true
  have rule : NoSquare E := by
    intro a b c d hac hbd
      ⟨ua, ub₁, ha1, hb1, dab⟩ ⟨ub₂, uc₁, hb2, hc1, dbc⟩
      ⟨uc₂, ud₁, hc2, hd1, dcd⟩ ⟨ud₂, ua₂, hd2, ha2, dda⟩
    have hub : ub₂ = ub₁ := intentAt_inj gammaFreeWitness6 (hb2.trans hb1.symm)
    have huc : uc₂ = uc₁ := intentAt_inj gammaFreeWitness6 (hc2.trans hc1.symm)
    have hud : ud₂ = ud₁ := intentAt_inj gammaFreeWitness6 (hd2.trans hd1.symm)
    have hua : ua₂ = ua := intentAt_inj gammaFreeWitness6 (ha2.trans ha1.symm)
    rw [hub] at dbc
    rw [huc] at dcd
    rw [hud, hua] at dda
    have huac : ua ≠ uc₁ := fun h => hac (ha1.symm.trans ((congrArg (intentAt gammaFreeWitness6) h).trans hc1))
    have hubd : ub₁ ≠ ud₁ := fun h => hbd (hb1.symm.trans ((congrArg (intentAt gammaFreeWitness6) h).trans hd1))
    rcases hnsq ua ub₁ uc₁ ud₁ huac hubd dab dbc dcd dda with dac | dbd
    · exact .inl ⟨ua, uc₁, ha1, hc1, dac⟩
    · exact .inr ⟨ub₁, ud₁, hb1, hd1, dbd⟩
  have has : ∀ X Y : Fin 6 → Bool,
      isIntentCoverBool gammaFreeWitness6 X Y = true → E X Y ∧ E Y X := by
    intro X Y hb
    have hic := isIntentCover_of_bool hb
    obtain ⟨u, rfl⟩ := exists_intentIdx_of_isIntentOf gammaFreeWitness6 hic.1
    obtain ⟨v, rfl⟩ := exists_intentIdx_of_isIntentOf gammaFreeWitness6 hic.2.1
    have hne : u ≠ v := fun h => by subst h; exact hic.2.2.1.2 rfl
    have hdir : posetDirCover (intentPosetLe gammaFreeWitness6) u v = true :=
      (posetDirCover_intentPoset_iff gammaFreeWitness6 u v).mpr hic
    have hcv : posetCover (intentPosetLe gammaFreeWitness6) u v = true := by
      dsimp only [posetCover]
      rw [Bool.or_eq_true]
      exact .inl hdir
    have hduv : D u v = true := hcov u v hne hcv
    have hdvu : D v u = true := by rw [hsym v u]; exact hduv
    exact ⟨⟨u, v, rfl, rfl, hduv⟩, ⟨v, u, rfl, rfl, hdvu⟩⟩
  have only : ∀ X Y : Fin 6 → Bool,
      E X Y → (boolSubBool X Y || boolSubBool Y X) = true := by
    rintro X Y ⟨u, v, rfl, rfl, hduv⟩
    have hne : u ≠ v := fun h => by subst h; rw [hirr] at hduv; cases hduv
    have hcp := hcomp u v hne hduv
    dsimp only [posetComp] at hcp
    rw [Bool.or_eq_true] at hcp ⊢
    rcases hcp with h1 | h2
    · exact .inl ((posetLt_iff (intentPosetLe gammaFreeWitness6) u v).mp h1).1
    · exact .inr ((posetLt_iff (intentPosetLe gammaFreeWitness6) v u).mp h2).1
  have force : ∀ a b d : Fin 6 → Bool,
      boolVecEq a b = false →
      (boolSubBool w6Hub d || boolSubBool d w6Hub) = false →
      isIntentCoverBool gammaFreeWitness6 a w6Hub = true →
      isIntentCoverBool gammaFreeWitness6 w6Hub b = true →
      isIntentCoverBool gammaFreeWitness6 a d = true →
      isIntentCoverBool gammaFreeWitness6 d b = true →
      E a b ∧ E b a := by
    intro a b d hab_f hd_incomp h1 h2 h3 h4
    have hab : a ≠ b := fun h => by rw [(boolVecEq_iff a b).mpr h] at hab_f; cases hab_f
    have hne : w6Hub ≠ d := fun h => by
      subst h
      have hrefl : boolSubBool w6Hub w6Hub = true := (boolSubBool_iff _ _).mpr (boolSub_refl _)
      rw [hrefl] at hd_incomp
      cases hd_incomp
    have ban : ¬ E w6Hub d := fun e => by
      rw [only w6Hub d e] at hd_incomp
      cases hd_incomp
    exact ⟨(rule a w6Hub b d hab hne (has _ _ h1).1 (has _ _ h2).1
        (has _ _ h4).2 (has _ _ h3).2).resolve_right ban,
      (rule b w6Hub a d hab.symm hne (has _ _ h2).2 (has _ _ h1).2
        (has _ _ h3).1 (has _ _ h4).1).resolve_right ban⟩
  have ea := force w6L1 w6H1 w6E11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eb := force w6L2 w6H1 w6E21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ec := force w6L2 w6H2 w6E22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ed := force w6L1 w6H2 w6E12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL_ne : w6L1 ≠ w6L2 := fun h => by
    have hb : boolVecEq w6L1 w6L2 = false := by decide
    rw [(boolVecEq_iff _ _).mpr h] at hb
    cases hb
  have hH_ne : w6H1 ≠ w6H2 := fun h => by
    have hb : boolVecEq w6H1 w6H2 = false := by decide
    rw [(boolVecEq_iff _ _).mpr h] at hb
    cases hb
  rcases rule w6L1 w6H1 w6L2 w6H2 hL_ne hH_ne ea.1 eb.2 ec.1 ed.2 with eL | eH
  · have hinc : (boolSubBool w6L1 w6L2 || boolSubBool w6L2 w6L1) = false := by decide
    rw [only w6L1 w6L2 eL] at hinc
    cases hinc
  · have hinc : (boolSubBool w6H1 w6H2 || boolSubBool w6H2 w6H1) = false := by decide
    rw [only w6H1 w6H2 eH] at hinc
    cases hinc

/-- **Corollary (`gammaFreeWitness6_not_dimLeTwo`)**:
The 11-element concept-intent lattice of `gammaFreeWitness6` has order dimension strictly `> 2`
(hence is non-planar by Baker–Fishburn–Roberts 1971). -/
theorem gammaFreeWitness6_not_dimLeTwo :
    ¬ HasDimLeTwo (intentPosetLe gammaFreeWitness6) :=
  fun hdim =>
    gammaFreeWitness6_not_chainBags
      ((matrixChainBags_iff_intentPosetChainBags gammaFreeWitness6).mpr
        ((posetChainBags_iff_peo _).mpr
          (dim2_lattice_hasPEOSandwich (intentPoset_isLattice gammaFreeWitness6) hdim)))

/-- **Corollary (`gammaFreeWitness6_not_intervalBigraph`)**:
`gammaFreeWitness6` is `Γ`-free (totally balanced) and chordal bipartite, yet is NOT an interval
bigraph under any closed integer interval representation. -/
theorem gammaFreeWitness6_not_intervalBigraph :
    ∀ (rowIv colIv : Fin 6 → IntInterval),
      gammaFreeWitness6 ≠ intervalBigraphMatrix rowIv colIv :=
  fun rowIv colIv heq =>
    gammaFreeWitness6_not_chainBags (heq ▸ intervalBigraph_hasChainBags rowIv colIv)

theorem gammaFreeWitness6_not_rowInterval :
    ¬ IsRowIntervalMatrix gammaFreeWitness6 :=
  fun h => gammaFreeWitness6_not_chainBags (rowInterval_hasChainBags h)

theorem gammaFreeWitness6_not_colInterval :
    ¬ IsColIntervalMatrix gammaFreeWitness6 :=
  fun h => gammaFreeWitness6_not_chainBags (colInterval_hasChainBags h)

/-! ## Axiom Verification -/

#print axioms hasTreeBagDecomp_iff_hasPEOSandwich
#print axioms bounded_poset_chordalSandwich_imp_lattice
#print axioms bounded_poset_chainBags_imp_lattice
#print axioms posetChainBags_flipLe_iff
#print axioms dim2_lattice_hasPEOSandwich
#print axioms dim2_bounded_poset_chainBags_iff_lattice
#print axioms dim2_bounded_poset_chordalSandwich_iff_lattice
#print axioms matrixChainBags_transpose_iff
#print axioms intervalBigraph_chordalBipartite
#print axioms intervalBigraph_intentPoset_hasDimLeTwo
#print axioms intervalBigraph_hasChainBags
#print axioms rowInterval_hasChainBags
#print axioms colInterval_hasChainBags
#print axioms biconvex_hasChainBags
#print axioms gammaFreeWitness6_isGammaFree
#print axioms gammaFreeWitness6_chordalBipartite
#print axioms gammaFreeWitness6_not_chainBags
#print axioms gammaFreeWitness6_not_dimLeTwo
#print axioms gammaFreeWitness6_not_intervalBigraph

end ChainBags.PlanarIntervals


