/-
Copyright (c) 2026 Math Research Contributors. All rights reserved.
 Formalization of Step 8: General Antichain Bag-Width, Submatrix Heredity,
 Universal Chordal-Bipartite Necessity, Bi-Star NP-Completeness, and
 Bipartite Charge Encodings.
 Self-contained in Lean 4.19.0 core (`Std` only, importing `ThreeLeafTrees`);
 zero `sorry`, zero `native_decide`.
-/
import ThreeLeafTrees

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace ChainBags.AntichainWidth

open ChainBags.PlanarIntervals
open ChainBags.TreeConvex
open ChainBags.ThreeLeafTrees

/-! ## Section 1: General Antichain Bag-Width, Galois Polarity, and the Mirsky Bridge

For any carrier predicate `P : α → Prop`, comparison relation `sub : α → α → Prop`, and Boolean
bag `B : α → Bool`, `BagAntichainLe P sub B w` states that every `(w + 1)`-tuple of elements in
`P ∩ B` contains at least one comparable distinct pair `i ≠ j` with `sub (f i) (f j)`.
When `sub` is reflexive on `P`, `¬ BagAntichainLe P sub B w` is equivalent to the existence of
a duplicate-free `(w + 1)`-element antichain in `P ∩ B`.

At `w = 1`, `BagAntichainLe` specializes identically to pairwise comparability (a chain), so
`PosetBagWidthLe le 1 ↔ HasTreeBagDecomp (posetCover le) (posetComp le)` and
`MatrixBagWidthLe A 1 ↔ MatrixChainBags A`. Moreover:
1. Monotone maps (`x ≤ y → π(x) ≤ π(y)`) and antitone Galois maps (`x ≤ y → π(y) ≤ π(x)`)
   preserve `BagAntichainLe`, yielding `MatrixBagWidthLe A w ↔ MatrixBagWidthLe (transposeMatrix A) w`
   for all `w : Nat`.
2. Adding a single chain increases bag antichain width by at most `1` (`bagAntichainLe_union_chain`),
   and covering a bag by `w` chains guarantees `BagAntichainLe ... w` (`bagAntichainLe_of_chainCover`).
3. **Mirsky Height–Bag-Cardinality Bridge (`poset_mirsky_bagCard_le_mul`)**:
   In any finite poset `(Fin q, le)` where every strict chain in `B` has length at most `h` and
   `BagAntichainLe (fun _ => True) (fun u v => le u v = true) B w` holds, partitioning `B` by
   strict chain rank into `h` antichain fibers yields `bagCard B ≤ h * w`, bounding ordinary
   graph treewidth of the Hasse cover graph by `w(P) * height(P) - 1`. -/

section BagWidthFoundations

/-- Antichain size bound `≤ w` on a Boolean bag `B : α → Bool` restricted to `P : α → Prop`:
every `(w + 1)`-tuple in `P ∩ B` contains a comparable pair `i ≠ j` with `sub (f i) (f j)`. -/
def BagAntichainLe {α : Type} (P : α → Prop) (sub : α → α → Prop)
    (B : α → Bool) (w : Nat) : Prop :=
  ∀ f : Fin (w + 1) → α,
    (∀ i : Fin (w + 1), P (f i) ∧ B (f i) = true) →
    ∃ i j : Fin (w + 1), i ≠ j ∧ sub (f i) (f j)

/-- Duplicate-free antichain list inside `P ∩ B`. -/
def IsAntichainList {α : Type} (P : α → Prop) (sub : α → α → Prop)
    (B : α → Bool) (L : List α) : Prop :=
  L.Nodup ∧
  (∀ x ∈ L, P x ∧ B x = true) ∧
  (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ sub x y)

private theorem getElem_ne_of_nodup_idx {α : Type} {L : List α} (hnd : L.Nodup) :
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i]'hi ≠ L[j]'hj := by
  induction L with
  | nil => intro i _ hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    intro i j hi hj hne
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        intro heq
        exact hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- Equivalence between `BagAntichainLe P sub B w` and bounding the length of every duplicate-free
antichain list in `P ∩ B` by `w` (for any reflexive relation `sub` on `P`). -/
theorem bagAntichainLe_iff_antichainList_le {α : Type} {P : α → Prop} {sub : α → α → Prop}
    (hrefl : ∀ x, P x → sub x x) (B : α → Bool) (w : Nat) :
    BagAntichainLe P sub B w ↔
      ∀ L : List α, IsAntichainList P sub B L → L.length ≤ w := by
  constructor
  · intro hbag L ⟨hnd, hmem, hanti⟩
    apply Classical.byContradiction
    intro hgt
    have hge : w + 1 ≤ L.length := by omega
    let f : Fin (w + 1) → α := fun i => L[i.val]'(Nat.lt_of_lt_of_le i.isLt hge)
    obtain ⟨i, j, hij, hsub⟩ := hbag f (fun i => hmem (f i) (List.getElem_mem _))
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hne : f i ≠ f j := getElem_ne_of_nodup_idx hnd _ _ hval
    exact hanti (f i) (List.getElem_mem _) (f j) (List.getElem_mem _) hne hsub
  · intro hlist f hf
    apply Classical.byContradiction
    intro hno
    let L : List α := (finList (w + 1)).map f
    have hinj : ∀ i j : Fin (w + 1), f i = f j → i = j := by
      intro i j heq
      apply Classical.byContradiction
      intro hij
      have href : sub (f i) (f j) := heq ▸ hrefl (f i) (hf i).1
      exact hno ⟨i, j, hij, href⟩
    have hnd : L.Nodup := by
      have hbase : (finList (w + 1)).Nodup := by
        suffices ∀ n : Nat, (finList n).Nodup from this (w + 1)
        intro n
        induction n with
        | zero => exact List.Pairwise.nil
        | succ n ih =>
          simp only [finList, List.nodup_cons, List.mem_map]
          refine ⟨?_, ?_⟩
          · rintro ⟨a, _, ha⟩
            exact Fin.succ_ne_zero a ha
          · exact List.Pairwise.map Fin.succ (fun {a b} hne heq => hne (Fin.succ_inj.mp heq)) ih
      exact List.Pairwise.map f (fun {a b} hne heq => hne (hinj a b heq)) hbase
    have hantiL : IsAntichainList P sub B L := by
      refine ⟨hnd, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact hf i
      · intro x hx y hy hxy hsub
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        have hij : i ≠ j := fun h => hxy (congrArg f h)
        exact hno ⟨i, j, hij, hsub⟩
    have hlen : L.length ≤ w := hlist L hantiL
    have hlen_eq : L.length = w + 1 := by
      simp [L, length_finList]
    omega

/-- Exact specialization at `w = 1`: `BagAntichainLe P sub B 1` iff `P ∩ B` is a `sub`-chain. -/
theorem bagAntichainLe_one_iff {α : Type} (P : α → Prop) (sub : α → α → Prop) (B : α → Bool) :
    BagAntichainLe P sub B 1 ↔
      ∀ x y : α, P x → P y → B x = true → B y = true → sub x y ∨ sub y x := by
  constructor
  · intro h x y hPx hPy hBx hBy
    let f : Fin 2 → α := fun i => if i.val = 0 then x else y
    have hf : ∀ i : Fin 2, P (f i) ∧ B (f i) = true := by
      intro ⟨k, hk⟩
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl <;> simp [f, hPx, hPy, hBx, hBy]
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hsub⟩ := h f hf
    have hi_cases : i = 0 ∨ i = 1 := by omega
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
    · exact absurd rfl hij
    · exact .inl hsub
    · exact .inr hsub
    · exact absurd rfl hij
  · intro hchain f hf
    let i₀ : Fin 2 := ⟨0, by decide⟩
    let i₁ : Fin 2 := ⟨1, by decide⟩
    have hne : i₀ ≠ i₁ := by decide
    rcases hchain (f i₀) (f i₁) (hf i₀).1 (hf i₁).1 (hf i₀).2 (hf i₁).2 with h01 | h10
    · exact ⟨i₀, i₁, hne, h01⟩
    · exact ⟨i₁, i₀, hne.symm, h10⟩

/-- Width monotonicity: `w₁ ≤ w₂ → BagAntichainLe P sub B w₁ → BagAntichainLe P sub B w₂`. -/
theorem bagAntichainLe_mono_width {α : Type} {P : α → Prop} {sub : α → α → Prop}
    {B : α → Bool} {w₁ w₂ : Nat} (hw : w₁ ≤ w₂)
    (h : BagAntichainLe P sub B w₁) : BagAntichainLe P sub B w₂ := by
  intro f hf
  let g : Fin (w₁ + 1) → α := fun i => f ⟨i.val, by omega⟩
  obtain ⟨i, j, hij, hsub⟩ := h g (fun i => hf ⟨i.val, by omega⟩)
  refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, hsub⟩
  intro heq
  have hv : i.val = j.val := by simpa using congrArg Fin.val heq
  exact hij (Fin.ext hv)

/-- Bag-inclusion monotonicity. -/
theorem bagAntichainLe_mono_bag {α : Type} {P : α → Prop} {sub : α → α → Prop}
    {B₁ B₂ : α → Bool} {w : Nat}
    (hsub : ∀ x, P x → B₁ x = true → B₂ x = true)
    (h : BagAntichainLe P sub B₂ w) : BagAntichainLe P sub B₁ w := by
  intro f hf
  exact h f (fun i => ⟨(hf i).1, hsub (f i) (hf i).1 (hf i).2⟩)

/-- Order-reversal symmetry of `BagAntichainLe`. -/
theorem bagAntichainLe_flip_iff {α : Type} (P : α → Prop) (sub : α → α → Prop)
    (B : α → Bool) (w : Nat) :
    BagAntichainLe P (fun x y => sub y x) B w ↔ BagAntichainLe P sub B w := by
  constructor <;> (
    intro h f hf
    obtain ⟨i, j, hij, hsub⟩ := h f hf
    exact ⟨j, i, hij.symm, hsub⟩)

/-- **Monotone Image Transfer (`bagAntichainLe_of_monotone_lift`)**:
If every element in `Q ∩ B'` lifts to a preimage in `P ∩ B` under a monotone map `π`, then
`BagAntichainLe P sub₁ B w` implies `BagAntichainLe Q sub₂ B' w`. -/
theorem bagAntichainLe_of_monotone_lift {α β : Type}
    {P : α → Prop} {Q : β → Prop}
    {sub₁ : α → α → Prop} {sub₂ : β → β → Prop}
    {B : α → Bool} {B' : β → Bool} {w : Nat}
    (π : α → β)
    (hmono : ∀ x y, P x → P y → sub₁ x y → sub₂ (π x) (π y))
    (hlift : ∀ y, Q y → B' y = true → ∃ x, P x ∧ B x = true ∧ π x = y)
    (hB : BagAntichainLe P sub₁ B w) :
    BagAntichainLe Q sub₂ B' w := by
  classical
  intro f hf
  have hex : ∀ i : Fin (w + 1), ∃ x, P x ∧ B x = true ∧ π x = f i :=
    fun i => hlift (f i) (hf i).1 (hf i).2
  let g : Fin (w + 1) → α := fun i => Classical.choose (hex i)
  have hg : ∀ i : Fin (w + 1), P (g i) ∧ B (g i) = true ∧ π (g i) = f i :=
    fun i => Classical.choose_spec (hex i)
  obtain ⟨i, j, hij, hsub⟩ := hB g (fun i => ⟨(hg i).1, (hg i).2.1⟩)
  refine ⟨i, j, hij, ?_⟩
  rw [← (hg i).2.2, ← (hg j).2.2]
  exact hmono (g i) (g j) (hg i).1 (hg j).1 hsub

/-- **Antitone (Galois) Image Transfer (`bagAntichainLe_of_antitone_lift`)**:
If every element in `Q ∩ B'` lifts to a preimage in `P ∩ B` under an antitone map `π`, then
`BagAntichainLe P sub₁ B w` implies `BagAntichainLe Q sub₂ B' w`. -/
theorem bagAntichainLe_of_antitone_lift {α β : Type}
    {P : α → Prop} {Q : β → Prop}
    {sub₁ : α → α → Prop} {sub₂ : β → β → Prop}
    {B : α → Bool} {B' : β → Bool} {w : Nat}
    (π : α → β)
    (hanti : ∀ x y, P x → P y → sub₁ x y → sub₂ (π y) (π x))
    (hlift : ∀ y, Q y → B' y = true → ∃ x, P x ∧ B x = true ∧ π x = y)
    (hB : BagAntichainLe P sub₁ B w) :
    BagAntichainLe Q sub₂ B' w := by
  rw [← bagAntichainLe_flip_iff Q sub₂ B' w]
  exact bagAntichainLe_of_monotone_lift π hanti hlift hB

/-- Finite pigeonhole principle: no map `Fin (w + 1) → Fin w` is injective. -/
theorem fin_pigeonhole : ∀ {w : Nat} (c : Fin (w + 1) → Fin w),
    ∃ i j : Fin (w + 1), i ≠ j ∧ c i = c j
  | 0, c => Fin.elim0 (c ⟨0, Nat.zero_lt_one⟩)
  | w + 1, c => by
    let lastIdx : Fin (w + 2) := ⟨w + 1, by omega⟩
    by_cases hex : ∃ i : Fin (w + 1), c ⟨i.val, by omega⟩ = c lastIdx
    · obtain ⟨i, hi⟩ := hex
      exact ⟨⟨i.val, by omega⟩, lastIdx, fun h => by
        have hv := congrArg Fin.val h
        dsimp [lastIdx] at hv
        omega, hi⟩
    · have hnot : ∀ i : Fin (w + 1), c ⟨i.val, by omega⟩ ≠ c lastIdx :=
        fun i hi => hex ⟨i, hi⟩
      let compress : Fin (w + 1) → Fin w := fun i =>
        let v := c ⟨i.val, by omega⟩
        if hlt : v.val < (c lastIdx).val then
          ⟨v.val, by omega⟩
        else
          ⟨v.val - 1, by
            have hne : v.val ≠ (c lastIdx).val := fun hv => hnot i (Fin.ext hv)
            have hv_lt := v.isLt
            omega⟩
      obtain ⟨i, j, hij, hcomp⟩ := fin_pigeonhole compress
      have hij_emb : (⟨i.val, by omega⟩ : Fin (w + 2)) ≠ ⟨j.val, by omega⟩ := by
        intro heq
        have hv : i.val = j.val := by simpa using congrArg Fin.val heq
        exact hij (Fin.ext hv)
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij_emb, ?_⟩
      have hci_ne : (c ⟨i.val, by omega⟩).val ≠ (c lastIdx).val :=
        fun hv => hnot i (Fin.ext hv)
      have hcj_ne : (c ⟨j.val, by omega⟩).val ≠ (c lastIdx).val :=
        fun hv => hnot j (Fin.ext hv)
      have hval := congrArg Fin.val hcomp
      dsimp only [compress] at hval
      by_cases h1 : (c ⟨i.val, by omega⟩).val < (c lastIdx).val <;>
        by_cases h2 : (c ⟨j.val, by omega⟩).val < (c lastIdx).val <;>
        simp only [dif_pos, dif_neg, h1, h2, not_false_eq_true] at hval <;>
        exact Fin.ext (by omega)

/-- **Dilworth Chain-Cover Upper Bound (`bagAntichainLe_of_chainCover`)**:
If `P ∩ B` is covered by `w` chains, then `BagAntichainLe P sub B w` holds. -/
theorem bagAntichainLe_of_chainCover {α : Type} {P : α → Prop} {sub : α → α → Prop}
    {B : α → Bool} {w : Nat}
    (C : Fin w → α → Prop)
    (hchain : ∀ (k : Fin w) (x y : α), C k x → C k y → sub x y ∨ sub y x)
    (hcov : ∀ x : α, P x → B x = true → ∃ k : Fin w, C k x) :
    BagAntichainLe P sub B w := by
  classical
  intro f hf
  let pick : Fin (w + 1) → Fin w := fun i => Classical.choose (hcov (f i) (hf i).1 (hf i).2)
  have hpick : ∀ i : Fin (w + 1), C (pick i) (f i) :=
    fun i => Classical.choose_spec (hcov (f i) (hf i).1 (hf i).2)
  obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole pick
  have hcj : C (pick i) (f j) := heq ▸ hpick j
  rcases hchain (pick i) (f i) (f j) (hpick i) hcj with h1 | h2
  · exact ⟨i, j, hij, h1⟩
  · exact ⟨j, i, hij.symm, h2⟩

/-- **Add-One-Chain Step Lemma (`bagAntichainLe_union_chain`)**:
If `B₀` has antichain width `≤ w` on `P` and `C` is a chain on `P`, then any bag `B` contained in
`B₀ ∪ C` has antichain width `≤ w + 1` on `P`. -/
theorem bagAntichainLe_union_chain {α : Type} {P : α → Prop} {sub : α → α → Prop}
    {B₀ B : α → Bool} {C : α → Prop} {w : Nat}
    (hB₀ : BagAntichainLe P sub B₀ w)
    (hC : ∀ x y : α, P x → P y → C x → C y → sub x y ∨ sub y x)
    (hun : ∀ x : α, P x → B x = true → B₀ x = true ∨ C x) :
    BagAntichainLe P sub B (w + 1) := by
  intro f hf
  by_cases htwo : ∃ i j : Fin (w + 2), i ≠ j ∧ C (f i) ∧ C (f j)
  · obtain ⟨i, j, hij, hci, hcj⟩ := htwo
    rcases hC (f i) (f j) (hf i).1 (hf j).1 hci hcj with h1 | h2
    · exact ⟨i, j, hij, h1⟩
    · exact ⟨j, i, hij.symm, h2⟩
  · by_cases hone : ∃ k₀ : Fin (w + 2), C (f k₀)
    · obtain ⟨k₀, hk₀⟩ := hone
      -- Every index `idx ≠ k₀` cannot satisfy `C (f idx)` (else `htwo`), so `B₀ (f idx) = true`.
      let skip : Fin (w + 1) → Fin (w + 2) := fun i =>
        if i.val < k₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hskip_ne : ∀ i : Fin (w + 1), skip i ≠ k₀ := by
        intro i heq
        have hv := congrArg Fin.val heq
        dsimp only [skip] at hv
        by_cases hlt : i.val < k₀.val
        · simp only [if_pos hlt] at hv; omega
        · simp only [if_neg hlt] at hv; omega
      have hskip_inj : ∀ i j : Fin (w + 1), skip i = skip j → i = j := by
        intro i j heq
        have hv := congrArg Fin.val heq
        dsimp only [skip] at hv
        by_cases h1 : i.val < k₀.val <;> by_cases h2 : j.val < k₀.val <;>
          simp only [if_pos, if_neg, h1, h2, not_false_eq_true] at hv <;>
          exact Fin.ext (by omega)
      have hB₀_skip : ∀ i : Fin (w + 1), P (f (skip i)) ∧ B₀ (f (skip i)) = true := by
        intro i
        have hp := (hf (skip i)).1
        rcases hun (f (skip i)) hp (hf (skip i)).2 with hb0 | hc
        · exact ⟨hp, hb0⟩
        · exact False.elim (htwo ⟨skip i, k₀, hskip_ne i, hc, hk₀⟩)
      obtain ⟨i, j, hij, hsub⟩ := hB₀ (fun i => f (skip i)) hB₀_skip
      exact ⟨skip i, skip j, fun h => hij (hskip_inj i j h), hsub⟩
    · -- No `k` satisfies `C (f k)`, so every `f k` lies in `B₀`.
      let emb : Fin (w + 1) → Fin (w + 2) := fun i => ⟨i.val, by omega⟩
      have hB₀_emb : ∀ i : Fin (w + 1), P (f (emb i)) ∧ B₀ (f (emb i)) = true := by
        intro i
        have hp := (hf (emb i)).1
        rcases hun (f (emb i)) hp (hf (emb i)).2 with hb0 | hc
        · exact ⟨hp, hb0⟩
        · exact False.elim (hone ⟨emb i, hc⟩)
      obtain ⟨i, j, hij, hsub⟩ := hB₀ (fun i => f (emb i)) hB₀_emb
      refine ⟨emb i, emb j, ?_, hsub⟩
      intro h
      have hv : i.val = j.val := by simpa [emb] using congrArg Fin.val h
      exact hij (Fin.ext hv)

/-! ### Poset and Matrix Antichain Bag-Width Definitions -/

/-- General antichain bag-width `≤ w` for a finite poset `(Fin q, le)`:
the undirected Hasse cover graph `posetCover le` admits a finite rooted bag-tree `t` in which every
vertex induces a rooted subtree, every cover edge shares a common bag, and every bag has antichain
size `≤ w` under `le`. -/
def PosetBagWidthLe {q : Nat} (le : Fin q → Fin q → Bool) (w : Nat) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m) (bag : Fin m → Fin q → Bool) (rootOf : Fin q → Fin m),
    (∀ v : Fin q, Root t (fun b => bag b v = true) (rootOf v)) ∧
    (∀ u v : Fin q, u ≠ v → posetCover le u v = true →
      ∃ b : Fin m, bag b u = true ∧ bag b v = true) ∧
    (∀ b : Fin m, BagAntichainLe (fun _ => True) (fun u v => le u v = true) (bag b) w)

/-- Intrinsic antichain bag-width `≤ w` for a binary matrix `A : Fin nR → Fin nC → Bool`:
the concept-intent lattice `IsIntentOf A` admits a finite rooted bag-tree `t` in which every
intent induces a rooted subtree, every intent Hasse cover edge shares a common bag, and every bag
has antichain size `≤ w` under `BoolSub`. -/
def MatrixBagWidthLe {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (w : Nat) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m)
    (bag : Fin m → (Fin nC → Bool) → Bool)
    (rootOf : (Fin nC → Bool) → Fin m),
    (∀ x : Fin nC → Bool, IsIntentOf A x → Root t (fun b => bag b x = true) (rootOf x)) ∧
    (∀ x y : Fin nC → Bool, IsIntentCover A x y → ∃ b : Fin m, bag b x = true ∧ bag b y = true) ∧
    (∀ b : Fin m, BagAntichainLe (IsIntentOf A) BoolSub (bag b) w)

/-- At `w = 1` on any poset `(Fin q, le)`, `PosetBagWidthLe le 1` coincides with
`HasTreeBagDecomp (posetCover le) (posetComp le)`. -/
theorem posetBagWidthLe_one_iff {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le) :
    PosetBagWidthLe le 1 ↔ HasTreeBagDecomp (posetCover le) (posetComp le) := by
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩
    refine ⟨m, t, bag, rootOf, hroot, hcov, fun b u v huv hbu hbv => ?_⟩
    have h1 := (bagAntichainLe_one_iff (fun _ => True) (fun x y => le x y = true) (bag b)).mp
      (hanti b) u v trivial trivial hbu hbv
    dsimp only [posetComp, posetLt]
    rw [Bool.or_eq_true_iff]
    rcases h1 with hle | hge
    · exact .inl (Bool.and_eq_true_iff.mpr ⟨hle, decide_eq_true huv⟩)
    · exact .inr (Bool.and_eq_true_iff.mpr ⟨hge, decide_eq_true huv.symm⟩)
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hcliq⟩
    refine ⟨m, t, bag, rootOf, hroot, hcov, fun b => ?_⟩
    apply (bagAntichainLe_one_iff (fun _ => True) (fun x y => le x y = true) (bag b)).mpr
    intro u v _ _ hbu hbv
    by_cases huv : u = v
    · subst huv
      exact .inl (hp.refl u)
    · have hc := hcliq b u v huv hbu hbv
      dsimp only [posetComp, posetLt] at hc
      rcases Bool.or_eq_true_iff.mp hc with h1 | h2
      · exact .inl (Bool.and_eq_true_iff.mp h1).1
      · exact .inr (Bool.and_eq_true_iff.mp h2).1

/-- Width monotonicity for `PosetBagWidthLe`. -/
theorem posetBagWidthLe_mono {q : Nat} {le : Fin q → Fin q → Bool} {w₁ w₂ : Nat}
    (hw : w₁ ≤ w₂) (h : PosetBagWidthLe le w₁) : PosetBagWidthLe le w₂ := by
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩ := h
  exact ⟨m, t, bag, rootOf, hroot, hcov, fun b => bagAntichainLe_mono_width hw (hanti b)⟩

/-- Width monotonicity for `MatrixBagWidthLe`. -/
theorem matrixBagWidthLe_mono {nR nC : Nat} {A : Fin nR → Fin nC → Bool} {w₁ w₂ : Nat}
    (hw : w₁ ≤ w₂) (h : MatrixBagWidthLe A w₁) : MatrixBagWidthLe A w₂ := by
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩ := h
  exact ⟨m, t, bag, rootOf, hroot, hcov, fun b => bagAntichainLe_mono_width hw (hanti b)⟩

/-- At `w = 1`, `MatrixBagWidthLe A 1` coincides identically with `MatrixChainBags A`. -/
theorem matrixBagWidthLe_one_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    MatrixBagWidthLe A 1 ↔ MatrixChainBags A := by
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩
    refine ⟨m, t, bag, rootOf, hroot, hcov, fun b x y hx hy hbx hby => ?_⟩
    exact (bagAntichainLe_one_iff (IsIntentOf A) BoolSub (bag b)).mp (hanti b) x y hx hy hbx hby
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hchain⟩
    refine ⟨m, t, bag, rootOf, hroot, hcov, fun b => ?_⟩
    exact (bagAntichainLe_one_iff (IsIntentOf A) BoolSub (bag b)).mpr (hchain b)

theorem allOnes_isIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    IsIntentOf A (fun _ => true) :=
  ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩

/-- Equivalence between `MatrixBagWidthLe A w` and `PosetBagWidthLe (intentPosetLe A) w`. -/
theorem matrixBagWidthLe_iff_posetBagWidthLe_intentPoset {nR nC : Nat}
    (A : Fin nR → Fin nC → Bool) (w : Nat) :
    MatrixBagWidthLe A w ↔ PosetBagWidthLe (intentPosetLe A) w := by
  classical
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩
    refine ⟨m, t, fun b u => bag b (intentAt A u), fun u => rootOf (intentAt A u), ?_, ?_, ?_⟩
    · intro u
      exact hroot (intentAt A u) (intentAt_isIntentOf A u)
    · intro u v _ huv
      dsimp only [posetCover] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · exact hcov (intentAt A u) (intentAt A v) ((posetDirCover_intentPoset_iff A u v).mp h1)
      · obtain ⟨b, hbv, hbu⟩ := hcov (intentAt A v) (intentAt A u)
          ((posetDirCover_intentPoset_iff A v u).mp h2)
        exact ⟨b, hbu, hbv⟩
    · intro b
      apply bagAntichainLe_of_monotone_lift
        (P := IsIntentOf A) (Q := fun _ : IntentIdx A => True)
        (sub₁ := BoolSub) (sub₂ := fun u v => intentPosetLe A u v = true)
        (B := fun x => decide (∃ u : IntentIdx A, intentAt A u = x) && bag b x)
        (B' := fun u => bag b (intentAt A u))
        (π := fun x =>
          if h : ∃ u : IntentIdx A, intentAt A u = x then Classical.choose h
          else ⟨0, List.length_pos_of_mem ((mem_intentList_iff A _).mpr (allOnes_isIntentOf A))⟩)
      · intro x y hx hy hxy
        have hux : ∃ u : IntentIdx A, intentAt A u = x := exists_intentIdx_of_isIntentOf A hx
        have huy : ∃ u : IntentIdx A, intentAt A u = y := exists_intentIdx_of_isIntentOf A hy
        simp only [dif_pos hux, dif_pos huy]
        rw [intentPosetLe_iff, Classical.choose_spec hux, Classical.choose_spec huy]
        exact hxy
      · intro u _ hbu
        refine ⟨intentAt A u, intentAt_isIntentOf A u, ?_, ?_⟩
        · simp [hbu]
        · have hu : ∃ v : IntentIdx A, intentAt A v = intentAt A u := ⟨u, rfl⟩
          simp only [dif_pos hu]
          exact intentAt_inj A (Classical.choose_spec hu)
      · refine bagAntichainLe_mono_bag ?_ (hanti b)
        intro x _ hbx
        exact (Bool.and_eq_true_iff.mp hbx).2
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩
    let toIdx : (Fin nC → Bool) → IntentIdx A := fun x =>
      if hx : IsIntentOf A x then Classical.choose (exists_intentIdx_of_isIntentOf A hx)
      else ⟨0, List.length_pos_of_mem ((mem_intentList_iff A _).mpr (allOnes_isIntentOf A))⟩
    have htoIdx_spec : ∀ {x} (hx : IsIntentOf A x), intentAt A (toIdx x) = x := by
      intro x hx
      dsimp only [toIdx]
      rw [dif_pos hx]
      exact Classical.choose_spec (exists_intentIdx_of_isIntentOf A hx)
    refine ⟨m, t, fun b x => decide (IsIntentOf A x) && bag b (toIdx x),
      fun x => rootOf (toIdx x), ?_, ?_, ?_⟩
    · intro x hx
      have hpred : (fun b => (decide (IsIntentOf A x) && bag b (toIdx x)) = true) =
          (fun b => bag b (toIdx x) = true) := by
        funext b
        simp [hx]
      rw [hpred]
      exact hroot (toIdx x)
    · intro x y hxy
      have hx : IsIntentOf A x := hxy.1
      have hy : IsIntentOf A y := hxy.2.1
      have hdir : posetDirCover (intentPosetLe A) (toIdx x) (toIdx y) = true := by
        rw [posetDirCover_intentPoset_iff, htoIdx_spec hx, htoIdx_spec hy]
        exact hxy
      have hne : toIdx x ≠ toIdx y := by
        intro heq
        have hxy_eq : x = y := by
          rw [← htoIdx_spec hx, ← htoIdx_spec hy, heq]
        exact hxy.2.2.1.2 hxy_eq
      have hpcov : posetCover (intentPosetLe A) (toIdx x) (toIdx y) = true := by
        dsimp only [posetCover]
        exact Bool.or_eq_true_iff.mpr (.inl hdir)
      obtain ⟨b, hbx, hby⟩ := hcov (toIdx x) (toIdx y) hne hpcov
      exact ⟨b, by simp [hx, hbx], by simp [hy, hby]⟩
    · intro b
      apply bagAntichainLe_of_monotone_lift
        (P := fun _ : IntentIdx A => True) (Q := IsIntentOf A)
        (sub₁ := fun u v => intentPosetLe A u v = true) (sub₂ := BoolSub)
        (B := bag b) (B' := fun x => decide (IsIntentOf A x) && bag b (toIdx x))
        (π := intentAt A)
      · intro u v _ _ huv
        exact (intentPosetLe_iff A u v).mp huv
      · intro x hx hbx
        have hbu : bag b (toIdx x) = true := (Bool.and_eq_true_iff.mp hbx).2
        exact ⟨toIdx x, trivial, hbu, htoIdx_spec hx⟩
      · exact hanti b

/-- **FCA Galois Transpose Invariance (`matrixBagWidthLe_transpose_iff`)**:
For every binary matrix `A` and every width `w : Nat`, `A` and `transposeMatrix A` have identical
antichain bag-width because `extentOf A` is an antitone bijection between `IsIntentOf A` and
`IsIntentOf (transposeMatrix A)` that reverses Hasse covers and preserves antichains. -/
theorem matrixBagWidthLe_transpose_imp {nR nC : Nat} {A : Fin nR → Fin nC → Bool} {w : Nat}
    (h : MatrixBagWidthLe A w) : MatrixBagWidthLe (transposeMatrix A) w := by
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩ := h
  let AT := transposeMatrix A
  refine ⟨m, t, fun b E => bag b (extentOf AT E), fun E => rootOf (extentOf AT E), ?_, ?_, ?_⟩
  · intro E _
    exact hroot (extentOf AT E) (isIntentOf_transpose_extent AT E)
  · intro E₁ E₂ hcovT
    have hcovA : IsIntentCover A (extentOf AT E₂) (extentOf AT E₁) :=
      isIntentCover_transpose_extent A hcovT
    obtain ⟨b, hb2, hb1⟩ := hcov (extentOf AT E₂) (extentOf AT E₁) hcovA
    exact ⟨b, hb1, hb2⟩
  · intro b
    apply bagAntichainLe_of_antitone_lift
      (P := IsIntentOf A) (Q := IsIntentOf AT)
      (sub₁ := BoolSub) (sub₂ := BoolSub)
      (B := bag b) (B' := fun E => bag b (extentOf AT E))
      (π := extentOf A)
    · intro x y _ _ hxy
      exact extentOf_antitone A hxy
    · intro E hE hbE
      refine ⟨extentOf AT E, isIntentOf_transpose_extent AT E, hbE, ?_⟩
      exact extentOf_transpose_extent AT hE
    · exact hanti b

theorem matrixBagWidthLe_transpose_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (w : Nat) :
    MatrixBagWidthLe A w ↔ MatrixBagWidthLe (transposeMatrix A) w := by
  constructor
  · exact matrixBagWidthLe_transpose_imp
  · intro h
    have h2 := matrixBagWidthLe_transpose_imp h
    have hAT : transposeMatrix (transposeMatrix A) = A := by
      funext i j; rfl
    rwa [hAT] at h2

/-! ### Mirsky Height–Bag-Cardinality Bridge (`poset_mirsky_bagCard_le_mul`) -/

/-- A non-empty strict chain `L = [x₀, x₁, ..., x_{k-1}]` inside `B` ordered by `posetLt le`. -/
def IsStrictChainList {q : Nat} (le : Fin q → Fin q → Bool) (B : Fin q → Bool) :
    List (Fin q) → Prop
  | [] => True
  | [x] => B x = true
  | x :: y :: rest => B x = true ∧ posetLt le x y = true ∧ IsStrictChainList le B (y :: rest)

private theorem isStrictChainList_mem_bag {q : Nat} {le : Fin q → Fin q → Bool}
    {B : Fin q → Bool} :
    ∀ {L : List (Fin q)}, IsStrictChainList le B L → ∀ x ∈ L, B x = true
  | [], _, _, hx => nomatch hx
  | [a], ha, x, hx => by
    simp only [List.mem_singleton] at hx
    exact hx ▸ ha
  | a :: b :: rest, ⟨ha, _, hrest⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact isStrictChainList_mem_bag hrest x hx'

private theorem posetLt_irrefl_local {q : Nat} {le : Fin q → Fin q → Bool} (u : Fin q) :
    posetLt le u u = false := by
  simp [posetLt]

private theorem posetLt_trans_local {q : Nat} {le : Fin q → Fin q → Bool} (hp : IsPoset le)
    {u v w : Fin q} (huv : posetLt le u v = true) (hvw : posetLt le v w = true) :
    posetLt le u w = true := by
  dsimp only [posetLt] at huv hvw ⊢
  obtain ⟨h1, hne1⟩ := Bool.and_eq_true_iff.mp huv
  obtain ⟨h2, _⟩ := Bool.and_eq_true_iff.mp hvw
  rw [Bool.and_eq_true_iff]
  refine ⟨hp.trans u v w h1 h2, decide_eq_true ?_⟩
  intro huw
  subst huw
  have heq : u = v := hp.antisymm u v h1 h2
  exact of_decide_eq_true hne1 heq

/-- Number of elements strictly below `x` in `(Fin q, le)`. Strictly increases along `posetLt`. -/
def strictBelowCount {q : Nat} (le : Fin q → Fin q → Bool) (x : Fin q) : Nat :=
  ((finList q).filter (fun z => posetLt le z x)).length

private theorem filter_length_lt_of_sub_strict {α : Type} :
    ∀ {L : List α} (_hnd : L.Nodup) {P Q : α → Bool} {a : α},
      a ∈ L → P a = false → Q a = true →
      (∀ z, P z = true → Q z = true) →
      (L.filter P).length < (L.filter Q).length
  | [], _, _, _, _, ha_mem, _, _, _ => nomatch ha_mem
  | x :: xs, hnd, P, Q, a, ha_mem, haP, haQ, hsub => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha_mem with rfl | hmem_xs
    · simp only [List.filter_cons, haP, haQ, List.length_cons]
      have hle : (xs.filter P).length ≤ (xs.filter Q).length := by
        clear hnd ha_mem haP haQ
        induction xs with
        | nil => simp
        | cons y ys ih =>
          simp only [List.filter_cons]
          by_cases hPy : P y = true
          · simp [hPy, hsub y hPy]; omega
          · by_cases hQy : Q y = true <;> simp [hPy, hQy] <;> omega
      exact Nat.lt_succ_of_le hle
    · have ih := filter_length_lt_of_sub_strict hnd.2 hmem_xs haP haQ hsub
      simp only [List.filter_cons]
      by_cases hPx : P x = true
      · simp [hPx, hsub x hPx]; omega
      · by_cases hQx : Q x = true <;> simp [hPx, hQx] <;> omega

private theorem finList_nodup : ∀ n : Nat, (finList n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    simp only [finList, List.nodup_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, _, ha⟩
      exact Fin.succ_ne_zero a ha
    · exact List.Pairwise.map Fin.succ (fun {a b} hne heq => hne (Fin.succ_inj.mp heq)) (finList_nodup n)

private theorem strictBelowCount_lt_of_posetLt {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {x y : Fin q} (hxy : posetLt le x y = true) :
    strictBelowCount le x < strictBelowCount le y := by
  exact filter_length_lt_of_sub_strict (finList_nodup q) (mem_finList x)
    (posetLt_irrefl_local x) hxy (fun z hzx => posetLt_trans_local hp hzx hxy)

/-- Maximum length of a strict chain in `B` ending at `x` (when `B x = true`, at least `1`),
computed with explicit fuel `fuel ≥ strictBelowCount le x`. -/
def chainRankAux {q : Nat} (le : Fin q → Fin q → Bool) (B : Fin q → Bool) :
    Nat → Fin q → Nat
  | 0, _ => 1
  | fuel + 1, x =>
    let preds := (finList q).filter (fun z => B z && posetLt le z x)
    1 + preds.foldl (fun acc z => max acc (chainRankAux le B fuel z)) 0

/-- Canonical strict-chain rank of `x` in `B`. -/
def chainRank {q : Nat} (le : Fin q → Fin q → Bool) (B : Fin q → Bool) (x : Fin q) : Nat :=
  chainRankAux le B (strictBelowCount le x) x

private theorem foldl_max_ge_init {α : Type} :
    ∀ (L : List α) (f : α → Nat) (init : Nat),
      init ≤ L.foldl (fun acc z => max acc (f z)) init
  | [], _, init => Nat.le_refl init
  | x :: xs, f, init =>
    Nat.le_trans (Nat.le_max_left init (f x)) (foldl_max_ge_init xs f (max init (f x)))

private theorem foldl_max_ge_mem {α : Type} :
    ∀ {L : List α} {f : α → Nat} {z : α} (init : Nat),
      z ∈ L → f z ≤ L.foldl (fun acc w => max acc (f w)) init
  | [], _, _, _, hz => nomatch hz
  | x :: xs, f, z, init, hz => by
    rcases List.mem_cons.mp hz with heq | hxs
    · subst heq
      exact Nat.le_trans (Nat.le_max_right init (f z)) (foldl_max_ge_init xs f (max init (f z)))
    · exact foldl_max_ge_mem (max init (f x)) hxs

private theorem foldl_max_witness {α : Type} :
    ∀ (L : List α) (f : α → Nat) (init : Nat),
      L.foldl (fun acc z => max acc (f z)) init = init ∨
      ∃ z ∈ L, L.foldl (fun acc w => max acc (f w)) init = f z
  | [], _, init => .inl rfl
  | x :: xs, f, init => by
    rcases foldl_max_witness xs f (max init (f x)) with heq | ⟨z, hz, heq⟩
    · by_cases hle : init ≤ f x
      · right
        refine ⟨x, List.mem_cons_self, ?_⟩
        simp only [List.foldl_cons]
        rw [heq]
        omega
      · left
        simp only [List.foldl_cons]
        rw [heq]
        omega
    · right
      exact ⟨z, List.mem_cons_of_mem x hz, heq⟩

/-- Fuel invariance of `chainRankAux`: any `fuel ≥ strictBelowCount le x` computes the same rank. -/
private theorem chainRankAux_eq_of_ge {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) (B : Fin q → Bool) :
    ∀ (fuel₁ fuel₂ : Nat) (x : Fin q),
      strictBelowCount le x ≤ fuel₁ →
      strictBelowCount le x ≤ fuel₂ →
      chainRankAux le B fuel₁ x = chainRankAux le B fuel₂ x
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, x, h1, _ => by
    dsimp only [chainRankAux]
    have hnil : (finList q).filter (fun z => B z && posetLt le z x) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      have hlt : posetLt le z x = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hz).2).2
      have hpos : 0 < strictBelowCount le x := by
        dsimp only [strictBelowCount]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_finList z, hlt⟩)
      omega
    rw [hnil]
    rfl
  | fuel₁ + 1, 0, x, _, h2 =>
    (chainRankAux_eq_of_ge hp B 0 (fuel₁ + 1) x h2 (by omega)).symm
  | fuel₁ + 1, fuel₂ + 1, x, h1, h2 => by
    dsimp only [chainRankAux]
    congr 1
    let preds := (finList q).filter (fun z => B z && posetLt le z x)
    have hfg : ∀ z ∈ preds, chainRankAux le B fuel₁ z = chainRankAux le B fuel₂ z := by
      intro z hz
      have hlt : posetLt le z x = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hz).2).2
      have hcnt : strictBelowCount le z < strictBelowCount le x :=
        strictBelowCount_lt_of_posetLt hp hlt
      exact chainRankAux_eq_of_ge hp B fuel₁ fuel₂ z (by omega) (by omega)
    suffices ∀ (L : List (Fin q)) (init : Nat),
        (∀ z ∈ L, chainRankAux le B fuel₁ z = chainRankAux le B fuel₂ z) →
        L.foldl (fun acc z => max acc (chainRankAux le B fuel₁ z)) init =
        L.foldl (fun acc z => max acc (chainRankAux le B fuel₂ z)) init from
      this preds 0 hfg
    intro L init hL
    induction L generalizing init with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldl_cons, hL a List.mem_cons_self]
      exact ih _ (fun z hz => hL z (List.mem_cons_of_mem a hz))

/-- Strict monotonicity of `chainRank` along `posetLt` inside `B`:
if `B x = true` and `posetLt le x y = true`, then `chainRank le B x < chainRank le B y`. -/
theorem chainRank_lt_of_posetLt {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {B : Fin q → Bool} {x y : Fin q}
    (hBx : B x = true) (hxy : posetLt le x y = true) :
    chainRank le B x < chainRank le B y := by
  have hcnt : strictBelowCount le x < strictBelowCount le y :=
    strictBelowCount_lt_of_posetLt hp hxy
  have hy_eq : chainRank le B y = chainRankAux le B (strictBelowCount le y + 1) y :=
    chainRankAux_eq_of_ge hp B _ _ y (Nat.le_refl _) (by omega)
  rw [hy_eq]
  let preds := (finList q).filter (fun z => B z && posetLt le z y)
  have hgoal_eq : chainRankAux le B (strictBelowCount le y + 1) y =
      1 + preds.foldl (fun acc w => max acc (chainRankAux le B (strictBelowCount le y) w)) 0 := rfl
  rw [hgoal_eq]
  have hx_mem : x ∈ preds :=
    List.mem_filter.mpr ⟨mem_finList x, Bool.and_eq_true_iff.mpr ⟨hBx, hxy⟩⟩
  have hx_eq : chainRankAux le B (strictBelowCount le y) x = chainRank le B x :=
    chainRankAux_eq_of_ge hp B _ _ x (by omega) (Nat.le_refl _)
  have hge := foldl_max_ge_mem (f := chainRankAux le B (strictBelowCount le y)) 0 hx_mem
  omega

/-- Every `x` with `B x = true` witnesses a strict chain in `B` of length `chainRank le B x`. -/
theorem exists_strictChain_of_chainRank {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) (B : Fin q → Bool) :
    ∀ (x : Fin q), B x = true →
      ∃ L : List (Fin q),
        IsStrictChainList le B (L ++ [x]) ∧ (L ++ [x]).length = chainRank le B x := by
  suffices ∀ (fuel : Nat) (x : Fin q),
      strictBelowCount le x ≤ fuel → B x = true →
      ∃ L : List (Fin q),
        IsStrictChainList le B (L ++ [x]) ∧ (L ++ [x]).length = chainRank le B x by
    intro x hBx
    exact this (strictBelowCount le x) x (Nat.le_refl _) hBx
  intro fuel
  induction fuel with
  | zero =>
    intro x h0 hBx
    refine ⟨[], hBx, ?_⟩
    have heq := chainRankAux_eq_of_ge hp B (strictBelowCount le x) 0 x (Nat.le_refl _)
      (by omega)
    dsimp only [chainRank]
    rw [heq]
    rfl
  | succ fuel ih =>
    intro x hfuel hBx
    have heq : chainRank le B x = chainRankAux le B (fuel + 1) x :=
      chainRankAux_eq_of_ge hp B _ _ x (Nat.le_refl _) hfuel
    let preds := (finList q).filter (fun z => B z && posetLt le z x)
    rcases foldl_max_witness preds (chainRankAux le B fuel) 0 with hzero | ⟨z, hz, hmax⟩
    · refine ⟨[], hBx, ?_⟩
      rw [heq]
      dsimp only [chainRankAux]
      change 1 = 1 + preds.foldl (fun acc z => max acc (chainRankAux le B fuel z)) 0
      rw [hzero]
    · have hz_prop := Bool.and_eq_true_iff.mp (List.mem_filter.mp hz).2
      have hBz : B z = true := hz_prop.1
      have hzx : posetLt le z x = true := hz_prop.2
      have hcnt : strictBelowCount le z < strictBelowCount le x :=
        strictBelowCount_lt_of_posetLt hp hzx
      obtain ⟨Lz, hchain_z, hlen_z⟩ := ih z (by omega) hBz
      refine ⟨Lz ++ [z], ?_, ?_⟩
      · rw [List.append_assoc]
        clear hlen_z hmax heq ih
        induction Lz with
        | nil => exact ⟨hBz, hzx, hBx⟩
        | cons a as ihL =>
          cases as with
          | nil =>
            dsimp only [List.cons_append, List.nil_append, IsStrictChainList] at hchain_z ⊢
            exact ⟨hchain_z.1, hchain_z.2.1, hBz, hzx, hBx⟩
          | cons b bs =>
            dsimp only [List.cons_append, IsStrictChainList] at hchain_z ⊢
            exact ⟨hchain_z.1, hchain_z.2.1, ihL hchain_z.2.2⟩
      · have hz_eq : chainRankAux le B fuel z = chainRank le B z :=
          chainRankAux_eq_of_ge hp B fuel (strictBelowCount le z) z (by omega) (Nat.le_refl _)
        have hlen_step : (Lz ++ [z] ++ [x]).length = (Lz ++ [z]).length + 1 := by simp
        rw [hlen_step, hlen_z, heq]
        dsimp only [chainRankAux]
        change chainRank le B z + 1 =
          1 + preds.foldl (fun acc w => max acc (chainRankAux le B fuel w)) 0
        rw [hmax, hz_eq]
        omega

private theorem filter_length_le_sum_ranks {α : Type} (L : List α) (B : α → Bool)
    (rank : α → Nat) :
    ∀ (h : Nat),
      (∀ x ∈ L, B x = true → 1 ≤ rank x ∧ rank x ≤ h) →
      ∀ w : Nat,
        (∀ r : Nat, 1 ≤ r → r ≤ h →
          (L.filter (fun x => B x && decide (rank x = r))).length ≤ w) →
        (L.filter B).length ≤ h * w
  | 0, hrange, w, _ => by
    have hnil : L.filter B = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨hmem, hBx⟩ := List.mem_filter.mp hx
      have := hrange x hmem hBx
      omega
    simp [hnil]
  | h + 1, hrange, w, hfiber => by
    -- Split `B` into `B' := B && decide (rank x ≤ h)` and `B_top := B && decide (rank x = h + 1)`.
    let B' : α → Bool := fun x => B x && decide (rank x ≤ h)
    let Btop : α → Bool := fun x => B x && decide (rank x = h + 1)
    have hsplit : ∀ M : List α,
        (∀ x ∈ M, B x = true → rank x ≤ h + 1) →
        (M.filter B).length ≤ (M.filter B').length + (M.filter Btop).length := by
      intro M hM
      induction M with
      | nil => simp
      | cons a as ih =>
        have ih' := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
        simp only [List.filter_cons]
        by_cases hBa : B a = true
        · have hra : rank a ≤ h + 1 := hM a List.mem_cons_self hBa
          by_cases hle : rank a ≤ h
          · have hb' : B' a = true := by simp [B', hBa, hle]
            simp only [hBa, hb', ↓reduceIte, List.length_cons]
            by_cases hbtop : Btop a = true <;> simp [hbtop] <;> omega
          · have heq : rank a = h + 1 := by omega
            have hbtop : Btop a = true := by simp [Btop, hBa, heq]
            simp only [hBa, hbtop, ↓reduceIte, List.length_cons]
            by_cases hb' : B' a = true <;> simp [hb'] <;> omega
        · have hb' : B' a = false := by simp [B', hBa]
          have hbtop : Btop a = false := by simp [Btop, hBa]
          simp [hBa, hb', hbtop, ih']
    have hB'_le : (L.filter B').length ≤ h * w := by
      apply filter_length_le_sum_ranks L B' rank h
      · intro x hx hB'x
        obtain ⟨hBx, hle_b⟩ := Bool.and_eq_true_iff.mp hB'x
        exact ⟨(hrange x hx hBx).1, of_decide_eq_true hle_b⟩
      · intro r hr1 hrh
        have heq_pred : (fun x => B' x && decide (rank x = r)) =
            (fun x => B x && decide (rank x = r)) := by
          funext x
          dsimp only [B']
          by_cases hBx : B x = true
          · by_cases hrx : rank x = r
            · simp [hBx, hrx, hrh]
            · simp [hBx, hrx]
          · simp [hBx]
        rw [heq_pred]
        exact hfiber r hr1 (by omega)
    have htop_le : (L.filter Btop).length ≤ w := hfiber (h + 1) (by omega) (Nat.le_refl _)
    have htot := hsplit L (fun x hx hBx => (hrange x hx hBx).2)
    have hmul : (h + 1) * w = h * w + w := Nat.succ_mul h w
    omega

/-- **Mirsky Height–Bag-Cardinality Bridge (`poset_mirsky_bagCard_le_mul`)**:
In any finite poset `(Fin q, le)`, if every strict chain inside `B` has length at most `h` and `B`
has antichain size at most `w` (`BagAntichainLe`), then `B` contains at most `h * w` elements!
Consequently, any bag-tree decomposition of `(Fin q, le)` of antichain width `w` is an ordinary
tree decomposition of the cover graph of treewidth at most `h * w - 1`. -/
theorem poset_mirsky_bagCard_le_mul {q : Nat} {le : Fin q → Fin q → Bool}
    (hp : IsPoset le) {B : Fin q → Bool} {h w : Nat}
    (hheight : ∀ C : List (Fin q), IsStrictChainList le B C → C.length ≤ h)
    (hanti : BagAntichainLe (fun _ : Fin q => True) (fun u v => le u v = true) B w) :
    ((finList q).filter B).length ≤ h * w := by
  have hlist := (bagAntichainLe_iff_antichainList_le (fun u _ => hp.refl u) B w).mp hanti
  apply filter_length_le_sum_ranks (finList q) B (chainRank le B) h
  · intro x _ hBx
    obtain ⟨Lx, hchain, hlen⟩ := exists_strictChain_of_chainRank hp B x hBx
    have hge1 : 1 ≤ chainRank le B x := by
      rw [← hlen]
      simp
    have hleh : chainRank le B x ≤ h := by
      rw [← hlen]
      exact hheight (Lx ++ [x]) hchain
    exact ⟨hge1, hleh⟩
  · intro r _ _
    let fiber := (finList q).filter (fun x => B x && decide (chainRank le B x = r))
    apply hlist fiber
    refine ⟨List.Pairwise.filter _ (finList_nodup q), ?_, ?_⟩
    · intro x hx
      exact ⟨trivial, (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).1⟩
    · intro x hx y hy hxy hle_xy
      have hfx := Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
      have hfy := Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2
      have hrx : chainRank le B x = r := of_decide_eq_true hfx.2
      have hry : chainRank le B y = r := of_decide_eq_true hfy.2
      have hlt_xy : posetLt le x y = true := by
        dsimp only [posetLt]
        exact Bool.and_eq_true_iff.mpr ⟨hle_xy, decide_eq_true hxy⟩
      have hrank_lt := chainRank_lt_of_posetLt hp hfx.1 hlt_xy
      omega

end BagWidthFoundations

/-! ## Section 2: General Submatrix Heredity (`Lemma 2` of `chain-bags.tex`)

We prove the full submatrix monotonicity theorem (`submatrix_matrixBagWidthLe`, Lemma 2 of
`chain-bags.tex`) for EVERY width `w : Nat`:
1. **Row-Subfamily Monotonicity (`rowSubfamily_matrixBagWidthLe`)**:
   Whenever every row of `B : Fin mR → Fin nC → Bool` appears among the rows of `A`, every intent
   of `B` is already an intent of `A`, and the Galois closure `π := intentClosure B` is monotone,
   extensive (`BoolSub x (π x)`), and idempotent on `IsIntentOf A` onto `IsIntentOf B`.
   Given a width-`w` bag-tree `(t, bag)` for `A`, define the projected bags on `B`:
     `bag' b y := (intentList A).any (fun x => decide (intentClosure B x = y) && bag b x)`.
   - **Connected Subtree Property**: For any `IsIntentOf B y` and any `x ∈ IsIntentOf A` with
     `intentClosure B x = y`, extensiveness gives `BoolSub x y`, so `exists_cover_walk` produces
     an `A`-cover path `x = z₀ ≺_A z₁ ≺_A ⋯ ≺_A z_k = y`. Monotonicity of `intentClosure B`
     forces `intentClosure B z_r = y` along the entire cover walk! Hence the union of `T_{z_r}` is
     a rooted `t`-subtree containing both `T_x` and `rootOf y`, and uniting across all `x` in the
     fiber `π⁻¹(y)` yields a rooted `t`-subtree rooted at the minimum-depth `rootOf x` in `π⁻¹(y)`.
   - **Cover Edge Preservation**: Any `B`-cover `y₁ ≺_B y₂` has `BoolStrictSub y₁ y₂` inside
     `IsIntentOf A`; taking the first step `y₁ ≺_A z₁` along an `A`-cover walk from `y₁` to `y₂`,
     `z₁` strictly exceeds `y₁`, so `BoolSub y₂ (intentClosure B z₁)` and monotonicity gives
     `intentClosure B z₁ = y₂`! Thus any `A`-bag containing `{y₁, z₁}` places `{y₁, y₂}` in `bag'`.
   - **Width Preservation**: Every `y ∈ bag' b` lifts to some `x ∈ bag b` with `intentClosure B x = y`;
     monotonicity of `intentClosure B` transfers `BagAntichainLe _ _ (bag b) w` directly via
     `bagAntichainLe_of_monotone_lift`!
2. **Full Submatrix Heredity (`submatrix_matrixBagWidthLe`)**:
   Combining `rowSubfamily_matrixBagWidthLe` with `matrixBagWidthLe_transpose_iff` proves that
   for ANY row/column extraction `B i j = A (rMap i) (cMap j)` (even with repeated rows/columns!),
   `MatrixBagWidthLe A w → MatrixBagWidthLe B w`, and in particular `MatrixChainBags A → MatrixChainBags B`. -/

section SubmatrixHeredity

/-- Union of two intersecting rooted `t`-subtrees is a rooted `t`-subtree (rooted at whichever of
the two roots has smaller depth). -/
theorem root_or_of_inter {m : Nat} {t : FinRootedTree m} {P Q : Fin m → Prop} {a b : Fin m}
    (hP : Root t P a) (hQ : Root t Q b) (hinter : ∃ x : Fin m, P x ∧ Q x) :
    ∃ r : Fin m, (r = a ∨ r = b) ∧ Root t (fun v => P v ∨ Q v) r := by
  by_cases hle : t.depth a ≤ t.depth b
  · obtain ⟨hab, hPb⟩ := enter hP hQ hinter hle
    refine ⟨a, .inl rfl, .inl hP.mem, ?_, ?_⟩
    · intro x hx
      rcases hx with hPx | hQx
      · exact hP.above hPx
      · exact anc_trans t hab (hQ.above hQx)
    · intro x u hx hau hux
      rcases hx with hPx | hQx
      · exact .inl (hP.path hPx hau hux)
      · by_cases hdu : t.depth u ≤ t.depth b
        · have hub : anc t u b := anc_along t hux (hQ.above hQx) hdu
          exact .inl (hP.path hPb hau hub)
        · have hbu : anc t b u := anc_along t (hQ.above hQx) hux (by omega)
          exact .inr (hQ.path hQx hbu hux)
  · have hle' : t.depth b ≤ t.depth a := by omega
    have hinter' : ∃ x : Fin m, Q x ∧ P x := by
      obtain ⟨x, hxP, hxQ⟩ := hinter
      exact ⟨x, hxQ, hxP⟩
    obtain ⟨hba, hQa⟩ := enter hQ hP hinter' hle'
    refine ⟨b, .inr rfl, .inr hQ.mem, ?_, ?_⟩
    · intro x hx
      rcases hx with hPx | hQx
      · exact anc_trans t hba (hP.above hPx)
      · exact hQ.above hQx
    · intro x u hx hbu hux
      rcases hx with hPx | hQx
      · by_cases hdu : t.depth u ≤ t.depth a
        · have hua : anc t u a := anc_along t hux (hP.above hPx) hdu
          exact .inr (hQ.path hQa hbu hua)
        · have hau : anc t a u := anc_along t (hP.above hPx) hux (by omega)
          exact .inl (hP.path hPx hau hux)
      · exact .inr (hQ.path hQx hbu hux)

/-- Union of rooted `t`-subtrees along an `IsDWalk` where consecutive vertices share a bag. -/
private theorem root_along_dwalk {α : Type} {m : Nat} {t : FinRootedTree m}
    (D : α → α → Bool)
    (subP : α → Fin m → Prop) (rootOf : α → Fin m)
    (hroot : ∀ z : α, Root t (subP z) (rootOf z))
    (hstep : ∀ u v : α, D u v = true → ∃ b, subP u b ∧ subP v b) :
    ∀ {W : List α} {u y : α},
      IsDWalk D u W y →
      ∃ r : Fin m, Root t (fun v => subP u v ∨ subP y v ∨ ∃ z ∈ W, subP z v) r
  | [], u, y, hD => by
    obtain ⟨r, _, hr⟩ := root_or_of_inter (hroot u) (hroot y) (hstep u y hD)
    refine ⟨r, ?_⟩
    have hpred : (fun v => subP u v ∨ subP y v ∨ ∃ z ∈ ([] : List α), subP z v) =
        (fun v => subP u v ∨ subP y v) := by
      funext v; simp
    rw [hpred]; exact hr
  | w :: ws, u, y, ⟨huw, hws⟩ => by
    obtain ⟨r_tail, hr_tail⟩ := root_along_dwalk D subP rootOf hroot hstep hws
    obtain ⟨b, hbu, hbw⟩ := hstep u w huw
    have hinter : ∃ b, subP u b ∧ (subP w b ∨ subP y b ∨ ∃ z ∈ ws, subP z b) :=
      ⟨b, hbu, .inl hbw⟩
    obtain ⟨r, _, hr⟩ := root_or_of_inter (hroot u) hr_tail hinter
    refine ⟨r, ?_⟩
    have hpred : (fun v => subP u v ∨ subP y v ∨ ∃ z ∈ w :: ws, subP z v) =
        (fun v => subP u v ∨ (subP w v ∨ subP y v ∨ ∃ z ∈ ws, subP z v)) := by
      funext v
      apply propext
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (hu | hy | hw | hws')
        · exact .inl hu
        · exact .inr (.inr (.inl hy))
        · exact .inr (.inl hw)
        · exact .inr (.inr (.inr hws'))
      · rintro (hu | hw | hy | hws')
        · exact .inl hu
        · exact .inr (.inr (.inl hw))
        · exact .inr (.inl hy)
        · exact .inr (.inr (.inr hws'))
    rw [hpred]; exact hr

/-- Union of a finite family of rooted `t`-subtrees all containing a common anchor vertex `b₀` is
itself a rooted `t`-subtree. -/
private theorem root_union_anchored_list {α : Type} {m : Nat} {t : FinRootedTree m}
    (P₀ : Fin m → Prop) (r₀ : Fin m) (h₀ : Root t P₀ r₀)
    (b₀ : Fin m) (hb₀ : P₀ b₀)
    (fam : α → Fin m → Prop) :
    ∀ (L : List α),
      (∀ a ∈ L, ∃ r : Fin m, Root t (fam a) r ∧ fam a b₀) →
      ∃ r : Fin m, Root t (fun v => P₀ v ∨ ∃ a ∈ L, fam a v) r
  | [], _ => by
    refine ⟨r₀, ?_⟩
    have hpred : (fun v => P₀ v ∨ ∃ a ∈ ([] : List α), fam a v) = P₀ := by
      funext v; simp
    rw [hpred]; exact h₀
  | a :: as, hL => by
    obtain ⟨ra, hra, hab₀⟩ := hL a List.mem_cons_self
    obtain ⟨r_rest, hr_rest⟩ := root_union_anchored_list P₀ r₀ h₀ b₀ hb₀ fam as
      (fun x hx => hL x (List.mem_cons_of_mem a hx))
    have hinter : ∃ v : Fin m, fam a v ∧ (P₀ v ∨ ∃ x ∈ as, fam x v) :=
      ⟨b₀, hab₀, .inl hb₀⟩
    obtain ⟨r, _, hr⟩ := root_or_of_inter hra hr_rest hinter
    refine ⟨r, ?_⟩
    have hpred : (fun v => P₀ v ∨ ∃ x ∈ a :: as, fam x v) =
        (fun v => fam a v ∨ (P₀ v ∨ ∃ x ∈ as, fam x v)) := by
      funext v
      apply propext
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h0 | ha | has)
        · exact .inr (.inl h0)
        · exact .inl ha
        · exact .inr (.inr has)
      · rintro (ha | h0 | has)
        · exact .inr (.inl ha)
        · exact .inl h0
        · exact .inr (.inr has)
    rw [hpred]
    exact hr

/-- Every intent of a row-subfamily matrix `B` is already an intent of `A`. -/
theorem isIntentOf_of_rowSubfamily {mR nR nC : Nat}
    {B : Fin mR → Fin nC → Bool} {A : Fin nR → Fin nC → Bool}
    (hrows : ∀ i : Fin mR, ∃ i' : Fin nR, B i = A i')
    {y : Fin nC → Bool} (hy : IsIntentOf B y) :
    IsIntentOf A y := by
  obtain ⟨S, hS_rows, hS_inter⟩ := hy
  refine ⟨S, fun r hr => ?_, hS_inter⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS_rows r hr)
  obtain ⟨i', hi'⟩ := hrows i
  exact List.mem_map.mpr ⟨i', mem_finList i', hi'.symm⟩

/-- **Row-Subfamily Heredity (`rowSubfamily_matrixBagWidthLe`)**:
If every row of `B : Fin mR → Fin nC → Bool` occurs among the rows of `A : Fin nR → Fin nC → Bool`,
then `MatrixBagWidthLe A w → MatrixBagWidthLe B w` for every `w : Nat`. -/
theorem rowSubfamily_matrixBagWidthLe {mR nR nC : Nat}
    {B : Fin mR → Fin nC → Bool} {A : Fin nR → Fin nC → Bool} {w : Nat}
    (hrows : ∀ i : Fin mR, ∃ i' : Fin nR, B i = A i')
    (hA : MatrixBagWidthLe A w) :
    MatrixBagWidthLe B w := by
  classical
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩ := hA
  let bag' : Fin m → (Fin nC → Bool) → Bool := fun b y =>
    (intentList A).any (fun x => decide (intentClosure B x = y) && bag b x)
  have hbag'_iff : ∀ (b : Fin m) (y : Fin nC → Bool),
      bag' b y = true ↔ ∃ x : Fin nC → Bool, IsIntentOf A x ∧ intentClosure B x = y ∧ bag b x = true := by
    intro b y
    dsimp only [bag']
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx_mem, hprop⟩
      obtain ⟨hclos, hbx⟩ := Bool.and_eq_true_iff.mp hprop
      exact ⟨x, (mem_intentList_iff A x).mp hx_mem, of_decide_eq_true hclos, hbx⟩
    · rintro ⟨x, hxA, hclos, hbx⟩
      exact ⟨x, (mem_intentList_iff A x).mpr hxA,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hclos, hbx⟩⟩
  have hstep_u : ∀ u v : IntentIdx A, posetCover (intentPosetLe A) u v = true →
      ∃ b, bag b (intentAt A u) = true ∧ bag b (intentAt A v) = true := by
    intro u v huv
    dsimp only [posetCover] at huv
    rcases Bool.or_eq_true_iff.mp huv with h1 | h2
    · exact hcov _ _ ((posetDirCover_intentPoset_iff A u v).mp h1)
    · obtain ⟨b, hbv, hbu⟩ := hcov _ _ ((posetDirCover_intentPoset_iff A v u).mp h2)
      exact ⟨b, hbu, hbv⟩
  -- For every `y` with `IsIntentOf B y`, `bag' · y = true` is a rooted `t`-subtree!
  have hroot'_ex : ∀ y : Fin nC → Bool, IsIntentOf B y →
      ∃ r : Fin m, Root t (fun b => bag' b y = true) r := by
    intro y hyB
    have hyA : IsIntentOf A y := isIntentOf_of_rowSubfamily hrows hyB
    have hy_clos : intentClosure B y = y := (isIntentOf_iff_intentClosure_eq B y).mp hyB
    let b₀ : Fin m := rootOf y
    have hb₀_y : bag b₀ y = true := (hroot y hyA).mem
    let fiber : List (Fin nC → Bool) :=
      (intentList A).filter (fun x => decide (intentClosure B x = y))
    have hwalk_sub : ∀ x ∈ fiber,
        ∃ (P_x : Fin m → Prop) (r_x : Fin m),
          Root t P_x r_x ∧
          P_x b₀ ∧
          (∀ v, bag v x = true → P_x v) ∧
          (∀ v, P_x v → bag' v y = true) := by
      intro x hx_fib
      obtain ⟨hx_mem, hx_clos_b⟩ := List.mem_filter.mp hx_fib
      have hxA : IsIntentOf A x := (mem_intentList_iff A x).mp hx_mem
      have hx_clos : intentClosure B x = y := of_decide_eq_true hx_clos_b
      have hsub_xy : BoolSub x y := hx_clos ▸ boolSub_intentClosure B x
      by_cases hxy_eq : x = y
      · subst hxy_eq
        refine ⟨fun v => bag v x = true, rootOf x, hroot x hxA, hb₀_y, fun _ h => h, ?_⟩
        intro v hvx
        exact (hbag'_iff v x).mpr ⟨x, hxA, hx_clos, hvx⟩
      · obtain ⟨ux, hux⟩ := exists_intentIdx_of_isIntentOf A hxA
        obtain ⟨uy, huy⟩ := exists_intentIdx_of_isIntentOf A hyA
        have hlt_u : posetLt (intentPosetLe A) ux uy = true := by
          dsimp only [posetLt]
          rw [Bool.and_eq_true_iff]
          refine ⟨by rw [intentPosetLe_iff, hux, huy]; exact hsub_xy, decide_eq_true ?_⟩
          intro heq_u
          apply hxy_eq
          rw [← hux, ← huy, heq_u]
        obtain ⟨W, hW_dwalk, hW_between⟩ := exists_cover_walk (intentPoset_isPoset A) hlt_u
        let subU : IntentIdx A → Fin m → Prop := fun u v => bag v (intentAt A u) = true
        obtain ⟨rw, hrw⟩ := root_along_dwalk (posetCover (intentPosetLe A)) subU
          (fun u => rootOf (intentAt A u))
          (fun u => hroot _ (intentAt_isIntentOf A u))
          hstep_u hW_dwalk
        refine ⟨fun v => subU ux v ∨ subU uy v ∨ ∃ z ∈ W, subU z v, rw, hrw, ?_, ?_, ?_⟩
        · right; left
          dsimp only [subU]
          rw [huy]
          exact hb₀_y
        · intro v hvx
          left
          dsimp only [subU]
          rw [hux]
          exact hvx
        · intro v hvP
          rcases hvP with hvx | hvy | ⟨z, hzW, hvz⟩
          · dsimp only [subU] at hvx
            rw [hux] at hvx
            exact (hbag'_iff v y).mpr ⟨x, hxA, hx_clos, hvx⟩
          · dsimp only [subU] at hvy
            rw [huy] at hvy
            exact (hbag'_iff v y).mpr ⟨y, hyA, hy_clos, hvy⟩
          · obtain ⟨hlt1, hlt2⟩ := hW_between z hzW
            have hle1 : BoolSub x (intentAt A z) := by
              rw [← hux, ← intentPosetLe_iff]
              exact (Bool.and_eq_true_iff.mp hlt1).1
            have hle2 : BoolSub (intentAt A z) y := by
              rw [← huy, ← intentPosetLe_iff]
              exact (Bool.and_eq_true_iff.mp hlt2).1
            have hz_clos : intentClosure B (intentAt A z) = y := by
              apply boolSub_antisymm
              · rw [← hy_clos]; exact intentClosure_mono B hle2
              · rw [← hx_clos]; exact intentClosure_mono B hle1
            exact (hbag'_iff v y).mpr ⟨intentAt A z, intentAt_isIntentOf A z, hz_clos, hvz⟩
    let P_choice : (Fin nC → Bool) → Fin m → Prop := fun x =>
      if hx : x ∈ fiber then Classical.choose (hwalk_sub x hx) else fun _ => False
    have hP_list : ∀ x ∈ fiber, ∃ r : Fin m, Root t (P_choice x) r ∧ P_choice x b₀ := by
      intro x hx
      have hspec := Classical.choose_spec (hwalk_sub x hx)
      obtain ⟨rx, hrx, hb0x, _, _⟩ := hspec
      refine ⟨rx, ?_, ?_⟩
      · dsimp only [P_choice]; rw [dif_pos hx]; exact hrx
      · dsimp only [P_choice]; rw [dif_pos hx]; exact hb0x
    obtain ⟨ry, hry⟩ := root_union_anchored_list
      (fun v => bag v y = true) b₀ (hroot y hyA) b₀ hb₀_y P_choice fiber hP_list
    refine ⟨ry, ?_⟩
    have hpred_eq : (fun b => bag' b y = true) =
        (fun v => bag v y = true ∨ ∃ x ∈ fiber, P_choice x v) := by
      funext v
      apply propext
      constructor
      · intro hv
        obtain ⟨x, hxA, hx_clos, hvx⟩ := (hbag'_iff v y).mp hv
        have hxfib : x ∈ fiber :=
          List.mem_filter.mpr ⟨(mem_intentList_iff A x).mpr hxA, decide_eq_true hx_clos⟩
        right
        refine ⟨x, hxfib, ?_⟩
        dsimp only [P_choice]
        rw [dif_pos hxfib]
        obtain ⟨_, _, _, h1, _⟩ := Classical.choose_spec (hwalk_sub x hxfib)
        exact h1 v hvx
      · rintro (hvy | ⟨x, hxfib, hvP⟩)
        · exact (hbag'_iff v y).mpr ⟨y, hyA, hy_clos, hvy⟩
        · dsimp only [P_choice] at hvP
          rw [dif_pos hxfib] at hvP
          obtain ⟨_, _, _, _, h2⟩ := Classical.choose_spec (hwalk_sub x hxfib)
          exact h2 v hvP
    rw [hpred_eq]
    exact hry
  let rootOf' : (Fin nC → Bool) → Fin m := fun y =>
    if hy : IsIntentOf B y then Classical.choose (hroot'_ex y hy)
    else rootOf (fun _ => true)
  refine ⟨m, t, bag', rootOf', ?_, ?_, ?_⟩
  · intro y hy
    dsimp only [rootOf']
    rw [dif_pos hy]
    exact Classical.choose_spec (hroot'_ex y hy)
  · intro y₁ y₂ hcovB
    have hy₁B : IsIntentOf B y₁ := hcovB.1
    have hy₂B : IsIntentOf B y₂ := hcovB.2.1
    have hy₁A : IsIntentOf A y₁ := isIntentOf_of_rowSubfamily hrows hy₁B
    have hy₂A : IsIntentOf A y₂ := isIntentOf_of_rowSubfamily hrows hy₂B
    obtain ⟨u₁, hu₁⟩ := exists_intentIdx_of_isIntentOf A hy₁A
    obtain ⟨u₂, hu₂⟩ := exists_intentIdx_of_isIntentOf A hy₂A
    have hlt12 : posetLt (intentPosetLe A) u₁ u₂ = true := by
      dsimp only [posetLt]
      rw [Bool.and_eq_true_iff]
      refine ⟨by rw [intentPosetLe_iff, hu₁, hu₂]; exact hcovB.2.2.1.1, decide_eq_true ?_⟩
      intro heq
      have hyeq : y₁ = y₂ := by rw [← hu₁, ← hu₂, heq]
      exact hcovB.2.2.1.2 hyeq
    obtain ⟨W, hW_dwalk, hW_between⟩ := exists_cover_walk (intentPoset_isPoset A) hlt12
    cases W with
    | nil =>
      -- `posetCover (intentPosetLe A) u₁ u₂ = true` directly!
      obtain ⟨b, hb1, hb2⟩ := hstep_u u₁ u₂ hW_dwalk
      rw [hu₁] at hb1
      rw [hu₂] at hb2
      exact ⟨b,
        (hbag'_iff b y₁).mpr ⟨y₁, hy₁A, (isIntentOf_iff_intentClosure_eq B y₁).mp hy₁B, hb1⟩,
        (hbag'_iff b y₂).mpr ⟨y₂, hy₂A, (isIntentOf_iff_intentClosure_eq B y₂).mp hy₂B, hb2⟩⟩
    | cons w₁ ws =>
      -- `posetCover (intentPosetLe A) u₁ w₁ = true` AND `posetLt u₁ w₁ ∧ posetLt w₁ u₂`!
      have hcov_u1_w1 : posetCover (intentPosetLe A) u₁ w₁ = true := hW_dwalk.1
      obtain ⟨hlt_u1_w1, hlt_w1_u2⟩ := hW_between w₁ List.mem_cons_self
      obtain ⟨b, hb1, hbw1⟩ := hstep_u u₁ w₁ hcov_u1_w1
      rw [hu₁] at hb1
      let z₁ := intentAt A w₁
      have hy₁_lt_z₁ : BoolStrictSub y₁ z₁ := by
        refine ⟨by rw [← hu₁, ← intentPosetLe_iff]; exact (Bool.and_eq_true_iff.mp hlt_u1_w1).1, ?_⟩
        intro heq
        have hu_eq : u₁ = w₁ := intentAt_inj A (hu₁.trans heq)
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hlt_u1_w1).2 hu_eq
      have hz₁_le_y₂ : BoolSub z₁ y₂ := by
        rw [← hu₂, ← intentPosetLe_iff]
        exact (Bool.and_eq_true_iff.mp hlt_w1_u2).1
      have hy₁_lt_cz₁ : BoolStrictSub y₁ (intentClosure B z₁) :=
        ⟨boolSub_trans hy₁_lt_z₁.1 (boolSub_intentClosure B z₁),
         fun hcz_eq => hy₁_lt_z₁.2 (boolSub_antisymm hy₁_lt_z₁.1
           (hcz_eq ▸ boolSub_intentClosure B z₁))⟩
      have hcz₁_le_y₂ : BoolSub (intentClosure B z₁) y₂ := by
        rw [← (isIntentOf_iff_intentClosure_eq B y₂).mp hy₂B]
        exact intentClosure_mono B hz₁_le_y₂
      have hcz₁_isB : IsIntentOf B (intentClosure B z₁) :=
        isIntentOf_intentOfExtent B (extentOf B z₁)
      have hcz₁_eq_y₂ : intentClosure B z₁ = y₂ := by
        apply Classical.byContradiction
        intro hne
        exact hcovB.2.2.2 (intentClosure B z₁) hcz₁_isB ⟨hy₁_lt_cz₁, ⟨hcz₁_le_y₂, hne⟩⟩
      exact ⟨b,
        (hbag'_iff b y₁).mpr ⟨y₁, hy₁A, (isIntentOf_iff_intentClosure_eq B y₁).mp hy₁B, hb1⟩,
        (hbag'_iff b y₂).mpr ⟨z₁, intentAt_isIntentOf A w₁, hcz₁_eq_y₂, hbw1⟩⟩
  · intro b
    apply bagAntichainLe_of_monotone_lift
      (P := IsIntentOf A) (Q := IsIntentOf B)
      (sub₁ := BoolSub) (sub₂ := BoolSub)
      (B := bag b) (B' := bag' b)
      (π := intentClosure B)
    · intro x₁ x₂ _ _ hsub
      exact intentClosure_mono B hsub
    · intro y _ hby
      obtain ⟨x, hxA, hx_clos, hbx⟩ := (hbag'_iff b y).mp hby
      exact ⟨x, hxA, hbx, hx_clos⟩
    · exact hanti b

/-- `B` is an induced submatrix of `A` if `B` is obtained by injective row and column selection. -/
def IsSubmatrix {mR mC nR nC : Nat}
    (B : Fin mR → Fin mC → Bool) (A : Fin nR → Fin nC → Bool) : Prop :=
  ∃ (rMap : Fin mR → Fin nR) (cMap : Fin mC → Fin nC),
    (∀ i₁ i₂, rMap i₁ = rMap i₂ → i₁ = i₂) ∧
    (∀ j₁ j₂, cMap j₁ = cMap j₂ → j₁ = j₂) ∧
    ∀ (i : Fin mR) (j : Fin mC), B i j = A (rMap i) (cMap j)

/-- **General Matrix Projection & Submatrix Heredity (`matrixProjection_matrixBagWidthLe`,
`submatrix_matrixBagWidthLe`, Lemma 2 of `chain-bags.tex`)**:
For ANY row map `rMap : Fin mR → Fin nR` and column map `cMap : Fin mC → Fin nC` (injective or
not!), the pulled-back matrix `B i j = A (rMap i) (cMap j)` satisfies
`MatrixBagWidthLe A w → MatrixBagWidthLe B w`. -/
theorem matrixProjection_matrixBagWidthLe {mR mC nR nC : Nat}
    {B : Fin mR → Fin mC → Bool} {A : Fin nR → Fin nC → Bool} {w : Nat}
    (rMap : Fin mR → Fin nR) (cMap : Fin mC → Fin nC)
    (hB : ∀ (i : Fin mR) (j : Fin mC), B i j = A (rMap i) (cMap j))
    (hA : MatrixBagWidthLe A w) :
    MatrixBagWidthLe B w := by
  -- Step 1: Restrict rows via `rMap` to `A_rows : Fin mR → Fin nC → Bool := fun i j => A (rMap i) j`.
  let A_rows : Fin mR → Fin nC → Bool := fun i j => A (rMap i) j
  have h1 : MatrixBagWidthLe A_rows w :=
    rowSubfamily_matrixBagWidthLe (fun i => ⟨rMap i, rfl⟩) hA
  -- Step 2: Transpose `A_rows` and restrict rows (= original columns) via `cMap`!
  have h1T : MatrixBagWidthLe (transposeMatrix A_rows) w :=
    (matrixBagWidthLe_transpose_iff A_rows w).mp h1
  have hBT : MatrixBagWidthLe (transposeMatrix B) w := by
    apply rowSubfamily_matrixBagWidthLe ?_ h1T
    intro j
    refine ⟨cMap j, ?_⟩
    funext i
    exact hB i j
  exact (matrixBagWidthLe_transpose_iff B w).mpr hBT

/-- **Lemma 2 of `chain-bags.tex` (`submatrix_matrixBagWidthLe`)**:
Antichain bag-width is monotone under arbitrary submatrices for every `w : Nat`. -/
theorem submatrix_matrixBagWidthLe {mR mC nR nC : Nat}
    {B : Fin mR → Fin mC → Bool} {A : Fin nR → Fin nC → Bool} {w : Nat}
    (hsub : IsSubmatrix B A) (hA : MatrixBagWidthLe A w) :
    MatrixBagWidthLe B w := by
  obtain ⟨rMap, cMap, _, _, hB⟩ := hsub
  exact matrixProjection_matrixBagWidthLe rMap cMap hB hA

/-- Chain-bag (`w = 1`) heredity under arbitrary submatrices. -/
theorem submatrix_matrixChainBags {mR mC nR nC : Nat}
    {B : Fin mR → Fin mC → Bool} {A : Fin nR → Fin nC → Bool}
    (hsub : IsSubmatrix B A) (hA : MatrixChainBags A) :
    MatrixChainBags B := by
  rw [← matrixBagWidthLe_one_iff] at hA ⊢
  exact submatrix_matrixBagWidthLe hsub hA

end SubmatrixHeredity

/-! ## Section 3: Universal Chordal-Bipartite Necessity, Nest-Point Elimination, `W₆`, and `K_{1,3}`

We establish four core structural theorems on antichain bag-width:
1. **Exact Bag-Width `2` of Induced Even Cycles (`cycleHoleMatrix_exact_bagWidth_two`)**:
   For every `k ≥ 3`, the canonical `2k`-hole matrix `cycleHoleMatrix k` satisfies
   `MatrixBagWidthLe (cycleHoleMatrix k) 2` and `¬ MatrixChainBags (cycleHoleMatrix k)`.
2. **Universal Chordal-Bipartite Necessity (`matrixChainBags_imp_chordalBipartite`,
   Theorem 1(`⇒`) of `chain-bags.tex`)**:
   Every binary matrix `A : Fin nR → Fin nC → Bool` admitting chain bags is chordal bipartite.
3. **Nest-Point Step Bound (`nestPoint_matrixBagWidthLe_succ`) & Exact Bag-Width `2` of `W₆`
   (`gammaFreeWitness6_exact_bagWidth_two`)**:
   Deleting a nest-point column (whose incident rows form a `⊆`-chain) increases antichain
   bag-width by at most `1`: `MatrixBagWidthLe (A - v₀) w → MatrixBagWidthLe A (w + 1)`.
   Combining this with the Step 7 `3`-leaf subdivided-claw dichotomy yields
   `MatrixBagWidthLe gammaFreeWitness6 2 ∧ ¬ MatrixBagWidthLe gammaFreeWitness6 1`.
4. **Universal `K_{1,3}` Bag-Width Bound (`k13_rowTreeConvex_bagWidthLe_two`)**:
   Every `nR × 4` matrix row-tree-convex on the `3`-leaf claw `starTree 3` ($K_{1,3}$) has
   antichain bag-width at most `2`, and `starCrownMatrix 3` attains `2` sharply. -/

section UniversalNecessityAndBoundedWidth

/-- Rooted path tree `0 → 1 → … → m - 1` on `Fin m` (`m > 0`). -/
def pathTree (m : Nat) (hm : 0 < m) : FinRootedTree m where
  root := ⟨0, hm⟩
  parent := fun v => ⟨v.val - 1, by omega⟩
  depth := fun v => v.val
  depth_root := rfl
  parent_root := Fin.ext rfl
  depth_parent := fun x hx => by
    have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
    dsimp only
    omega

private theorem iterParent_pathTree {m : Nat} (hm : 0 < m) :
    ∀ (d : Nat) (x : Fin m), (iterParent (pathTree m hm) d x).val = x.val - d
  | 0, x => by simp [iterParent]
  | d + 1, x => by
    dsimp only [iterParent]
    rw [iterParent_pathTree hm d ((pathTree m hm).parent x)]
    dsimp only [pathTree]
    omega

theorem anc_pathTree_iff {m : Nat} (hm : 0 < m) (a x : Fin m) :
    anc (pathTree m hm) a x ↔ a.val ≤ x.val := by
  constructor
  · exact fun h => h.1
  · intro hle
    refine ⟨hle, Fin.ext ?_⟩
    rw [iterParent_pathTree hm]
    dsimp only [pathTree]
    omega

/-- Any nonempty contiguous index interval `[lo, hi]` (`lo ≤ hi < m`) is a rooted subtree of
`pathTree m hm` with root `⟨lo, _⟩`. -/
theorem root_pathTree_of_interval {m : Nat} (hm : 0 < m) {lo hi : Nat}
    (hlohi : lo ≤ hi) (hhi : hi < m) {P : Fin m → Prop}
    (hP : ∀ b : Fin m, P b ↔ lo ≤ b.val ∧ b.val ≤ hi) :
    Root (pathTree m hm) P ⟨lo, by omega⟩ where
  mem := (hP ⟨lo, by omega⟩).mpr ⟨Nat.le_refl lo, hlohi⟩
  above := fun {x} hx => (anc_pathTree_iff hm ⟨lo, by omega⟩ x).mpr ((hP x).mp hx).1
  path := fun {x y} hx hay hyx => by
    have hx_hi : x.val ≤ hi := ((hP x).mp hx).2
    have hlo_y : lo ≤ y.val := (anc_pathTree_iff hm ⟨lo, by omega⟩ y).mp hay
    have hy_x : y.val ≤ x.val := (anc_pathTree_iff hm y x).mp hyx
    exact (hP y).mpr ⟨hlo_y, Nat.le_trans hy_x hx_hi⟩

/-- Universal root lemma: on any `FinRootedTree m`, the full vertex set `fun _ => True` is rooted
at `t.root`. -/
private theorem anc_root_all {m : Nat} (t : FinRootedTree m) (x : Fin m) :
    anc t t.root x := by
  suffices ∀ d : Nat, ∀ y : Fin m, t.depth y = d → anc t t.root y from this (t.depth x) x rfl
  intro d
  induction d with
  | zero =>
    intro y hy
    by_cases hyr : y = t.root
    · subst hyr; exact anc_refl t _
    · have hp := t.depth_parent y hyr
      omega
  | succ d ih =>
    intro y hy
    by_cases hyr : y = t.root
    · subst hyr; exact anc_refl t _
    · have hp := t.depth_parent y hyr
      have hpar : anc t t.root (t.parent y) := ih (t.parent y) (by omega)
      exact anc_trans t hpar (anc_parent t y)

theorem root_all_at_tree_root {m : Nat} (t : FinRootedTree m) :
    Root t (fun _ => True) t.root where
  mem := trivial
  above := fun {x} _ => anc_root_all t x
  path := fun _ _ _ => trivial

/-! ### 3A. Exact Bag-Width `2` of `cycleHoleMatrix k` (`k ≥ 3`) & Universal Necessity -/

private theorem np_cycNext_eq_pi_cycNext (k x : Nat) :
    NPCompleteness.cycNext k x = cycNext k x := rfl

private theorem cycNext_inj {k x y : Nat}
    (heq : cycNext k x = cycNext k y) : x = y := by
  unfold cycNext at heq
  split at heq <;> split at heq <;> omega

/-- Bottom (`∅`), top (`Fin k`), singleton (`{a}`), and cyclic adjacent pair (`{a, cycNext k a}`)
vectors on `Fin k`. -/
def cycBot (k : Nat) : Fin k → Bool := fun _ => false
def cycTop (k : Nat) : Fin k → Bool := fun _ => true
def cycSingle {k : Nat} (a : Fin k) : Fin k → Bool := fun j => decide (j = a)
def cycPair {k : Nat} (a : Fin k) : Fin k → Bool :=
  fun j => decide (j.val = a.val ∨ j.val = cycNext k a.val)

private theorem cycleHoleMatrix_row_eq_cycPair {k : Nat} (a : Fin k) :
    cycleHoleMatrix k ⟨cycNext k a.val, cycNext_lt a.isLt⟩ = cycPair a := by
  funext j
  dsimp only [cycleHoleMatrix, cycPair]
  rw [np_cycNext_eq_pi_cycNext]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h1 | h2)
    · exact .inr h1.symm
    · exact .inl (cycNext_inj h2.symm)
  · rintro (h1 | h2)
    · exact .inr (congrArg (cycNext k) h1.symm)
    · exact .inl h2.symm

private theorem exists_cycPair_of_row {k : Nat} (i : Fin k) :
    ∃ a : Fin k, cycleHoleMatrix k i = cycPair a := by
  let a : Fin k := ⟨cycPrev k i.val, cycPrev_lt i.isLt⟩
  refine ⟨a, ?_⟩
  have hnx : cycNext k a.val = i.val := cycNext_prev i.isLt
  have hi_eq : i = ⟨cycNext k a.val, cycNext_lt a.isLt⟩ := Fin.ext hnx.symm
  rw [hi_eq]
  exact cycleHoleMatrix_row_eq_cycPair a

private theorem cycBot_isIntent {k : Nat} (hk : 3 ≤ k) :
    IsIntentOf (cycleHoleMatrix k) (cycBot k) := by
  let a0 : Fin k := ⟨0, by omega⟩
  let a1 : Fin k := ⟨1, by omega⟩
  let a2 : Fin k := ⟨2, by omega⟩
  let r0 := cycleHoleMatrix k ⟨cycNext k a0.val, cycNext_lt a0.isLt⟩
  let r1 := cycleHoleMatrix k ⟨cycNext k a1.val, cycNext_lt a1.isLt⟩
  let r2 := cycleHoleMatrix k ⟨cycNext k a2.val, cycNext_lt a2.isLt⟩
  refine ⟨[r0, r1, r2], ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact List.mem_map.mpr ⟨_, mem_finList _, rfl⟩
    · rcases List.mem_cons.mp hr1 with rfl | hr2
      · exact List.mem_map.mpr ⟨_, mem_finList _, rfl⟩
      · rcases List.mem_cons.mp hr2 with rfl | hnil
        · exact List.mem_map.mpr ⟨_, mem_finList _, rfl⟩
        · nomatch hnil
  · funext j
    dsimp only [r0, r1, r2]
    rw [cycleHoleMatrix_row_eq_cycPair, cycleHoleMatrix_row_eq_cycPair,
        cycleHoleMatrix_row_eq_cycPair]
    dsimp only [foldRowAnd, rowAnd, cycBot, cycPair, a0, a1, a2, cycNext]
    split <;> split <;> split
    all_goals
      simp only [Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega

private theorem cycPair_isIntent {k : Nat} (a : Fin k) :
    IsIntentOf (cycleHoleMatrix k) (cycPair a) := by
  let r := cycleHoleMatrix k ⟨cycNext k a.val, cycNext_lt a.isLt⟩
  refine ⟨[r], ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hnil
    · exact List.mem_map.mpr ⟨_, mem_finList _, rfl⟩
    · nomatch hnil
  · funext j
    dsimp only [r]
    rw [cycleHoleMatrix_row_eq_cycPair]
    simp [foldRowAnd, rowAnd]

private theorem cycSingle_isIntent {k : Nat} (hk : 3 ≤ k) (a : Fin k) :
    IsIntentOf (cycleHoleMatrix k) (cycSingle a) := by
  let ap : Fin k := ⟨cycPrev k a.val, cycPrev_lt a.isLt⟩
  let r1 := cycleHoleMatrix k ⟨cycNext k ap.val, cycNext_lt ap.isLt⟩
  let r2 := cycleHoleMatrix k ⟨cycNext k a.val, cycNext_lt a.isLt⟩
  refine ⟨[r1, r2], ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact List.mem_map.mpr ⟨_, mem_finList _, rfl⟩
    · rcases List.mem_cons.mp hx1 with rfl | hnil
      · exact List.mem_map.mpr ⟨_, mem_finList _, rfl⟩
      · nomatch hnil
  · have hnap : cycNext k ap.val = a.val := cycNext_prev a.isLt
    have hna_ne_ap : cycNext k a.val ≠ ap.val := by
      dsimp only [ap]
      unfold cycNext cycPrev
      split <;> split <;> omega
    funext j
    dsimp only [r1, r2]
    rw [cycleHoleMatrix_row_eq_cycPair, cycleHoleMatrix_row_eq_cycPair]
    dsimp only [foldRowAnd, rowAnd, cycSingle, cycPair]
    rw [hnap]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.true_and, Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h1 | h2, h3 | h4⟩
      · exact Fin.ext (by omega)
      · exfalso; exact hna_ne_ap (h4.symm.trans h1)
      · exact Fin.ext h2
      · exact Fin.ext h2
    · rintro rfl
      exact ⟨.inr rfl, .inl rfl⟩

/-- Complete classification of the `2k + 2` intents of `cycleHoleMatrix k` (`k ≥ 3`). -/
theorem cycleHoleMatrix_isIntentOf_iff {k : Nat} (hk : 3 ≤ k) (U : Fin k → Bool) :
    IsIntentOf (cycleHoleMatrix k) U ↔
      U = cycBot k ∨ U = cycTop k ∨ (∃ a : Fin k, U = cycSingle a) ∨ (∃ a : Fin k, U = cycPair a) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hstep : ∀ (acc : Fin k → Bool) (a : Fin k),
        (acc = cycBot k ∨ acc = cycTop k ∨ (∃ b : Fin k, acc = cycSingle b) ∨
          (∃ b : Fin k, acc = cycPair b)) →
        (rowAnd acc (cycPair a) = cycBot k ∨ rowAnd acc (cycPair a) = cycTop k ∨
          (∃ b : Fin k, rowAnd acc (cycPair a) = cycSingle b) ∨
          (∃ b : Fin k, rowAnd acc (cycPair a) = cycPair b)) := by
      intro acc a hacc
      rcases hacc with rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
      · left; funext j; simp [rowAnd, cycBot]
      · right; right; right; refine ⟨a, ?_⟩; funext j; simp [rowAnd, cycTop]
      · by_cases hmem : cycPair a b = true
        · right; right; left; refine ⟨b, ?_⟩
          funext j
          dsimp only [rowAnd, cycSingle]
          by_cases hjb : j = b
          · subst hjb; simp [hmem]
          · simp [hjb]
        · left
          funext j
          dsimp only [rowAnd, cycSingle, cycBot]
          by_cases hjb : j = b
          · subst hjb
            have hf : cycPair a j = false := Bool.eq_false_iff.mpr hmem
            simp [hf]
          · simp [hjb]
      · by_cases hab : b = a
        · subst hab
          right; right; right; refine ⟨b, ?_⟩
          funext j; dsimp only [rowAnd]; cases cycPair b j <;> rfl
        · by_cases h1 : b.val = cycNext k a.val
          · right; right; left; refine ⟨b, ?_⟩
            have ha_lt := a.isLt
            have hb_lt := b.isLt
            have hnb_ne_a : cycNext k b.val ≠ a.val := by
              unfold cycNext at h1 ⊢
              split at h1 <;> split <;> omega
            funext j
            dsimp only [rowAnd, cycPair, cycSingle]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
            constructor
            · rintro ⟨hb1 | hb2, ha1 | ha2⟩
              · exact Fin.ext hb1
              · exact Fin.ext hb1
              · exfalso; exact hnb_ne_a (hb2.symm.trans ha1)
              · exact Fin.ext (ha2.trans h1.symm)
            · rintro rfl
              exact ⟨.inl rfl, .inr h1⟩
          · by_cases h2 : a.val = cycNext k b.val
            · right; right; left; refine ⟨a, ?_⟩
              have ha_lt := a.isLt
              have hb_lt := b.isLt
              have hna_ne_b : cycNext k a.val ≠ b.val := by
                unfold cycNext at h2 ⊢
                split at h2 <;> split <;> omega
              funext j
              dsimp only [rowAnd, cycPair, cycSingle]
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
              constructor
              · rintro ⟨hb1 | hb2, ha1 | ha2⟩
                · exfalso; exact hab (Fin.ext (hb1.symm.trans ha1))
                · exfalso; exact hna_ne_b (ha2.symm.trans hb1)
                · exact Fin.ext ha1
                · exact Fin.ext (hb2.trans h2.symm)
              · rintro rfl
                exact ⟨.inr h2, .inl rfl⟩
            · left
              funext j
              dsimp only [rowAnd, cycPair, cycBot]
              apply Bool.eq_false_iff.mpr
              intro htrue
              obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp htrue
              rcases of_decide_eq_true hb with hb1 | hb2 <;>
                rcases of_decide_eq_true ha with ha1 | ha2
              · exact hab (Fin.ext (hb1.symm.trans ha1))
              · exact h1 (hb1.symm.trans ha2)
              · exact h2 (ha1.symm.trans hb2)
              · exact hab (Fin.ext (cycNext_inj (hb2.symm.trans ha2)))
    suffices ∀ (L : List (Fin k → Bool)),
        (∀ r ∈ L, ∃ a : Fin k, r = cycPair a) →
        ∀ acc : Fin k → Bool,
          (acc = cycBot k ∨ acc = cycTop k ∨ (∃ b : Fin k, acc = cycSingle b) ∨
            (∃ b : Fin k, acc = cycPair b)) →
          (foldRowAnd acc L = cycBot k ∨ foldRowAnd acc L = cycTop k ∨
            (∃ b : Fin k, foldRowAnd acc L = cycSingle b) ∨
            (∃ b : Fin k, foldRowAnd acc L = cycPair b)) by
      apply this S _ (cycTop k) (.inr (.inl rfl))
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS r hr)
      exact exists_cycPair_of_row i
    intro L hL acc hacc
    induction L generalizing acc with
    | nil => exact hacc
    | cons r rs ih =>
      obtain ⟨a, rfl⟩ := hL r List.mem_cons_self
      exact ih (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr'))
        (rowAnd acc (cycPair a)) (hstep acc a hacc)
  · rintro (rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact cycBot_isIntent hk
    · exact allOnes_isIntentOf (cycleHoleMatrix k)
    · exact cycSingle_isIntent hk a
    · exact cycPair_isIntent a

private theorem cycSingle_strictSub_cycPair_iff {k : Nat} (hk : 3 ≤ k) (a b : Fin k) :
    BoolStrictSub (cycSingle a) (cycPair b) ↔ (a.val = b.val ∨ a.val = cycNext k b.val) := by
  constructor
  · rintro ⟨hsub, _⟩
    have ha : cycPair b a = true := hsub a (by simp [cycSingle])
    exact of_decide_eq_true ha
  · intro hmem
    refine ⟨fun j hj => ?_, ?_⟩
    · have hja : j = a := of_decide_eq_true hj
      subst hja
      exact decide_eq_true hmem
    · intro heq
      -- `cycPair b` has two distinct `true` positions `b` and `cycNext k b`, whereas `cycSingle a` has one
      let c : Fin k := ⟨cycNext k b.val, cycNext_lt b.isLt⟩
      have hbc : b ≠ c := by
        intro h
        have hv : b.val = cycNext k b.val := congrArg Fin.val h
        unfold cycNext at hv; split at hv <;> omega
      have hb_true : cycSingle a b = true := by
        rw [heq]; dsimp only [cycPair]; exact decide_eq_true (.inl rfl)
      have hc_true : cycSingle a c = true := by
        rw [heq]; dsimp only [cycPair]; exact decide_eq_true (.inr rfl)
      have hba : b = a := of_decide_eq_true hb_true
      have hca : c = a := of_decide_eq_true hc_true
      exact hbc (hba.trans hca.symm)

private theorem cycSingle_cover_cycPair {k : Nat} (hk : 3 ≤ k) (a b : Fin k)
    (hmem : a.val = b.val ∨ a.val = cycNext k b.val) :
    IsIntentCover (cycleHoleMatrix k) (cycSingle a) (cycPair b) := by
  refine ⟨cycSingle_isIntent hk a, cycPair_isIntent b,
    (cycSingle_strictSub_cycPair_iff hk a b).mpr hmem, ?_⟩
  intro Z hZ ⟨⟨hsub1, hne1⟩, ⟨hsub2, hne2⟩⟩
  rcases (cycleHoleMatrix_isIntentOf_iff hk Z).mp hZ with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hfalse : cycBot k a = true := hsub1 a (by simp [cycSingle])
    simp [cycBot] at hfalse
  · -- `cycTop k ≤ cycPair b` is false since `k ≥ 3`
    have hb_lt := b.isLt
    let d : Fin k := ⟨cycNext k (cycNext k b.val), cycNext_lt (cycNext_lt b.isLt)⟩
    have hd_true : cycPair b d = true := hsub2 d rfl
    have hd_or := of_decide_eq_true hd_true
    dsimp only [d] at hd_or
    unfold cycNext at hd_or
    split at hd_or <;> split at hd_or <;> omega
  · have hac : a = c := of_decide_eq_true (hsub1 a (by simp [cycSingle]))
    subst hac
    exact hne1 rfl
  · -- `cycPair c ⊆ cycPair b` implies `c = b` since `k ≥ 3`
    have hc_lt := c.isLt
    have hb_lt := b.isLt
    have hc_in : c.val = b.val ∨ c.val = cycNext k b.val :=
      of_decide_eq_true (hsub2 c (by dsimp only [cycPair]; exact decide_eq_true (.inl rfl)))
    let nc : Fin k := ⟨cycNext k c.val, cycNext_lt c.isLt⟩
    have hnc_in : nc.val = b.val ∨ nc.val = cycNext k b.val :=
      of_decide_eq_true (hsub2 nc (by dsimp only [cycPair, nc]; exact decide_eq_true (.inr rfl)))
    have hcb : c = b := by
      dsimp only [nc] at hnc_in
      unfold cycNext at hc_in hnc_in
      apply Fin.ext
      split at hc_in <;> split at hnc_in <;> omega
    subst hcb
    exact hne2 rfl

/-- **No Chain Bags for `cycleHoleMatrix k` (`k ≥ 3`)**:
For every `k ≥ 3`, the `2k` atoms `{a}` and adjacent pairs `{a, cycNext k a}` form an induced
chordless `2k`-cycle between `posetCover` and `posetComp`, refuting `MatrixChainBags`. -/
theorem cycleHoleMatrix_not_chainBags {k : Nat} (hk : 3 ≤ k) :
    ¬ MatrixChainBags (cycleHoleMatrix k) := by
  intro hcb
  have hp : PosetChainBags (intentPosetLe (cycleHoleMatrix k)) :=
    (matrixChainBags_iff_intentPosetChainBags (cycleHoleMatrix k)).mp hcb
  have hsand : HasChordalSandwich
      (posetCover (intentPosetLe (cycleHoleMatrix k)))
      (posetComp (intentPosetLe (cycleHoleMatrix k))) :=
    hasPEOSandwich_imp_hasChordalSandwich (hasTreeBagDecomp_imp_hasPEOSandwich hp)
  obtain ⟨D, _, _hDsym, hDchord, hG1D, hDG2⟩ := hsand
  let A := cycleHoleMatrix k
  have hk0 : 0 < k := by omega
  let vecAt : Fin (2 * k) → (Fin k → Bool) := fun t =>
    if t.val % 2 = 0 then cycSingle ⟨t.val / 2, by omega⟩
    else cycPair ⟨t.val / 2, by omega⟩
  have hvec_intent : ∀ t : Fin (2 * k), IsIntentOf A (vecAt t) := by
    intro t
    dsimp only [vecAt]
    split
    · exact cycSingle_isIntent hk _
    · exact cycPair_isIntent _
  let nodeAt : Fin (2 * k) → IntentIdx A := fun t =>
    Classical.choose (exists_intentIdx_of_isIntentOf A (hvec_intent t))
  have hnode_spec : ∀ t : Fin (2 * k), intentAt A (nodeAt t) = vecAt t :=
    fun t => Classical.choose_spec (exists_intentIdx_of_isIntentOf A (hvec_intent t))
  have hvec_inj : ∀ s t : Fin (2 * k), vecAt s = vecAt t → s = t := by
    intro s t heq
    have hs_lt := s.isLt
    have ht_lt := t.isLt
    dsimp only [vecAt] at heq
    by_cases hs : s.val % 2 = 0 <;> by_cases ht : t.val % 2 = 0
    · rw [if_pos hs, if_pos ht] at heq
      have h1 : cycSingle (⟨s.val / 2, by omega⟩ : Fin k) ⟨s.val / 2, by omega⟩ = true := by
        simp [cycSingle]
      rw [heq] at h1
      dsimp only [cycSingle] at h1
      have hdiv : s.val / 2 = t.val / 2 := congrArg Fin.val (of_decide_eq_true h1)
      exact Fin.ext (by omega)
    · rw [if_pos hs, if_neg ht] at heq
      exfalso
      have h1 : cycSingle (⟨s.val / 2, by omega⟩ : Fin k) ⟨t.val / 2, by omega⟩ = true := by
        rw [heq]; dsimp only [cycPair]; exact decide_eq_true (.inl rfl)
      dsimp only [cycSingle] at h1
      have hdiv : (⟨t.val / 2, by omega⟩ : Fin k) = ⟨s.val / 2, by omega⟩ := of_decide_eq_true h1
      rw [hdiv] at heq
      exact (cycSingle_strictSub_cycPair_iff hk ⟨s.val / 2, by omega⟩ ⟨s.val / 2, by omega⟩).mpr
        (.inl rfl) |>.2 heq
    · rw [if_neg hs, if_pos ht] at heq
      exfalso
      have h1 : cycSingle (⟨t.val / 2, by omega⟩ : Fin k) ⟨s.val / 2, by omega⟩ = true := by
        rw [← heq]; dsimp only [cycPair]; exact decide_eq_true (.inl rfl)
      dsimp only [cycSingle] at h1
      have hdiv : (⟨s.val / 2, by omega⟩ : Fin k) = ⟨t.val / 2, by omega⟩ := of_decide_eq_true h1
      rw [hdiv] at heq
      exact (cycSingle_strictSub_cycPair_iff hk ⟨t.val / 2, by omega⟩ ⟨t.val / 2, by omega⟩).mpr
        (.inl rfl) |>.2 heq.symm
    · rw [if_neg hs, if_neg ht] at heq
      let a : Fin k := ⟨s.val / 2, by omega⟩
      let b : Fin k := ⟨t.val / 2, by omega⟩
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      have ha_in : a.val = b.val ∨ a.val = cycNext k b.val := by
        have h1 : cycPair b a = true := by
          rw [← heq]; dsimp only [cycPair, a]; exact decide_eq_true (.inl rfl)
        exact of_decide_eq_true h1
      let na : Fin k := ⟨cycNext k a.val, cycNext_lt a.isLt⟩
      have hna_in : na.val = b.val ∨ na.val = cycNext k b.val := by
        have h1 : cycPair b na = true := by
          rw [← heq]; dsimp only [cycPair, na]; exact decide_eq_true (.inr rfl)
        exact of_decide_eq_true h1
      have hab : a.val = b.val := by
        dsimp only [na] at hna_in
        unfold cycNext at ha_in hna_in
        split at ha_in <;> split at hna_in <;> omega
      dsimp only [a, b] at hab
      exact Fin.ext (by omega)
  have hnode_inj : ∀ s t : Fin (2 * k), nodeAt s = nodeAt t → s = t := by
    intro s t heq
    apply hvec_inj s t
    rw [← hnode_spec s, ← hnode_spec t, heq]
  let cyc : List (IntentIdx A) := (finList (2 * k)).map nodeAt
  have hlen_fin : ∀ n : Nat, (finList n).length = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [finList, ih]
  have hget_fin : ∀ (n : Nat) (i : Nat) (hi : i < (finList n).length),
      (finList n)[i]'hi = ⟨i, by rw [hlen_fin] at hi; exact hi⟩ := by
    intro n
    induction n with
    | zero => intro i hi; nomatch hi
    | succ n ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [finList, List.getElem_cons_succ, List.getElem_map]
        rw [ih i (by simp [finList] at hi; exact hi)]
        rfl
  have hcyc_len : cyc.length = 2 * k := by simp [cyc, hlen_fin]
  have hcyc_get : ∀ (i : Nat) (hi : i < cyc.length),
      cyc[i]'hi = nodeAt ⟨i, by rw [hcyc_len] at hi; exact hi⟩ := by
    intro i hi
    dsimp only [cyc]
    rw [List.getElem_map, hget_fin]
  have hcyc_simple : SimpleCycle (fun u v => D u v = true) cyc := by
    refine ⟨by omega, ?_, ?_⟩
    · exact List.Pairwise.map nodeAt (fun {a b} hne heq => hne (hnode_inj a b heq)) (finList_nodup (2 * k))
    · intro i hi
      have hi2k : i < 2 * k := by omega
      let nx := cycNext cyc.length i
      have hnx_lt : nx < cyc.length := cycNext_lt hi
      have hnx2k : nx < 2 * k := by omega
      rw [hcyc_get i hi, hcyc_get nx hnx_lt]
      have hnx_eq : nx = cycNext (2 * k) i := by dsimp only [nx]; rw [hcyc_len]
      have hne_idx : (⟨i, hi2k⟩ : Fin (2 * k)) ≠ ⟨nx, hnx2k⟩ := by
        intro heq
        have hv : i = nx := congrArg Fin.val heq
        rw [hnx_eq] at hv
        unfold cycNext at hv; split at hv <;> omega
      have hne_node : nodeAt ⟨i, hi2k⟩ ≠ nodeAt ⟨nx, hnx2k⟩ :=
        fun heq => hne_idx (hnode_inj _ _ heq)
      apply hG1D _ _ hne_node
      by_cases heven : i % 2 = 0
      · -- `i = 2t`, `nx = 2t + 1`: `cycSingle t ≺ cycPair t`
        have hnx_val : nx = i + 1 := by
          rw [hnx_eq]; unfold cycNext; split <;> omega
        have hdiv_eq : nx / 2 = i / 2 := by omega
        have hodd_nx : ¬ (nx % 2 = 0) := by omega
        have hcov_int : IsIntentCover A (intentAt A (nodeAt ⟨i, hi2k⟩))
            (intentAt A (nodeAt ⟨nx, hnx2k⟩)) := by
          rw [hnode_spec, hnode_spec]
          dsimp only [vecAt]
          rw [if_pos heven, if_neg hodd_nx]
          have hfin_eq : (⟨nx / 2, by omega⟩ : Fin k) = ⟨i / 2, by omega⟩ := Fin.ext hdiv_eq
          rw [hfin_eq]
          exact cycSingle_cover_cycPair hk ⟨i / 2, by omega⟩ ⟨i / 2, by omega⟩ (.inl rfl)
        dsimp only [posetCover]
        exact Bool.or_eq_true_iff.mpr (.inl ((posetDirCover_intentPoset_iff A _ _).mpr hcov_int))
      · -- `i = 2t + 1`, `nx = (2t + 2) % (2k)`: `cycSingle (cycNext k t) ≺ cycPair t`
        have heven_nx : nx % 2 = 0 := by
          rw [hnx_eq]; unfold cycNext; split <;> omega
        have hdiv_nx : nx / 2 = cycNext k (i / 2) := by
          rw [hnx_eq]; unfold cycNext; split <;> split <;> omega
        have hcov_int : IsIntentCover A (intentAt A (nodeAt ⟨nx, hnx2k⟩))
            (intentAt A (nodeAt ⟨i, hi2k⟩)) := by
          rw [hnode_spec, hnode_spec]
          dsimp only [vecAt]
          rw [if_pos heven_nx, if_neg heven]
          exact cycSingle_cover_cycPair hk ⟨nx / 2, by omega⟩ ⟨i / 2, by omega⟩ (.inr hdiv_nx)
        dsimp only [posetCover]
        exact Bool.or_eq_true_iff.mpr (.inr ((posetDirCover_intentPoset_iff A _ _).mpr hcov_int))
  obtain ⟨i, j, hi, hj, hnonc, hDij⟩ := hDchord cyc hcyc_simple
  rw [hcyc_get i hi, hcyc_get j hj] at hDij
  have hi2k : i < 2 * k := by omega
  have hj2k : j < 2 * k := by omega
  obtain ⟨hij_lt, hj_ne_succ, hnot_wrap⟩ := hnonc
  rw [hcyc_len] at hnot_wrap
  have hne_node : nodeAt ⟨i, hi2k⟩ ≠ nodeAt ⟨j, hj2k⟩ := by
    intro heq
    have hv := congrArg Fin.val (hnode_inj _ _ heq)
    dsimp only at hv
    omega
  have hcomp : posetComp (intentPosetLe A) (nodeAt ⟨i, hi2k⟩) (nodeAt ⟨j, hj2k⟩) = true :=
    hDG2 _ _ hne_node hDij
  dsimp only [posetComp, posetLt] at hcomp
  have hsub_or : BoolStrictSub (vecAt ⟨i, hi2k⟩) (vecAt ⟨j, hj2k⟩) ∨
      BoolStrictSub (vecAt ⟨j, hj2k⟩) (vecAt ⟨i, hi2k⟩) := by
    rcases Bool.or_eq_true_iff.mp hcomp with h1 | h2
    · left
      obtain ⟨hle, _⟩ := Bool.and_eq_true_iff.mp h1
      rw [intentPosetLe_iff, hnode_spec, hnode_spec] at hle
      exact ⟨hle, fun heq => by
        have hv := congrArg Fin.val (hvec_inj _ _ heq); dsimp only at hv; omega⟩
    · right
      obtain ⟨hle, _⟩ := Bool.and_eq_true_iff.mp h2
      rw [intentPosetLe_iff, hnode_spec, hnode_spec] at hle
      exact ⟨hle, fun heq => by
        have hv := congrArg Fin.val (hvec_inj _ _ heq); dsimp only at hv; omega⟩
  -- Check that no two non-consecutive vertices on the `2k`-cycle are strictly comparable!
  have hincomp : ∀ (s t : Fin (2 * k)), BoolStrictSub (vecAt s) (vecAt t) →
      (s.val % 2 = 0 ∧ t.val % 2 ≠ 0 ∧ (t.val = s.val + 1 ∨ (s.val = 0 ∧ t.val + 1 = 2 * k) ∨
        s.val = t.val + 1)) := by
    intro s t ⟨hsub, hne⟩
    have hs_lt := s.isLt
    have ht_lt := t.isLt
    dsimp only [vecAt] at hsub hne
    by_cases hs : s.val % 2 = 0 <;> by_cases ht : t.val % 2 = 0
    · rw [if_pos hs, if_pos ht] at hsub hne
      have h1 := hsub ⟨s.val / 2, by omega⟩ (by simp [cycSingle])
      dsimp only [cycSingle] at h1
      exact absurd (congrArg cycSingle (of_decide_eq_true h1)) hne
    · rw [if_pos hs, if_neg ht] at hsub hne
      have hmem := (cycSingle_strictSub_cycPair_iff hk ⟨s.val / 2, by omega⟩ ⟨t.val / 2, by omega⟩).mp
        ⟨hsub, hne⟩
      simp only at hmem
      refine ⟨hs, ht, ?_⟩
      unfold cycNext at hmem
      rcases hmem with h1 | h2
      · left; omega
      · split at h2
        · right; left; omega
        · right; right; omega
    · rw [if_neg hs, if_pos ht] at hsub
      exfalso
      let a : Fin k := ⟨s.val / 2, by omega⟩
      have ha_lt := a.isLt
      let na : Fin k := ⟨cycNext k a.val, cycNext_lt a.isLt⟩
      have h1_b := hsub a (by dsimp only [cycPair, a]; exact decide_eq_true (.inl rfl))
      have h2_b := hsub na (by dsimp only [cycPair, na]; exact decide_eq_true (.inr rfl))
      dsimp only [cycSingle] at h1_b h2_b
      have h1 : a = ⟨t.val / 2, by omega⟩ := of_decide_eq_true h1_b
      have h2 : na = ⟨t.val / 2, by omega⟩ := of_decide_eq_true h2_b
      have heq_na : a.val = cycNext k a.val := congrArg Fin.val (h1.trans h2.symm)
      unfold cycNext at heq_na; split at heq_na <;> omega
    · rw [if_neg hs, if_neg ht] at hsub hne
      exfalso
      let a : Fin k := ⟨s.val / 2, by omega⟩
      let b : Fin k := ⟨t.val / 2, by omega⟩
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      let na : Fin k := ⟨cycNext k a.val, cycNext_lt a.isLt⟩
      have h1 : a.val = b.val ∨ a.val = cycNext k b.val :=
        of_decide_eq_true (hsub a (by dsimp only [cycPair, a]; exact decide_eq_true (.inl rfl)))
      have h2 : na.val = b.val ∨ na.val = cycNext k b.val :=
        of_decide_eq_true (hsub na (by dsimp only [cycPair, na]; exact decide_eq_true (.inr rfl)))
      have hab : a = b := by
        dsimp only [na] at h2
        unfold cycNext at h1 h2
        apply Fin.ext
        split at h1 <;> split at h2 <;> omega
      exact hne (congrArg cycPair hab)
  rcases hsub_or with h1 | h2
  · obtain ⟨_, _, hc⟩ := hincomp ⟨i, hi2k⟩ ⟨j, hj2k⟩ h1
    dsimp only at hc
    rcases hc with hsucc | hwrap | hprev
    · exact hj_ne_succ hsucc
    · exact hnot_wrap hwrap
    · omega
  · obtain ⟨_, _, hc⟩ := hincomp ⟨j, hj2k⟩ ⟨i, hi2k⟩ h2
    dsimp only at hc
    rcases hc with hsucc | hwrap | hprev
    · omega
    · omega
    · exact hj_ne_succ hprev

/-- **Upper Bound (`cycleHoleMatrix_bagWidthLe_two`)**:
For every `k ≥ 3`, `cycleHoleMatrix k` admits an explicit `2(k - 1)`-bag path decomposition of
antichain bag-width `2`: bag `b` (`0 ≤ b < 2(k - 1)`, with `s = b / 2 + 1` and
`a = if b % 2 = 0 then s - 1 else s`) is the union of two 4-element chains
`C₁ = {∅, {0}, {k - 1, 0}, Fin k}` and `C₂(b) = {∅, {a}, {s - 1, s}, Fin k}`. -/
theorem cycleHoleMatrix_bagWidthLe_two {k : Nat} (hk : 3 ≤ k) :
    MatrixBagWidthLe (cycleHoleMatrix k) 2 := by
  classical
  let m := 2 * (k - 1)
  have hm : 0 < m := by omega
  let t := pathTree m hm
  let z0 : Fin k := ⟨0, by omega⟩
  let zk1 : Fin k := ⟨k - 1, by omega⟩
  let inC1 : (Fin k → Bool) → Bool := fun x =>
    decide (x = cycBot k ∨ x = cycSingle z0 ∨ x = cycPair zk1 ∨ x = cycTop k)
  let sOf : Fin m → Fin k := fun b => ⟨b.val / 2 + 1, by omega⟩
  let pOf : Fin m → Fin k := fun b => ⟨b.val / 2, by omega⟩
  let aOf : Fin m → Fin k := fun b => if b.val % 2 = 0 then pOf b else sOf b
  let inC2 : Fin m → (Fin k → Bool) → Bool := fun b x =>
    decide (x = cycBot k ∨ x = cycSingle (aOf b) ∨ x = cycPair (pOf b) ∨ x = cycTop k)
  let bag : Fin m → (Fin k → Bool) → Bool := fun b x => inC1 x || inC2 b x
  -- Show every intent of `cycleHoleMatrix k` occupies a nonempty interval `[lo, hi]` in `pathTree m`!
  have hpair_inj : ∀ u v : Fin k, cycPair u = cycPair v → u = v := by
    intro u v heq
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    have hu : u.val = v.val ∨ u.val = cycNext k v.val := by
      have h1 : cycPair v u = true := by
        rw [← heq]; dsimp only [cycPair]; exact decide_eq_true (.inl rfl)
      exact of_decide_eq_true h1
    let nu : Fin k := ⟨cycNext k u.val, cycNext_lt u.isLt⟩
    have hnu : nu.val = v.val ∨ nu.val = cycNext k v.val := by
      have h1 : cycPair v nu = true := by
        rw [← heq]; dsimp only [cycPair, nu]; exact decide_eq_true (.inr rfl)
      exact of_decide_eq_true h1
    dsimp only [nu] at hnu
    unfold cycNext at hu hnu
    apply Fin.ext
    split at hu <;> split at hnu <;> omega
  have hsingle_inj : ∀ u v : Fin k, cycSingle u = cycSingle v → u = v := by
    intro u v heq
    have h1 : cycSingle v u = true := by rw [← heq]; simp [cycSingle]
    dsimp only [cycSingle] at h1
    exact of_decide_eq_true h1
  have hbot_ne_single : ∀ u : Fin k, cycBot k ≠ cycSingle u := by
    intro u h; have h1 : cycBot k u = true := by rw [h]; simp [cycSingle]
    simp [cycBot] at h1
  have hbot_ne_pair : ∀ u : Fin k, cycBot k ≠ cycPair u := by
    intro u h
    have h1 : cycBot k u = true := by rw [h]; dsimp only [cycPair]; exact decide_eq_true (.inl rfl)
    simp [cycBot] at h1
  have hbot_ne_top : cycBot k ≠ cycTop k := by
    intro h; have h1 : cycBot k z0 = true := by rw [h]; rfl
    simp [cycBot] at h1
  have hsingle_ne_pair : ∀ u v : Fin k, cycSingle u ≠ cycPair v := by
    intro u v h
    have hv_lt := v.isLt
    let nv : Fin k := ⟨cycNext k v.val, cycNext_lt v.isLt⟩
    have h1_b : cycSingle u v = true := by rw [h]; dsimp only [cycPair]; exact decide_eq_true (.inl rfl)
    have h2_b : cycSingle u nv = true := by rw [h]; dsimp only [cycPair, nv]; exact decide_eq_true (.inr rfl)
    dsimp only [cycSingle] at h1_b h2_b
    have h1 : v = u := of_decide_eq_true h1_b
    have h2 : nv = u := of_decide_eq_true h2_b
    have hv : v.val = cycNext k v.val := congrArg Fin.val (h1.trans h2.symm)
    unfold cycNext at hv; split at hv <;> omega
  have hsingle_ne_top : ∀ u : Fin k, cycSingle u ≠ cycTop k := by
    intro u h
    have hu_lt := u.isLt
    let nu : Fin k := ⟨cycNext k u.val, cycNext_lt u.isLt⟩
    have h1_b : cycSingle u nu = true := by rw [h]; rfl
    dsimp only [cycSingle] at h1_b
    have h1 : nu = u := of_decide_eq_true h1_b
    have hv : cycNext k u.val = u.val := congrArg Fin.val h1
    unfold cycNext at hv; split at hv <;> omega
  have hpair_ne_top : ∀ u : Fin k, cycPair u ≠ cycTop k := by
    intro u h
    have hu_lt := u.isLt
    let d : Fin k := ⟨cycNext k (cycNext k u.val), cycNext_lt (cycNext_lt u.isLt)⟩
    have h1 : d.val = u.val ∨ d.val = cycNext k u.val :=
      of_decide_eq_true (by rw [h]; rfl : cycPair u d = true)
    dsimp only [d] at h1; unfold cycNext at h1; split at h1 <;> split at h1 <;> omega
  have hroot_ex : ∀ x : Fin k → Bool, IsIntentOf (cycleHoleMatrix k) x →
      ∃ r : Fin m, Root t (fun b => bag b x = true) r := by
    intro x hx
    rcases (cycleHoleMatrix_isIntentOf_iff hk x).mp hx with rfl | rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨⟨0, hm⟩, root_pathTree_of_interval hm (hi := m - 1) (by omega) (by omega) ?_⟩
      intro b
      have hb_lt := b.isLt
      have htrue : bag b (cycBot k) = true :=
        Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inl rfl)))
      exact ⟨fun _ => ⟨Nat.zero_le _, by omega⟩, fun _ => htrue⟩
    · refine ⟨⟨0, hm⟩, root_pathTree_of_interval hm (hi := m - 1) (by omega) (by omega) ?_⟩
      intro b
      have hb_lt := b.isLt
      have htrue : bag b (cycTop k) = true :=
        Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inr (.inr (.inr rfl)))))
      exact ⟨fun _ => ⟨Nat.zero_le _, by omega⟩, fun _ => htrue⟩
    · have hu_lt := u.isLt
      by_cases hu0 : u.val = 0
      · have huz : u = z0 := Fin.ext hu0
        subst huz
        refine ⟨⟨0, hm⟩, root_pathTree_of_interval hm (hi := m - 1) (by omega) (by omega) ?_⟩
        intro b
        have hb_lt := b.isLt
        have htrue : bag b (cycSingle z0) = true :=
          Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inr (.inl rfl))))
        exact ⟨fun _ => ⟨Nat.zero_le _, by omega⟩, fun _ => htrue⟩
      · by_cases huk1 : u.val = k - 1
        · -- `cycSingle zk1` appears only in bag `m - 1 = 2*k - 3`
          refine ⟨⟨m - 1, by omega⟩,
            root_pathTree_of_interval hm (lo := m - 1) (hi := m - 1) (Nat.le_refl _) (by omega) ?_⟩
          intro b
          have hb_lt := b.isLt
          have not_c1 : inC1 (cycSingle u) = false := by
            dsimp only [inC1]
            apply decide_eq_false
            rintro (h1 | h2 | h3 | h4)
            · exact hbot_ne_single u h1.symm
            · exact hu0 (congrArg Fin.val (hsingle_inj u z0 h2))
            · exact hsingle_ne_pair u zk1 h3
            · exact hsingle_ne_top u h4
          dsimp only [bag]
          rw [not_c1, Bool.false_or]
          dsimp only [inC2]
          rw [decide_eq_true_eq]
          constructor
          · rintro (h1 | h2 | h3 | h4)
            · exact absurd h1.symm (hbot_ne_single u)
            · have hau : (aOf b).val = u.val := congrArg Fin.val (hsingle_inj u (aOf b) h2).symm
              dsimp only [aOf] at hau
              split at hau
              · simp only [pOf] at hau; omega
              · simp only [sOf] at hau; omega
            · exact absurd h3 (hsingle_ne_pair u _)
            · exact absurd h4 (hsingle_ne_top u)
          · intro ⟨h1, h2⟩
            right; left
            apply congrArg cycSingle (Fin.ext ?_)
            dsimp only [aOf]
            split
            · simp only [pOf]; omega
            · simp only [sOf]; omega
        · -- `1 ≤ u.val ≤ k - 2`: `cycSingle u` appears in `[2*u.val - 1, 2*u.val]`!
          refine ⟨⟨2 * u.val - 1, by omega⟩,
            root_pathTree_of_interval hm (lo := 2 * u.val - 1) (hi := 2 * u.val) (by omega) (by omega) ?_⟩
          intro b
          have hb_lt := b.isLt
          have not_c1 : inC1 (cycSingle u) = false := by
            dsimp only [inC1]
            apply decide_eq_false
            rintro (h1 | h2 | h3 | h4)
            · exact hbot_ne_single u h1.symm
            · exact hu0 (congrArg Fin.val (hsingle_inj u z0 h2))
            · exact hsingle_ne_pair u zk1 h3
            · exact hsingle_ne_top u h4
          dsimp only [bag]
          rw [not_c1, Bool.false_or]
          dsimp only [inC2]
          rw [decide_eq_true_eq]
          constructor
          · rintro (h1 | h2 | h3 | h4)
            · exact absurd h1.symm (hbot_ne_single u)
            · have hau : (aOf b).val = u.val := congrArg Fin.val (hsingle_inj u (aOf b) h2).symm
              dsimp only [aOf] at hau
              split at hau
              · simp only [pOf] at hau; omega
              · simp only [sOf] at hau; omega
            · exact absurd h3 (hsingle_ne_pair u _)
            · exact absurd h4 (hsingle_ne_top u)
          · intro ⟨h1, h2⟩
            right; left
            apply congrArg cycSingle (Fin.ext ?_)
            dsimp only [aOf]
            split
            · simp only [pOf]; omega
            · simp only [sOf]; omega
    · have hu_lt := u.isLt
      by_cases huk1 : u.val = k - 1
      · have huz : u = zk1 := Fin.ext huk1
        subst huz
        refine ⟨⟨0, hm⟩, root_pathTree_of_interval hm (hi := m - 1) (by omega) (by omega) ?_⟩
        intro b
        have hb_lt := b.isLt
        have htrue : bag b (cycPair zk1) = true :=
          Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inr (.inr (.inl rfl)))))
        exact ⟨fun _ => ⟨Nat.zero_le _, by omega⟩, fun _ => htrue⟩
      · -- `0 ≤ u.val ≤ k - 2`: `cycPair u` appears in `[2*u.val, 2*u.val + 1]`!
        refine ⟨⟨2 * u.val, by omega⟩,
          root_pathTree_of_interval hm (lo := 2 * u.val) (hi := 2 * u.val + 1) (by omega) (by omega) ?_⟩
        intro b
        have hb_lt := b.isLt
        have not_c1 : inC1 (cycPair u) = false := by
          dsimp only [inC1]
          apply decide_eq_false
          rintro (h1 | h2 | h3 | h4)
          · exact hbot_ne_pair u h1.symm
          · exact hsingle_ne_pair z0 u h2.symm
          · exact huk1 (congrArg Fin.val (hpair_inj u zk1 h3))
          · exact hpair_ne_top u h4
        dsimp only [bag]
        rw [not_c1, Bool.false_or]
        dsimp only [inC2]
        rw [decide_eq_true_eq]
        constructor
        · rintro (h1 | h2 | h3 | h4)
          · exact absurd h1.symm (hbot_ne_pair u)
          · exact absurd h2.symm (hsingle_ne_pair _ u)
          · have hpu : (pOf b).val = u.val := congrArg Fin.val (hpair_inj u (pOf b) h3).symm
            simp only [pOf] at hpu
            omega
          · exact absurd h4 (hpair_ne_top u)
        · intro ⟨h1, h2⟩
          right; right; left
          apply congrArg cycPair (Fin.ext ?_)
          simp only [pOf]
          omega
  let rootOf : (Fin k → Bool) → Fin m := fun x =>
    if hx : IsIntentOf (cycleHoleMatrix k) x then Classical.choose (hroot_ex x hx)
    else ⟨0, hm⟩
  refine ⟨m, t, bag, rootOf, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [rootOf]
    rw [dif_pos hx]
    exact Classical.choose_spec (hroot_ex x hx)
  · intro x y hcov
    have hx := hcov.1
    have hy := hcov.2.1
    obtain ⟨hsub_xy, hne_xy⟩ := hcov.2.2.1
    have hno := hcov.2.2.2
    -- Notice: every bag contains BOTH `cycBot k` and `cycTop k`!
    have hbot_all : ∀ b : Fin m, bag b (cycBot k) = true :=
      fun b => Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inl rfl)))
    have htop_all : ∀ b : Fin m, bag b (cycTop k) = true :=
      fun b => Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inr (.inr (.inr rfl)))))
    rcases (cycleHoleMatrix_isIntentOf_iff hk x).mp hx with rfl | rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · -- `x = cycBot k`: pick `b = rootOf y`!
      have hry : bag (rootOf y) y = true := by
        dsimp only [rootOf]; rw [dif_pos hy]; exact (Classical.choose_spec (hroot_ex y hy)).mem
      exact ⟨rootOf y, hbot_all (rootOf y), hry⟩
    · -- `x = cycTop k`: impossible since `x ⊂ y`
      exfalso
      apply hne_xy
      funext j
      exact (hsub_xy j rfl).symm
    · -- `x = cycSingle u`
      rcases (cycleHoleMatrix_isIntentOf_iff hk y).mp hy with rfl | rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩
      · have hf := hsub_xy u (by simp [cycSingle]); simp [cycBot] at hf
      · -- `cycSingle u ≺ cycTop k` is impossible since `cycPair u` lies strictly between them!
        exfalso
        refine hno (cycPair u) (cycPair_isIntent u) ⟨?_, ?_, hpair_ne_top u⟩
        · exact (cycSingle_strictSub_cycPair_iff hk u u).mpr (.inl rfl)
        · exact fun _ _ => rfl
      · have huv_b := hsub_xy u (by simp [cycSingle])
        dsimp only [cycSingle] at huv_b
        have huv : u = v := of_decide_eq_true huv_b
        exact absurd (congrArg cycSingle huv) hne_xy
      · -- `cycSingle u ≺ cycPair v`: `u.val = v.val ∨ u.val = cycNext k v.val`!
        have hv_lt := v.isLt
        have hmem : u.val = v.val ∨ u.val = cycNext k v.val :=
          (cycSingle_strictSub_cycPair_iff hk u v).mp ⟨hsub_xy, hne_xy⟩
        by_cases hvk1 : v.val = k - 1
        · have hvz : v = zk1 := Fin.ext hvk1
          subst hvz
          rcases hmem with hu_k1 | hu_0
          · -- `u = k - 1`: bag `m - 1 = 2k - 3` has `cycPair zk1` (in `C₁`) AND `cycSingle zk1` (in `C₂`)!
            let b : Fin m := ⟨m - 1, by omega⟩
            refine ⟨b, Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (.inr (.inl ?_)))),
              Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inr (.inr (.inl rfl)))))⟩
            apply congrArg cycSingle (Fin.ext ?_)
            dsimp only [aOf, b]
            split
            · simp only [pOf]; omega
            · simp only [sOf]; omega
          · -- `u = 0`: `u = z0`, bag `0` has both in `C₁`!
            have hnx_k1 : cycNext k (k - 1) = 0 := by unfold cycNext; split <;> omega
            have huz : u = z0 := Fin.ext (hu_0.trans hnx_k1)
            subst huz
            exact ⟨⟨0, hm⟩,
              Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inr (.inl rfl)))),
              Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inr (.inr (.inl rfl)))))⟩
        · -- `v.val ≤ k - 2`: `cycNext k v.val = v.val + 1`!
          have hnx_v : cycNext k v.val = v.val + 1 := by unfold cycNext; split <;> omega
          rcases hmem with huv | huv1
          · -- `u = v`: bag `2 * v.val` has `aOf b = v` and `pOf b = v`, so BOTH in `C₂(b)`!
            let b : Fin m := ⟨2 * v.val, by omega⟩
            have hp : pOf b = v := Fin.ext (by simp only [pOf, b]; omega)
            have ha : aOf b = u := Fin.ext (by
              dsimp only [aOf, b]; split
              · simp only [pOf]; omega
              · simp only [sOf]; omega)
            exact ⟨b,
              Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (.inr (.inl (congrArg cycSingle ha.symm))))),
              Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (.inr (.inr (.inl (congrArg cycPair hp.symm))))))⟩
          · -- `u = v + 1`: bag `2 * v.val + 1` has `aOf b = v + 1 = u` and `pOf b = v`, BOTH in `C₂(b)`!
            let b : Fin m := ⟨2 * v.val + 1, by omega⟩
            have hp : pOf b = v := Fin.ext (by simp only [pOf, b]; omega)
            have ha : aOf b = u := Fin.ext (by
              dsimp only [aOf, b]; split
              · simp only [pOf]; omega
              · simp only [sOf]; omega)
            exact ⟨b,
              Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (.inr (.inl (congrArg cycSingle ha.symm))))),
              Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (.inr (.inr (.inl (congrArg cycPair hp.symm))))))⟩
    · -- `x = cycPair u`: since `x ⊂ y` and `y` is an intent, `y = cycTop k`, covered in `rootOf x`!
      have hu_lt := u.isLt
      rcases (cycleHoleMatrix_isIntentOf_iff hk y).mp hy with rfl | rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩
      · have hf := hsub_xy u (by dsimp only [cycPair]; exact decide_eq_true (.inl rfl))
        simp [cycBot] at hf
      · have hrx : bag (rootOf (cycPair u)) (cycPair u) = true := by
          dsimp only [rootOf]; rw [dif_pos hx]; exact (Classical.choose_spec (hroot_ex _ hx)).mem
        exact ⟨rootOf (cycPair u), hrx, htop_all _⟩
      · exfalso
        let nu : Fin k := ⟨cycNext k u.val, cycNext_lt u.isLt⟩
        have h1_b := hsub_xy u (by dsimp only [cycPair]; exact decide_eq_true (.inl rfl))
        have h2_b := hsub_xy nu (by dsimp only [cycPair, nu]; exact decide_eq_true (.inr rfl))
        dsimp only [cycSingle] at h1_b h2_b
        have h1 : u = v := of_decide_eq_true h1_b
        have h2 : nu = v := of_decide_eq_true h2_b
        have hv : u.val = cycNext k u.val := congrArg Fin.val (h1.trans h2.symm)
        unfold cycNext at hv; split at hv <;> omega
      · exfalso
        have hv_lt := v.isLt
        have h1 : u.val = v.val ∨ u.val = cycNext k v.val :=
          of_decide_eq_true (hsub_xy u (by dsimp only [cycPair]; exact decide_eq_true (.inl rfl)))
        let nu : Fin k := ⟨cycNext k u.val, cycNext_lt u.isLt⟩
        have h2 : nu.val = v.val ∨ nu.val = cycNext k v.val :=
          of_decide_eq_true (hsub_xy nu (by dsimp only [cycPair, nu]; exact decide_eq_true (.inr rfl)))
        have huv : u = v := by
          dsimp only [nu] at h2; unfold cycNext at h1 h2; apply Fin.ext
          split at h1 <;> split at h2 <;> omega
        exact hne_xy (congrArg cycPair huv)
  · -- Antichain bound `≤ 2` via 2-chain cover `(C₁, C₂(b))`!
    intro b
    have hb_lt := b.isLt
    let C : Fin 2 → (Fin k → Bool) → Bool := fun c x =>
      if c.val = 0 then inC1 x else inC2 b x
    apply bagAntichainLe_of_chainCover (P := IsIntentOf (cycleHoleMatrix k))
      (sub := BoolSub) (B := bag b) (w := 2) (fun c x => C c x = true)
    · intro c x y hcx hcy
      have h4chain : ∀ (u p : Fin k), (u.val = p.val ∨ u.val = cycNext k p.val) →
          ∀ X Y : Fin k → Bool,
          (X = cycBot k ∨ X = cycSingle u ∨ X = cycPair p ∨ X = cycTop k) →
          (Y = cycBot k ∨ Y = cycSingle u ∨ Y = cycPair p ∨ Y = cycTop k) →
          BoolSub X Y ∨ BoolSub Y X := by
        intro u p hup X Y hX hY
        have hbot_sub : ∀ Z : Fin k → Bool, BoolSub (cycBot k) Z := fun _ _ h => nomatch h
        have hsub_top : ∀ Z : Fin k → Bool, BoolSub Z (cycTop k) := fun _ _ _ => rfl
        have hsing_pair : BoolSub (cycSingle u) (cycPair p) := by
          intro j hj
          dsimp only [cycSingle] at hj
          have hju : j = u := of_decide_eq_true hj
          subst hju
          exact decide_eq_true hup
        rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
        · exact .inl (boolSub_refl _)
        · exact .inl (hbot_sub _)
        · exact .inl (hbot_sub _)
        · exact .inl (hbot_sub _)
        · exact .inr (hbot_sub _)
        · exact .inl (boolSub_refl _)
        · exact .inl hsing_pair
        · exact .inl (hsub_top _)
        · exact .inr (hbot_sub _)
        · exact .inr hsing_pair
        · exact .inl (boolSub_refl _)
        · exact .inl (hsub_top _)
        · exact .inr (hbot_sub _)
        · exact .inr (hsub_top _)
        · exact .inr (hsub_top _)
        · exact .inl (boolSub_refl _)
      dsimp only [C] at hcx hcy
      by_cases hc0 : c.val = 0
      · rw [if_pos hc0] at hcx hcy
        apply h4chain z0 zk1 (.inr (by dsimp only [z0, zk1]; unfold cycNext; split <;> omega))
          x y (of_decide_eq_true hcx) (of_decide_eq_true hcy)
      · rw [if_neg hc0] at hcx hcy
        have ha_in_p : (aOf b).val = (pOf b).val ∨ (aOf b).val = cycNext k (pOf b).val := by
          dsimp only [aOf]
          split
          · left; rfl
          · right; simp only [sOf, pOf]; unfold cycNext; split <;> omega
        exact h4chain (aOf b) (pOf b) ha_in_p x y (of_decide_eq_true hcx) (of_decide_eq_true hcy)
    · intro x _ hbx
      rcases Bool.or_eq_true_iff.mp hbx with h1 | h2
      · exact ⟨⟨0, by decide⟩, h1⟩
      · exact ⟨⟨1, by decide⟩, h2⟩

/-- **Exact Antichain Bag-Width `2` of Induced Even Cycles (`cycleHoleMatrix_exact_bagWidth_two`)**:
Every cyclic `2k`-hole matrix (`k ≥ 3`) has exact antichain bag-width `2`. -/
theorem cycleHoleMatrix_exact_bagWidth_two {k : Nat} (hk : 3 ≤ k) :
    MatrixBagWidthLe (cycleHoleMatrix k) 2 ∧ ¬ MatrixBagWidthLe (cycleHoleMatrix k) 1 := by
  refine ⟨cycleHoleMatrix_bagWidthLe_two hk, ?_⟩
  rw [matrixBagWidthLe_one_iff]
  exact cycleHoleMatrix_not_chainBags hk

/-- **Universal Chordal-Bipartite Necessity (`matrixChainBags_imp_chordalBipartite`,
Theorem 1(`⇒`) of `chain-bags.tex`)**:
Every binary matrix `A : Fin nR → Fin nC → Bool` admitting chain bags (`MatrixChainBags A`,
i.e. `MatrixBagWidthLe A 1`) is chordal bipartite (`ChordalBipartite A`). -/
theorem matrixChainBags_imp_chordalBipartite {nR nC : Nat}
    {A : Fin nR → Fin nC → Bool} (hcb : MatrixChainBags A) :
    ChordalBipartite A := by
  intro k r c hk hhole
  have hA1 : MatrixBagWidthLe A 1 := (matrixBagWidthLe_one_iff A).mpr hcb
  let rMap : Fin k → Fin nR := fun i => r i.val
  let cMap : Fin k → Fin nC := fun j => c j.val
  have hproj : ∀ (i : Fin k) (j : Fin k), cycleHoleMatrix k i j = A (rMap i) (cMap j) := by
    intro i j
    dsimp only [cycleHoleMatrix, rMap, cMap]
    rw [np_cycNext_eq_pi_cycNext]
    exact Bool.eq_iff_iff.mpr (Iff.trans decide_eq_true_iff (hhole.2 i.val j.val i.isLt j.isLt).symm)
  have hcyc1 : MatrixBagWidthLe (cycleHoleMatrix k) 1 :=
    matrixProjection_matrixBagWidthLe rMap cMap hproj hA1
  exact (cycleHoleMatrix_exact_bagWidth_two hk).2 hcyc1

/-! ### 3B. Nest-Point Column/Row Elimination & Exact Bag-Width `2` of `gammaFreeWitness6` -/

/-- The coordinatewise intersection `rowAnd x y` of two intents of `A` is again an intent of `A`. -/
theorem rowAnd_isIntentOf {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    {x y : Fin nC → Bool} (hx : IsIntentOf A x) (hy : IsIntentOf A y) :
    IsIntentOf A (rowAnd x y) := by
  obtain ⟨S₁, hS₁, rfl⟩ := hx
  obtain ⟨S₂, hS₂, rfl⟩ := hy
  refine ⟨S₁ ++ S₂, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hS₁ r h1
    · exact hS₂ r h2
  · funext c
    apply Bool.eq_iff_iff.mpr
    rw [foldRowAnd_eq_true_iff]
    dsimp only [rowAnd]
    rw [Bool.and_eq_true_iff, foldRowAnd_eq_true_iff, foldRowAnd_eq_true_iff]
    constructor
    · rintro ⟨_, hall⟩
      exact ⟨⟨rfl, fun r hr => hall r (List.mem_append.mpr (.inl hr))⟩,
             ⟨rfl, fun r hr => hall r (List.mem_append.mpr (.inr hr))⟩⟩
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      refine ⟨rfl, fun r hr => ?_⟩
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact h1 r hr1
      · exact h2 r hr2

/-- **Order-Reflecting Bag Transfer (`bagAntichainLe_of_orderReflecting`)**:
If `π : α → β` maps `P ∩ B` into `Q ∩ B'` and reflects `sub₂` back to `sub₁` on `P ∩ B`, then
`BagAntichainLe Q sub₂ B' w` implies `BagAntichainLe P sub₁ B w`. -/
theorem bagAntichainLe_of_orderReflecting {α β : Type}
    {P : α → Prop} {Q : β → Prop}
    {sub₁ : α → α → Prop} {sub₂ : β → β → Prop}
    {B : α → Bool} {B' : β → Bool} {w : Nat}
    (π : α → β)
    (hQ : ∀ x, P x → B x = true → Q (π x))
    (hB' : ∀ x, P x → B x = true → B' (π x) = true)
    (hrefl : ∀ x₁ x₂, P x₁ → P x₂ → B x₁ = true → B x₂ = true →
      sub₂ (π x₁) (π x₂) → sub₁ x₁ x₂)
    (hanti' : BagAntichainLe Q sub₂ B' w) :
    BagAntichainLe P sub₁ B w := by
  intro f hf
  obtain ⟨i, j, hij, hsub⟩ := hanti' (fun i => π (f i))
    (fun i => ⟨hQ (f i) (hf i).1 (hf i).2, hB' (f i) (hf i).1 (hf i).2⟩)
  exact ⟨i, j, hij, hrefl (f i) (f j) (hf i).1 (hf j).1 (hf i).2 (hf j).2 hsub⟩

/-- Column `v₀ : Fin nC` is a **column nest point** of `A` if the rows of `A` containing `v₀`
are pairwise comparable under `BoolSub`. -/
def IsColNestPoint {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (v₀ : Fin nC) : Prop :=
  ∀ i₁ i₂ : Fin nR, A i₁ v₀ = true → A i₂ v₀ = true →
    BoolSub (A i₁) (A i₂) ∨ BoolSub (A i₂) (A i₁)

/-- For a column nest point `v₀` of `A`, all intents `x` of `A` with `x v₀ = true` form a
single chain under `BoolSub`. -/
theorem colNestPoint_intents_chain {nR nC : Nat} {A : Fin nR → Fin nC → Bool} {v₀ : Fin nC}
    (hnest : IsColNestPoint A v₀) :
    ∀ x y : Fin nC → Bool, IsIntentOf A x → IsIntentOf A y →
      x v₀ = true → y v₀ = true → BoolSub x y ∨ BoolSub y x := by
  -- Every intent `x` with `x v₀ = true` is either `fun _ => true` or equals one of the rows `A i`
  -- with `A i v₀ = true` (since the intersection of a nonempty subset of a chain is its minimum).
  have hmin : ∀ x : Fin nC → Bool, IsIntentOf A x → x v₀ = true →
      (x = fun _ => true) ∨ ∃ i : Fin nR, A i v₀ = true ∧ x = A i := by
    rintro _ ⟨S, hS, rfl⟩ hv₀
    obtain ⟨_, hall_v₀⟩ := (foldRowAnd_eq_true_iff S (fun _ => true) v₀).mp hv₀
    suffices ∀ L : List (Fin nC → Bool),
        (∀ r ∈ L, ∃ i : Fin nR, A i v₀ = true ∧ r = A i) →
        ∀ acc : Fin nC → Bool,
          ((acc = fun _ => true) ∨ ∃ i : Fin nR, A i v₀ = true ∧ acc = A i) →
          ((foldRowAnd acc L = fun _ => true) ∨
            ∃ i : Fin nR, A i v₀ = true ∧ foldRowAnd acc L = A i) by
      apply this S _ (fun _ => true) (.inl rfl)
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS r hr)
      exact ⟨i, hall_v₀ (A i) hr, rfl⟩
    intro L hL acc hacc
    induction L generalizing acc with
    | nil => exact hacc
    | cons r rs ih =>
      obtain ⟨i₂, hi₂_v₀, rfl⟩ := hL r List.mem_cons_self
      apply ih (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')) (rowAnd acc (A i₂))
      rcases hacc with rfl | ⟨i₁, hi₁_v₀, rfl⟩
      · right
        refine ⟨i₂, hi₂_v₀, ?_⟩
        funext j; simp [rowAnd]
      · rcases hnest i₁ i₂ hi₁_v₀ hi₂_v₀ with h12 | h21
        · right
          refine ⟨i₁, hi₁_v₀, ?_⟩
          funext j
          dsimp only [rowAnd]
          by_cases h1 : A i₁ j = true
          · simp [h1, h12 j h1]
          · simp [h1]
        · right
          refine ⟨i₂, hi₂_v₀, ?_⟩
          funext j
          dsimp only [rowAnd]
          by_cases h2 : A i₂ j = true
          · simp [h2, h21 j h2]
          · simp [h2]
  intro x y hx hy hxv₀ hyv₀
  rcases hmin x hx hxv₀ with rfl | ⟨i₁, hi₁, rfl⟩ <;>
    rcases hmin y hy hyv₀ with rfl | ⟨i₂, hi₂, rfl⟩
  · exact .inl (boolSub_refl _)
  · exact .inr (fun _ _ => rfl)
  · exact .inl (fun _ _ => rfl)
  · exact hnest i₁ i₂ hi₁ hi₂

/-- **Nest-Point Column Elimination Step Bound (`nestPoint_matrixBagWidthLe_succ`)**:
Let `v₀ : Fin nC` be a column nest point of `A : Fin nR → Fin nC → Bool`, and let
`emb : Fin nC' → Fin nC` enumerate the remaining columns (`∀ j, emb j ≠ v₀` and
`∀ c, c = v₀ ∨ ∃ j, emb j = c`). Then deleting column `v₀` lowers antichain bag-width by at
most `1`:
`MatrixBagWidthLe (fun i j => A i (emb j)) w → MatrixBagWidthLe A (w + 1)`. -/
theorem nestPoint_matrixBagWidthLe_succ {nR nC nC' w : Nat}
    {A : Fin nR → Fin nC → Bool} {v₀ : Fin nC} (hnest : IsColNestPoint A v₀)
    (emb : Fin nC' → Fin nC)
    (_hemb_ne : ∀ j : Fin nC', emb j ≠ v₀)
    (hemb_surj : ∀ c : Fin nC, c = v₀ ∨ ∃ j : Fin nC', emb j = c)
    (hdel : MatrixBagWidthLe (fun i j => A i (emb j)) w) :
    MatrixBagWidthLe A (w + 1) := by
  classical
  let A' : Fin nR → Fin nC' → Bool := fun i j => A i (emb j)
  obtain ⟨m, t, bag', rootOf', hroot', hcov', hanti'⟩ := hdel
  let proj : (Fin nC → Bool) → (Fin nC' → Bool) := fun x j => x (emb j)
  have hproj_fold : ∀ (acc : Fin nC → Bool) (S : List (Fin nC → Bool)),
      proj (foldRowAnd acc S) = foldRowAnd (proj acc) (S.map proj) := by
    intro acc S
    induction S generalizing acc with
    | nil => rfl
    | cons r rs ih =>
      dsimp only [foldRowAnd, List.map_cons]
      have h1 : proj (rowAnd acc r) = rowAnd (proj acc) (proj r) := rfl
      rw [← h1]
      exact ih (rowAnd acc r)
  have hproj_intent : ∀ x : Fin nC → Bool, IsIntentOf A x → IsIntentOf A' (proj x) := by
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨S.map proj, ?_, (hproj_fold (fun _ => true) S).symm⟩
    intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hS r hr)
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hlift_intent : ∀ z' : Fin nC' → Bool, IsIntentOf A' z' →
      ∃ z₀ : Fin nC → Bool, IsIntentOf A z₀ ∧ proj z₀ = z' := by
    rintro _ ⟨S', hS', rfl⟩
    -- Pull back each row in `S'` to a row index `i : Fin nR` of `A`
    have hidx : ∀ r' ∈ S', ∃ i : Fin nR, proj (A i) = r' := by
      intro r' hr'
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS' r' hr')
      exact ⟨i, rfl⟩
    let pickRow : (Fin nC' → Bool) → (Fin nC → Bool) := fun r' =>
      if h : ∃ i : Fin nR, proj (A i) = r' then A (Classical.choose h) else fun _ => true
    let S₀ : List (Fin nC → Bool) := S'.map pickRow
    refine ⟨foldRowAnd (fun _ => true) S₀, ⟨S₀, ?_, rfl⟩, ?_⟩
    · intro r₀ hr₀
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr₀
      have hex := hidx r' hr'
      dsimp only [pickRow]
      rw [dif_pos hex]
      exact List.mem_map.mpr ⟨Classical.choose hex, mem_finList _, rfl⟩
    · rw [hproj_fold]
      have hmap_eq : S₀.map proj = S' := by
        dsimp only [S₀]
        rw [List.map_map]
        clear hS' S₀
        induction S' with
        | nil => rfl
        | cons x xs ih =>
          have hex := hidx x List.mem_cons_self
          have hx_eq : (proj ∘ pickRow) x = x := by
            dsimp only [Function.comp, pickRow]
            rw [dif_pos hex]
            exact Classical.choose_spec hex
          rw [List.map_cons, hx_eq, ih (fun y hy => hidx y (List.mem_cons_of_mem _ hy))]
      rw [hmap_eq]
  have hsub_false_iff : ∀ x y : Fin nC → Bool, x v₀ = false → y v₀ = false →
      (BoolSub (proj x) (proj y) ↔ BoolSub x y) := by
    intro x y hxv₀ hyv₀
    constructor
    · intro hsub c hc
      rcases hemb_surj c with rfl | ⟨j, rfl⟩
      · rw [hxv₀] at hc; nomatch hc
      · exact hsub j hc
    · intro hsub j hj
      exact hsub (emb j) hj
  have hinj_false : ∀ x y : Fin nC → Bool, x v₀ = false → y v₀ = false →
      proj x = proj y → x = y := by
    intro x y hxv₀ hyv₀ heq
    funext c
    rcases hemb_surj c with rfl | ⟨j, rfl⟩
    · exact hxv₀.trans hyv₀.symm
    · exact congrFun heq j
  let bagFalse : Fin m → (Fin nC → Bool) → Bool := fun b x => (!x v₀) && bag' b (proj x)
  let bag : Fin m → (Fin nC → Bool) → Bool := fun b x => bagFalse b x || x v₀
  have hbag_eq : ∀ (b : Fin m) (x : Fin nC → Bool), bag b x = (x v₀ || bag' b (proj x)) := by
    intro b x
    dsimp only [bag, bagFalse]
    cases x v₀ <;> simp
  let rootOf : (Fin nC → Bool) → Fin m := fun x =>
    if x v₀ then t.root else rootOf' (proj x)
  refine ⟨m, t, bag, rootOf, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [rootOf]
    by_cases hxv₀ : x v₀ = true
    · rw [if_pos hxv₀]
      have hpred : (fun b => bag b x = true) = (fun _ => True) := by
        funext b; simp [hbag_eq, hxv₀]
      rw [hpred]
      exact root_all_at_tree_root t
    · rw [if_neg hxv₀]
      have hxf : x v₀ = false := Bool.eq_false_iff.mpr hxv₀
      have hpred : (fun b => bag b x = true) = (fun b => bag' b (proj x) = true) := by
        funext b; simp [hbag_eq, hxf]
      rw [hpred]
      exact hroot' (proj x) (hproj_intent x hx)
  · intro x y hcovA
    have hxA := hcovA.1
    have hyA := hcovA.2.1
    obtain ⟨hsub_xy, hne_xy⟩ := hcovA.2.2.1
    have hnoA := hcovA.2.2.2
    by_cases hyv₀ : y v₀ = true
    · by_cases hxv₀ : x v₀ = true
      · exact ⟨t.root, by simp [hbag_eq, hxv₀], by simp [hbag_eq, hyv₀]⟩
      · have hxf : x v₀ = false := Bool.eq_false_iff.mpr hxv₀
        let rx := rootOf' (proj x)
        have hmem_rx : bag' rx (proj x) = true := (hroot' (proj x) (hproj_intent x hxA)).mem
        exact ⟨rx, by simp [hbag_eq, hxf, hmem_rx], by simp [hbag_eq, hyv₀]⟩
    · have hyf : y v₀ = false := Bool.eq_false_iff.mpr hyv₀
      have hxf : x v₀ = false := by
        cases h : x v₀ with
        | false => rfl
        | true => rw [hsub_xy v₀ h] at hyf; nomatch hyf
      -- Prove `IsIntentCover A' (proj x) (proj y)` directly!
      have hcov'xy : IsIntentCover A' (proj x) (proj y) := by
        refine ⟨hproj_intent x hxA, hproj_intent y hyA, ?_, ?_⟩
        · refine ⟨(hsub_false_iff x y hxf hyf).mpr hsub_xy, ?_⟩
          intro heq
          exact hne_xy (hinj_false x y hxf hyf heq)
        · intro z' hz' ⟨⟨hsub_xz', hne_xz'⟩, ⟨hsub_z'y, hne_z'y⟩⟩
          obtain ⟨z₀, hz₀A, rfl⟩ := hlift_intent z' hz'
          let w_mid := rowAnd z₀ y
          have hwA : IsIntentOf A w_mid := rowAnd_isIntentOf A hz₀A hyA
          have hw_v₀ : w_mid v₀ = false := by dsimp only [w_mid, rowAnd]; simp [hyf]
          have hproj_w : proj w_mid = proj z₀ := by
            funext j
            dsimp only [proj, w_mid, rowAnd]
            by_cases hj : z₀ (emb j) = true
            · have hyj : y (emb j) = true := hsub_z'y j hj
              simp [hj, hyj]
            · simp [hj]
          have hx_sub_w : BoolSub x w_mid := by
            rw [← hsub_false_iff x w_mid hxf hw_v₀, hproj_w]
            exact hsub_xz'
          have hw_ne_x : x ≠ w_mid := fun heq => hne_xz' (by rw [← hproj_w, heq])
          have hw_sub_y : BoolSub w_mid y := fun c hc => (Bool.and_eq_true_iff.mp hc).2
          have hw_ne_y : w_mid ≠ y := fun heq => hne_z'y (by rw [← hproj_w, heq])
          exact hnoA w_mid hwA ⟨⟨hx_sub_w, hw_ne_x⟩, ⟨hw_sub_y, hw_ne_y⟩⟩
      obtain ⟨b, hbx', hby'⟩ := hcov' (proj x) (proj y) hcov'xy
      exact ⟨b, by simp [hbag_eq, hxf, hbx'], by simp [hbag_eq, hyf, hby']⟩
  · intro b
    have hanti_false : BagAntichainLe (IsIntentOf A) BoolSub (bagFalse b) w := by
      apply bagAntichainLe_of_orderReflecting
        (P := IsIntentOf A) (Q := IsIntentOf A')
        (sub₁ := BoolSub) (sub₂ := BoolSub)
        (B := bagFalse b) (B' := bag' b)
        (π := proj)
      · intro x hx _; exact hproj_intent x hx
      · intro x _ hbx; exact (Bool.and_eq_true_iff.mp hbx).2
      · intro x₁ x₂ _ _ hb1 hb2
        have hf1 : x₁ v₀ = false := by
          have h1 := (Bool.and_eq_true_iff.mp hb1).1
          cases hx : x₁ v₀
          · rfl
          · rw [hx] at h1; nomatch h1
        have hf2 : x₂ v₀ = false := by
          have h2 := (Bool.and_eq_true_iff.mp hb2).1
          cases hx : x₂ v₀
          · rfl
          · rw [hx] at h2; nomatch h2
        exact (hsub_false_iff x₁ x₂ hf1 hf2).mp
      · exact hanti' b
    exact bagAntichainLe_union_chain hanti_false (colNestPoint_intents_chain hnest)
      (fun x _ hbx => Bool.or_eq_true_iff.mp hbx)

/-- Dual Row Nest-Point Step Bound: deleting a row `i₀` whose column neighborhood is comparable
with every intersecting column neighborhood increases antichain bag-width by at most `1`. -/
theorem nestRow_matrixBagWidthLe_succ {nR nR' nC w : Nat}
    {A : Fin nR → Fin nC → Bool} {i₀ : Fin nR}
    (hnest : IsColNestPoint (transposeMatrix A) i₀)
    (emb : Fin nR' → Fin nR)
    (hemb_ne : ∀ i : Fin nR', emb i ≠ i₀)
    (hemb_surj : ∀ r : Fin nR, r = i₀ ∨ ∃ i : Fin nR', emb i = r)
    (hdel : MatrixBagWidthLe (fun i j => A (emb i) j) w) :
    MatrixBagWidthLe A (w + 1) := by
  rw [matrixBagWidthLe_transpose_iff]
  have hdelT : MatrixBagWidthLe (fun j i => (transposeMatrix A) j (emb i)) w :=
    (matrixBagWidthLe_transpose_iff (fun i j => A (emb i) j) w).mp hdel
  exact nestPoint_matrixBagWidthLe_succ hnest emb hemb_ne hemb_surj hdelT

/-- Embedding `[3, 0, 1, 4, 5] : Fin 5 → Fin 6` of the five non-`2` columns of `gammaFreeWitness6`
onto the subdivided claw `subdividedClawTree 1 1 2` (hub `0 ↦ 3`, arm leaves `1 ↦ 0`, `2 ↦ 1`,
and length-`2` arm `3 ↦ 4`, `4 ↦ 5`). -/
def w6SubClawEmb : Fin (1 + 1 + 1 + 2) → Fin 6
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩

/-- **Exact Antichain Bag-Width `2` of the Totally Balanced `6 × 6` Obstruction `W₆`
(`gammaFreeWitness6_exact_bagWidth_two`)**:
`gammaFreeWitness6` is `Γ`-free (totally balanced) and chordal bipartite, has `¬ MatrixChainBags`,
and has exact antichain bag-width `2`, proved structurally by eliminating column nest point `2`
onto `subdividedClawTree 1 1 2`. -/
theorem gammaFreeWitness6_exact_bagWidth_two :
    MatrixBagWidthLe gammaFreeWitness6 2 ∧ ¬ MatrixBagWidthLe gammaFreeWitness6 1 := by
  refine ⟨?_, ?_⟩
  · have hnest2 : IsColNestPoint gammaFreeWitness6 ⟨2, by decide⟩ := by
      have hdec : ∀ i₁ i₂ : Fin 6, gammaFreeWitness6 i₁ ⟨2, by decide⟩ = true →
          gammaFreeWitness6 i₂ ⟨2, by decide⟩ = true →
          (boolSubBool (gammaFreeWitness6 i₁) (gammaFreeWitness6 i₂) = true ∨
           boolSubBool (gammaFreeWitness6 i₂) (gammaFreeWitness6 i₁) = true) := by decide
      intro i₁ i₂ h1 h2
      rcases hdec i₁ i₂ h1 h2 with h | h
      · exact .inl ((boolSubBool_iff _ _).mp h)
      · exact .inr ((boolSubBool_iff _ _).mp h)
    have hsurj2 : ∀ c : Fin 6, c = ⟨2, by decide⟩ ∨ ∃ j : Fin 5, w6SubClawEmb j = c := by
      have hdec : ∀ c : Fin 6, c = ⟨2, by decide⟩ ∨
          (finList 5).any (fun j => decide (w6SubClawEmb j = c)) = true := by decide
      intro c
      rcases hdec c with rfl | h
      · exact .inl rfl
      · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
        exact .inr ⟨j, of_decide_eq_true hj⟩
    apply nestPoint_matrixBagWidthLe_succ hnest2 w6SubClawEmb (by decide) hsurj2
    -- Show `W' := fun i j => gammaFreeWitness6 i (w6SubClawEmb j)` has `MatrixBagWidthLe W' 1`
    -- via `subdividedClaw_rowTreeConvex_dichotomy`!
    let W' : Fin 6 → Fin (1 + 1 + 1 + 2) → Bool := fun i j => gammaFreeWitness6 i (w6SubClawEmb j)
    show MatrixBagWidthLe W' 1
    rw [matrixBagWidthLe_one_iff, ← npMatrixChainBags_iff_piMatrixChainBags]
    have hconv : IsRowTreeConvex W' (subdividedClawTree 1 1 2) := by
      -- For every row `i : Fin 6`, check `Root (subdividedClawTree 1 1 2) (W' i · = true) (rt i)` via `decide`!
      let rtOf : Fin 6 → Fin 5
        | ⟨0, _⟩ => ⟨0, by decide⟩
        | ⟨1, _⟩ => ⟨0, by decide⟩
        | ⟨2, _⟩ => ⟨3, by decide⟩
        | ⟨3, _⟩ => ⟨0, by decide⟩
        | ⟨4, _⟩ => ⟨0, by decide⟩
        | ⟨5, _⟩ => ⟨3, by decide⟩
      have hmem_fin : ∀ i : Fin 6, W' i (rtOf i) = true := by decide
      have habove_fin : ∀ (i : Fin 6) (x : Fin 5), W' i x = true →
          NPCompleteness.anc (subdividedClawTree 1 1 2) (rtOf i) x := by decide
      have hpath_fin : ∀ (i : Fin 6) (x y : Fin 5), W' i x = true →
          NPCompleteness.anc (subdividedClawTree 1 1 2) (rtOf i) y →
          NPCompleteness.anc (subdividedClawTree 1 1 2) y x → W' i y = true := by decide
      intro i
      exact .inr ⟨rtOf i, ⟨hmem_fin i, fun hx => habove_fin i _ hx,
        fun hx hay hyx => hpath_fin i _ _ hx hay hyx⟩⟩
    have hcbW' : NPCompleteness.ChordalBipartite W' := by
      rw [npChordalBipartite_iff_piChordalBipartite]
      intro k r c hk hhole
      have hinj_emb : ∀ j₁ j₂ : Fin 5, w6SubClawEmb j₁ = w6SubClawEmb j₂ → j₁ = j₂ := by
        decide
      exact gammaFreeWitness6_chordalBipartite k r (fun t => w6SubClawEmb (c t)) hk
        ⟨fun a b hab hbk => ⟨(hhole.1 a b hab hbk).1,
          fun heq => (hhole.1 a b hab hbk).2 (hinj_emb _ _ heq)⟩,
         fun a b hak hbk => hhole.2 a b hak hbk⟩
    have hdich := subdividedClaw_rowTreeConvex_dichotomy (a := 1) (b := 1) (c := 2)
      (Nat.le_refl 1) (Nat.le_refl 1) (by decide) W' hconv
    exact hdich.1.mpr (hdich.2.1.mpr hcbW')
  · rw [matrixBagWidthLe_one_iff]
    exact gammaFreeWitness6_not_chainBags

/-! ### 3C. Universal `K_{1,3}` (`starTree 3`) Antichain Bag-Width Bound `≤ 2` -/

/-- All `12` connected subtrees (`∅`, `{0}`, `{1}`, `{2}`, `{3}`, `{0,1}`, `{0,2}`, `{0,3}`,
`{0,1,2}`, `{0,1,3}`, `{0,2,3}`, `{0,1,2,3}`) of `starTree 3` ($K_{1,3}$, hub `0`, leaves `1,2,3`). -/
def universalK13Row : Fin 12 → Fin 4 → Bool
  | ⟨0, _⟩  => fun _ => false
  | ⟨1, _⟩  => fun j => decide (j.val = 0)
  | ⟨2, _⟩  => fun j => decide (j.val = 1)
  | ⟨3, _⟩  => fun j => decide (j.val = 2)
  | ⟨4, _⟩  => fun j => decide (j.val = 3)
  | ⟨5, _⟩  => fun j => decide (j.val = 0 ∨ j.val = 1)
  | ⟨6, _⟩  => fun j => decide (j.val = 0 ∨ j.val = 2)
  | ⟨7, _⟩  => fun j => decide (j.val = 0 ∨ j.val = 3)
  | ⟨8, _⟩  => fun j => decide (j.val = 0 ∨ j.val = 1 ∨ j.val = 2)
  | ⟨9, _⟩  => fun j => decide (j.val = 0 ∨ j.val = 1 ∨ j.val = 3)
  | ⟨10, _⟩ => fun j => decide (j.val = 0 ∨ j.val = 2 ∨ j.val = 3)
  | ⟨11, _⟩ => fun _ => true

/-- Every subset of `Fin 4` that is tree-convex on `starTree 3` equals one of the `12` rows of
`universalK13Row`. -/
theorem exists_universalK13Row_of_treeConvex {r : Fin 4 → Bool}
    (hconv : IsTreeConvexSet (starTree 3) r) :
    ∃ i : Fin 12, universalK13Row i = r := by
  -- Map the 16 Boolean vectors on `Fin 4` to an index `Fin 16`, check which `12` match `universalK13Row`,
  -- and refute `IsTreeConvexSet` on the `4` multi-leaf hub-free vectors!
  let vec16 : Bool → Bool → Bool → Bool → (Fin 4 → Bool) := fun b0 b1 b2 b3 j =>
    match j.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
  have hr_eq : r = vec16 (r ⟨0, by decide⟩) (r ⟨1, by decide⟩) (r ⟨2, by decide⟩) (r ⟨3, by decide⟩) := by
    funext ⟨jv, hj⟩
    match jv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 => omega
  have hcheck : ∀ b0 b1 b2 b3 : Bool,
      ((finList 12).any (fun i => (finList 4).all (fun j => universalK13Row i j == vec16 b0 b1 b2 b3 j)) = true) ∨
      ((vec16 b0 b1 b2 b3 ⟨1, by decide⟩ = true ∨ vec16 b0 b1 b2 b3 ⟨2, by decide⟩ = true) ∧
       (∀ rt : Fin 4, ¬ (vec16 b0 b1 b2 b3 rt = true ∧
          ∀ x : Fin 4, vec16 b0 b1 b2 b3 x = true → NPCompleteness.anc (starTree 3) rt x))) := by
    decide
  rcases hcheck (r ⟨0, by decide⟩) (r ⟨1, by decide⟩) (r ⟨2, by decide⟩) (r ⟨3, by decide⟩) with hok | ⟨hne_emp, hbad⟩
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hok
    refine ⟨i, ?_⟩
    rw [hr_eq]
    funext j
    exact beq_iff_eq.mp ((List.all_eq_true.mp hi) j (mem_finList j))
  · exfalso
    rw [hr_eq] at hconv
    rcases hconv with hemp | ⟨rt, hmem, habove, _⟩
    · rcases hne_emp with h1 | h2
      · have hf := hemp ⟨1, by decide⟩; exact Bool.false_ne_true (hf.symm.trans h1)
      · have hf := hemp ⟨2, by decide⟩; exact Bool.false_ne_true (hf.symm.trans h2)
    · exact hbad rt ⟨hmem, fun x hx => habove hx⟩

private theorem universalK13Row_isIntentOf_iff (x : Fin 4 → Bool) :
    IsIntentOf universalK13Row x ↔ ∃ i : Fin 12, universalK13Row i = x := by
  have hclosed_b : ∀ i₁ i₂ : Fin 12,
      (finList 12).any (fun i₃ =>
        (finList 4).all (fun j => (universalK13Row i₁ j && universalK13Row i₂ j) == universalK13Row i₃ j)) = true := by
    decide
  have hclosed : ∀ i₁ i₂ : Fin 12, ∃ i₃ : Fin 12,
      ∀ j : Fin 4, (universalK13Row i₁ j && universalK13Row i₂ j) = universalK13Row i₃ j := by
    intro i₁ i₂
    obtain ⟨i₃, _, hi₃⟩ := List.any_eq_true.mp (hclosed_b i₁ i₂)
    exact ⟨i₃, fun j => beq_iff_eq.mp ((List.all_eq_true.mp hi₃) j (mem_finList j))⟩
  constructor
  · rintro ⟨S, hS, rfl⟩
    suffices ∀ L : List (Fin 4 → Bool),
        (∀ r ∈ L, ∃ i : Fin 12, universalK13Row i = r) →
        ∀ acc : Fin 4 → Bool, (∃ i : Fin 12, universalK13Row i = acc) →
          ∃ i : Fin 12, universalK13Row i = foldRowAnd acc L by
      apply this S _ (fun _ => true) ⟨⟨11, by decide⟩, rfl⟩
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS r hr)
      exact ⟨i, rfl⟩
    intro L hL acc ⟨i₁, hi₁⟩
    induction L generalizing acc i₁ with
    | nil => exact ⟨i₁, hi₁⟩
    | cons r rs ih =>
      obtain ⟨i₂, rfl⟩ := hL r List.mem_cons_self
      obtain ⟨i₃, hi₃⟩ := hclosed i₁ i₂
      apply ih (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')) (rowAnd acc (universalK13Row i₂)) i₃
      funext j
      dsimp only [rowAnd]
      rw [← hi₁, hi₃ j]
  · rintro ⟨i, rfl⟩
    refine ⟨[universalK13Row i], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hnil
      · exact List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
      · nomatch hnil
    · funext j; simp [foldRowAnd, rowAnd]

/-- Explicit 3-bag path decomposition (`Bag 0 — Bag 1 — Bag 2`) of `universalK13Row` with `2`
chains per bag:
- Bag `0`: `[0, 2, 5, 8, 11]` (`∅ ⊂ {1} ⊂ {0,1} ⊂ {0,1,2} ⊂ ⊤`)
- Bag `1`: `[0, 1, 5, 9, 11] ∪ [0, 3, 6, 8, 11]`
- Bag `2`: `[0, 1, 6, 10, 11] ∪ [0, 4, 7, 9, 11]` -/
private def k13Chain : Fin 3 → Fin 2 → Fin 12 → Bool
  | ⟨0, _⟩, _, i => decide (i.val ∈ ([0, 2, 5, 8, 11] : List Nat))
  | ⟨1, _⟩, ⟨0, _⟩, i => decide (i.val ∈ ([0, 1, 5, 9, 11] : List Nat))
  | ⟨1, _⟩, ⟨1, _⟩, i => decide (i.val ∈ ([0, 3, 6, 8, 11] : List Nat))
  | ⟨2, _⟩, ⟨0, _⟩, i => decide (i.val ∈ ([0, 1, 6, 10, 11] : List Nat))
  | ⟨2, _⟩, ⟨1, _⟩, i => decide (i.val ∈ ([0, 4, 7, 9, 11] : List Nat))

private def k13BagIdx (b : Fin 3) (i : Fin 12) : Bool :=
  k13Chain b ⟨0, by decide⟩ i || k13Chain b ⟨1, by decide⟩ i

private def k13RootIdx : Fin 12 → Fin 3
  | ⟨0, _⟩  => ⟨0, by decide⟩
  | ⟨1, _⟩  => ⟨1, by decide⟩
  | ⟨2, _⟩  => ⟨0, by decide⟩
  | ⟨3, _⟩  => ⟨1, by decide⟩
  | ⟨4, _⟩  => ⟨2, by decide⟩
  | ⟨5, _⟩  => ⟨0, by decide⟩
  | ⟨6, _⟩  => ⟨1, by decide⟩
  | ⟨7, _⟩  => ⟨2, by decide⟩
  | ⟨8, _⟩  => ⟨0, by decide⟩
  | ⟨9, _⟩  => ⟨1, by decide⟩
  | ⟨10, _⟩ => ⟨2, by decide⟩
  | ⟨11, _⟩ => ⟨0, by decide⟩

/-- The `12 × 4` universal subtree matrix `universalK13Row` on `starTree 3` has antichain
bag-width at most `2` via the explicit `3`-bag path decomposition `k13BagIdx`. -/
theorem universalK13Row_bagWidthLe_two :
    MatrixBagWidthLe universalK13Row 2 := by
  let t := pathTree 3 (by decide)
  let eqRow : Fin 12 → (Fin 4 → Bool) → Bool := fun i x =>
    (finList 4).all (fun j => universalK13Row i j == x j)
  have heqRow_iff : ∀ (i : Fin 12) (x : Fin 4 → Bool),
      eqRow i x = true ↔ universalK13Row i = x := by
    intro i x
    dsimp only [eqRow]
    rw [List.all_eq_true]
    constructor
    · intro h; funext j; exact beq_iff_eq.mp (h j (mem_finList j))
    · intro h j _; subst h; exact beq_self_eq_true _
  have hrow_inj : ∀ i₁ i₂ : Fin 12, universalK13Row i₁ = universalK13Row i₂ → i₁ = i₂ := by
    intro i₁ i₂ h
    have h4 : ∀ j : Fin 4, universalK13Row i₁ j = universalK13Row i₂ j := fun j => congrFun h j
    revert i₁ i₂ h4; decide
  let bag : Fin 3 → (Fin 4 → Bool) → Bool := fun b x =>
    (finList 12).any (fun i => eqRow i x && k13BagIdx b i)
  have hbag_row : ∀ (b : Fin 3) (i : Fin 12), bag b (universalK13Row i) = k13BagIdx b i := by
    intro b i
    apply Bool.eq_iff_iff.mpr
    dsimp only [bag]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨i', _, h⟩
      obtain ⟨heq, hb⟩ := Bool.and_eq_true_iff.mp h
      have hii' : i' = i := hrow_inj i' i ((heqRow_iff i' _).mp heq)
      subst hii'; exact hb
    · intro hb
      exact ⟨i, mem_finList i, Bool.and_eq_true_iff.mpr ⟨(heqRow_iff i _).mpr rfl, hb⟩⟩
  let rootOf : (Fin 4 → Bool) → Fin 3 := fun x =>
    match (finList 12).find? (fun i => eqRow i x) with
    | some i => k13RootIdx i
    | none => ⟨0, by decide⟩
  have hrootOf_row : ∀ i : Fin 12, rootOf (universalK13Row i) = k13RootIdx i := by
    intro i
    dsimp only [rootOf]
    cases hfind : (finList 12).find? (fun i' => eqRow i' (universalK13Row i)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind i (mem_finList i)
      exact hnone ((heqRow_iff i _).mpr rfl)
    | some i' =>
      have heq := List.find?_some hfind
      have hii' : i' = i := hrow_inj i' i ((heqRow_iff i' _).mp heq)
      subst hii'; rfl
  -- Finite kernel checks on `Fin 12` and `Fin 3` (`decide`, zero `native_decide`)!
  have hroot_fin : ∀ i : Fin 12,
      k13BagIdx (k13RootIdx i) i = true ∧
      (∀ b : Fin 3, k13BagIdx b i = true → (k13RootIdx i).val ≤ b.val) ∧
      (∀ b y : Fin 3, k13BagIdx b i = true → (k13RootIdx i).val ≤ y.val →
        y.val ≤ b.val → k13BagIdx y i = true) := by decide
  have hsub_dec : ∀ i₁ i₂ : Fin 12,
      BoolSub (universalK13Row i₁) (universalK13Row i₂) ↔
      ((finList 4).all (fun j => !universalK13Row i₁ j || universalK13Row i₂ j) = true) := by
    intro i₁ i₂
    rw [List.all_eq_true]
    constructor
    · intro h j _
      cases h1 : universalK13Row i₁ j <;> simp [h1]
      exact h j h1
    · intro h j hj1
      have hj := h j (mem_finList j)
      simp [hj1] at hj
      exact hj
  have hcov_fin : ∀ i₁ i₂ : Fin 12,
      i₁ ≠ i₂ →
      (finList 4).all (fun j => !universalK13Row i₁ j || universalK13Row i₂ j) = true →
      (∀ i₃ : Fin 12, i₃ ≠ i₁ → i₃ ≠ i₂ →
        ¬ ((finList 4).all (fun j => !universalK13Row i₁ j || universalK13Row i₃ j) = true ∧
           (finList 4).all (fun j => !universalK13Row i₃ j || universalK13Row i₂ j) = true)) →
      (finList 3).any (fun b => k13BagIdx b i₁ && k13BagIdx b i₂) = true := by decide
  have hchain_fin : ∀ (b : Fin 3) (c : Fin 2) (i₁ i₂ : Fin 12),
      k13Chain b c i₁ = true → k13Chain b c i₂ = true →
      (finList 4).all (fun j => !universalK13Row i₁ j || universalK13Row i₂ j) = true ∨
      (finList 4).all (fun j => !universalK13Row i₂ j || universalK13Row i₁ j) = true := by decide
  refine ⟨3, t, bag, rootOf, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := (universalK13Row_isIntentOf_iff x).mp hx
    rw [hrootOf_row i]
    obtain ⟨hmem, habove, hpath⟩ := hroot_fin i
    refine ⟨(hbag_row _ i).trans hmem, ?_, ?_⟩
    · intro b hb
      rw [hbag_row] at hb
      exact (anc_pathTree_iff (by decide) _ _).mpr (habove b hb)
    · intro b y hb hay hyb
      rw [hbag_row] at hb ⊢
      exact hpath b y hb
        ((anc_pathTree_iff (by decide) _ _).mp hay)
        ((anc_pathTree_iff (by decide) _ _).mp hyb)
  · intro x y hcov
    obtain ⟨i₁, rfl⟩ := (universalK13Row_isIntentOf_iff x).mp hcov.1
    obtain ⟨i₂, rfl⟩ := (universalK13Row_isIntentOf_iff y).mp hcov.2.1
    have hne12 : i₁ ≠ i₂ := fun h => hcov.2.2.1.2 (congrArg universalK13Row h)
    have hsub12 := (hsub_dec i₁ i₂).mp hcov.2.2.1.1
    have hany := hcov_fin i₁ i₂ hne12 hsub12 (fun i₃ h31 h32 ⟨hs13, hs32⟩ =>
      hcov.2.2.2 (universalK13Row i₃)
        ((universalK13Row_isIntentOf_iff _).mpr ⟨i₃, rfl⟩)
        ⟨⟨(hsub_dec i₁ i₃).mpr hs13, fun h => h31 (hrow_inj _ _ h.symm)⟩,
         ⟨(hsub_dec i₃ i₂).mpr hs32, fun h => h32 (hrow_inj _ _ h)⟩⟩)
    obtain ⟨b, _, hb12⟩ := List.any_eq_true.mp hany
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb12
    exact ⟨b, (hbag_row b i₁).trans hb1, (hbag_row b i₂).trans hb2⟩
  · intro b
    let C : Fin 2 → (Fin 4 → Bool) → Bool := fun c x =>
      (finList 12).any (fun i => eqRow i x && k13Chain b c i)
    apply bagAntichainLe_of_chainCover (P := IsIntentOf universalK13Row)
      (sub := BoolSub) (B := bag b) (w := 2) (fun c x => C c x = true)
    · intro c x y hcx hcy
      obtain ⟨j₁, _, hj₁⟩ := List.any_eq_true.mp hcx
      obtain ⟨j₂, _, hj₂⟩ := List.any_eq_true.mp hcy
      obtain ⟨heq1, hc1⟩ := Bool.and_eq_true_iff.mp hj₁
      obtain ⟨heq2, hc2⟩ := Bool.and_eq_true_iff.mp hj₂
      have hx1 : universalK13Row j₁ = x := (heqRow_iff j₁ x).mp heq1
      have hy2 : universalK13Row j₂ = y := (heqRow_iff j₂ y).mp heq2
      subst hx1; subst hy2
      rcases hchain_fin b c j₁ j₂ hc1 hc2 with h12 | h21
      · exact .inl ((hsub_dec j₁ j₂).mpr h12)
      · exact .inr ((hsub_dec j₂ j₁).mpr h21)
    · intro x hx hbx
      obtain ⟨i, rfl⟩ := (universalK13Row_isIntentOf_iff x).mp hx
      rw [hbag_row] at hbx
      rcases Bool.or_eq_true_iff.mp hbx with hc0 | hc1
      · refine ⟨⟨0, by decide⟩, ?_⟩
        dsimp only [C]
        exact List.any_eq_true.mpr
          ⟨i, mem_finList i, Bool.and_eq_true_iff.mpr ⟨(heqRow_iff i _).mpr rfl, hc0⟩⟩
      · refine ⟨⟨1, by decide⟩, ?_⟩
        dsimp only [C]
        exact List.any_eq_true.mpr
          ⟨i, mem_finList i, Bool.and_eq_true_iff.mpr ⟨(heqRow_iff i _).mpr rfl, hc1⟩⟩

/-- **Universal `K_{1,3}` Antichain Bag-Width Bound (`k13_rowTreeConvex_bagWidthLe_two`)**:
Every binary matrix `A : Fin nR → Fin 4 → Bool` (with ANY number of rows `nR`) that is
row-tree-convex on the `3`-leaf claw `starTree 3` ($K_{1,3}$) satisfies `MatrixBagWidthLe A 2`. -/
theorem k13_rowTreeConvex_bagWidthLe_two {nR : Nat}
    (A : Fin nR → Fin 4 → Bool) (hconv : IsRowTreeConvex A (starTree 3)) :
    MatrixBagWidthLe A 2 :=
  rowSubfamily_matrixBagWidthLe
    (fun i => (exists_universalK13Row_of_treeConvex (hconv i)).elim (fun i' hi' => ⟨i', hi'.symm⟩))
    universalK13Row_bagWidthLe_two

/-- Dual column-tree-convex `K_{1,3}` bound: every `4 × nC` matrix column-tree-convex on
`starTree 3` has antichain bag-width at most `2`. -/
theorem k13_colTreeConvex_bagWidthLe_two {nC : Nat}
    (A : Fin 4 → Fin nC → Bool) (hconv : IsColTreeConvex A (starTree 3)) :
    MatrixBagWidthLe A 2 := by
  rw [matrixBagWidthLe_transpose_iff]
  exact k13_rowTreeConvex_bagWidthLe_two (transposeMatrix A) hconv

/-- **Sharp `K_{1,3}` Antichain Bag-Width Theorem (`k13_max_bagWidth_exact_two`)**:
Across all row-tree-convex matrices on `starTree 3` ($K_{1,3}$), antichain bag-width never
exceeds `2`, `starCrownMatrix 3` attains width `2` sharply (`¬ MatrixBagWidthLe _ 1`), and
width `1` holds iff `ChordalBipartite A`. -/
theorem k13_max_bagWidth_exact_two :
    (∀ (nR : Nat) (A : Fin nR → Fin 4 → Bool),
      IsRowTreeConvex A (starTree 3) → MatrixBagWidthLe A 2) ∧
    (IsRowTreeConvex (starCrownMatrix 3) (starTree 3) ∧
      MatrixBagWidthLe (starCrownMatrix 3) 2 ∧
      ¬ MatrixBagWidthLe (starCrownMatrix 3) 1) ∧
    (∀ (nR : Nat) (A : Fin nR → Fin 4 → Bool),
      IsRowTreeConvex A (starTree 3) →
      (MatrixBagWidthLe A 1 ↔ ChordalBipartite A)) := by
  refine ⟨fun nR A hconv => k13_rowTreeConvex_bagWidthLe_two A hconv, ?_, ?_⟩
  · refine ⟨starCrownMatrix_rowTreeConvex 3,
      k13_rowTreeConvex_bagWidthLe_two (starCrownMatrix 3) (starCrownMatrix_rowTreeConvex 3), ?_⟩
    rw [matrixBagWidthLe_one_iff, ← npMatrixChainBags_iff_piMatrixChainBags]
    exact starCrownMatrix_three_not_chainBags
  · intro nR A hconv
    rw [matrixBagWidthLe_one_iff, ← npMatrixChainBags_iff_piMatrixChainBags,
        ← npChordalBipartite_iff_piChordalBipartite]
    have hlc : leafCount (starTree 3) ≤ 3 := by
      rw [leafCount_starTree (ℓ := 3) (by decide)]
      exact Nat.le_refl 3
    have hdich := leThreeLeaf_rowTreeConvex_dichotomy A (starTree 3) hconv hlc
    exact hdich.1.trans hdich.2.1

end UniversalNecessityAndBoundedWidth

/-! ## Section 4: All-Width Spine-Lift Invariance (`biStarLift` & `biCombLift`)

We upgrade Step 6's `spineLiftMatrix` (`biStarLift` on diameter-`≤ 2` stars and `biCombLift` on
subcubic `Δ ≤ 3` combs) from `w = 1` to **exact width invariance across all `w : Nat`** and
**exact `ChordalBipartite` invariance**:
1. `MatrixBagWidthLe (spineLiftMatrix isTooth unTooth M) w ↔ MatrixBagWidthLe M w` for ALL `w`,
   giving `biStarLift_matrixBagWidthLe_iff` and `biCombLift_matrixBagWidthLe_iff`.
2. `ChordalBipartite (biStarLift M) ↔ ChordalBipartite M` and
   `ChordalBipartite (biCombLift M) ↔ ChordalBipartite M`.
3. Full `(1,2,3)-SAT` (`Sat123`) reductions to diameter-`2` bi-star-convex and subcubic bi-comb-convex
   `Γ`-free matrices (`sat123_iff_biStarLift_chainBags`, `sat123_iff_biCombLift_chainBags`).
In Section 5, combining `biStarLift_matrixBagWidthLe_iff` and `biCombLift_matrixBagWidthLe_iff`
with `w(A(K_{w,w})) = w` proves that **antichain bag-width is unbounded (`∀ w ≥ 2`) even on
chordal-bipartite diameter-`2` bi-star-convex matrices and even on chordal-bipartite subcubic
(`Δ ≤ 3`) bi-comb-convex matrices**. -/

section SpineLiftWidthInvariance

private theorem foldRowAnd_spineLiftVec_local {nC mC : Nat}
    (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (S : List (Fin nC → Bool)) :
    foldRowAnd (fun _ => true) (S.map (spineLiftVec isTooth unTooth)) =
      spineLiftVec isTooth unTooth (foldRowAnd (fun _ => true) S) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [foldRowAnd_eq_true_iff]
  by_cases hj : isTooth j = true
  · dsimp only [spineLiftVec]
    rw [dif_pos hj, foldRowAnd_eq_true_iff]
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

/-- **All-Width Spine-Lift Invariance (`spineLift_matrixBagWidthLe_iff`)**:
Prepending all-`true` spine columns via `spineLiftMatrix` induces an exact order-isomorphism of
intent posets, preserving `MatrixBagWidthLe _ w` identically for every `w : Nat`. -/
theorem spineLift_matrixBagWidthLe_iff {nR nC mC : Nat}
    (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (emb : Fin nC → Fin mC)
    (hemb_tooth : ∀ k : Fin nC, isTooth (emb k) = true)
    (hun_emb : ∀ k : Fin nC, unTooth (emb k) (hemb_tooth k) = k)
    (M : Fin nR → Fin nC → Bool) (w : Nat) :
    MatrixBagWidthLe (spineLiftMatrix isTooth unTooth M) w ↔ MatrixBagWidthLe M w := by
  let liftV := spineLiftVec isTooth unTooth
  let projV : (Fin mC → Bool) → (Fin nC → Bool) := fun U k => U (emb k)
  let L := spineLiftMatrix isTooth unTooth M
  have hproj_lift : ∀ V : Fin nC → Bool, projV (liftV V) = V := by
    intro V; funext k; dsimp only [projV, liftV, spineLiftVec]; simp [hemb_tooth k, hun_emb k]
  have hlift_inj : ∀ V₁ V₂ : Fin nC → Bool, liftV V₁ = liftV V₂ → V₁ = V₂ := by
    intro V₁ V₂ h; rw [← hproj_lift V₁, ← hproj_lift V₂, h]
  have hsub_iff : ∀ V₁ V₂ : Fin nC → Bool,
      BoolSub (liftV V₁) (liftV V₂) ↔ BoolSub V₁ V₂ := by
    intro V₁ V₂
    constructor
    · intro hsub k hk
      have h1 : liftV V₁ (emb k) = true := by
        dsimp only [liftV, spineLiftVec]; simp [hemb_tooth k, hun_emb k, hk]
      have h2 := hsub (emb k) h1
      dsimp only [liftV, spineLiftVec] at h2
      simpa [hemb_tooth k, hun_emb k] using h2
    · intro hsub j hj
      dsimp only [liftV, spineLiftVec] at hj ⊢
      by_cases htj : isTooth j = true
      · rw [dif_pos htj] at hj ⊢; exact hsub _ hj
      · exact dif_neg htj
  have hstrict_iff : ∀ V₁ V₂ : Fin nC → Bool,
      BoolStrictSub (liftV V₁) (liftV V₂) ↔ BoolStrictSub V₁ V₂ := by
    intro V₁ V₂
    exact ⟨fun ⟨hs, hne⟩ => ⟨(hsub_iff V₁ V₂).mp hs, fun heq => hne (congrArg liftV heq)⟩,
      fun ⟨hs, hne⟩ => ⟨(hsub_iff V₁ V₂).mpr hs, fun heq => hne (hlift_inj V₁ V₂ heq)⟩⟩
  have hint_iff : ∀ U : Fin mC → Bool,
      IsIntentOf L U ↔ ∃ V : Fin nC → Bool, IsIntentOf M V ∧ U = liftV V := by
    intro U
    constructor
    · rintro ⟨S', hS'rows, rfl⟩
      have hpull : ∀ r' ∈ S', ∃ r ∈ (finList nR).map M, r' = liftV r := by
        intro r' hr'
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hS'rows r' hr')
        exact ⟨M i, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
      let S : List (Fin nC → Bool) := S'.map projV
      have hS_sub : S ⊆ (finList nR).map M := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        obtain ⟨r0, hr0, rfl⟩ := hpull r' hr'
        rwa [hproj_lift r0]
      have hmap_eq : S.map liftV = S' := by
        dsimp only [S]
        rw [List.map_map]
        have hid : ∀ r' ∈ S', (liftV ∘ projV) r' = r' := by
          intro r' hr'
          obtain ⟨r0, _, rfl⟩ := hpull r' hr'
          dsimp only [Function.comp]
          rw [hproj_lift r0]
        clear hS'rows hpull hS_sub
        induction S' with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, hid x List.mem_cons_self,
              ih (fun y hy => hid y (List.mem_cons_of_mem x hy))]
      refine ⟨foldRowAnd (fun _ => true) S, ⟨S, hS_sub, rfl⟩, ?_⟩
      dsimp only [liftV]
      rw [← foldRowAnd_spineLiftVec_local isTooth unTooth S]
      exact congrArg (foldRowAnd (fun _ => true)) hmap_eq.symm
    · rintro ⟨V, ⟨S, hSrows, rfl⟩, rfl⟩
      refine ⟨S.map liftV, ?_, foldRowAnd_spineLiftVec_local isTooth unTooth S⟩
      intro r' hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hSrows r hr)
      exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hcov_iff : ∀ V₁ V₂ : Fin nC → Bool,
      IsIntentCover L (liftV V₁) (liftV V₂) ↔ IsIntentCover M V₁ V₂ := by
    intro V₁ V₂
    constructor
    · rintro ⟨h1, h2, hst, hno⟩
      obtain ⟨W₁, hW₁, heq₁⟩ := (hint_iff _).mp h1
      obtain ⟨W₂, hW₂, heq₂⟩ := (hint_iff _).mp h2
      have h1' : V₁ = W₁ := hlift_inj V₁ W₁ heq₁
      have h2' : V₂ = W₂ := hlift_inj V₂ W₂ heq₂
      refine ⟨h1' ▸ hW₁, h2' ▸ hW₂, (hstrict_iff V₁ V₂).mp hst, fun Z hZ ⟨hz1, hz2⟩ => ?_⟩
      exact hno (liftV Z) ((hint_iff _).mpr ⟨Z, hZ, rfl⟩)
        ⟨(hstrict_iff V₁ Z).mpr hz1, (hstrict_iff Z V₂).mpr hz2⟩
    · rintro ⟨h1, h2, hst, hno⟩
      refine ⟨(hint_iff _).mpr ⟨V₁, h1, rfl⟩, (hint_iff _).mpr ⟨V₂, h2, rfl⟩,
        (hstrict_iff V₁ V₂).mpr hst, fun U hU ⟨hu1, hu2⟩ => ?_⟩
      obtain ⟨Z, hZ, rfl⟩ := (hint_iff U).mp hU
      exact hno Z hZ ⟨(hstrict_iff V₁ Z).mp hu1, (hstrict_iff Z V₂).mp hu2⟩
  constructor
  · exact matrixProjection_matrixBagWidthLe id emb (fun i k => by
      dsimp only [L, spineLiftMatrix, spineLiftVec, id]
      simp [hemb_tooth k, hun_emb k])
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩
    refine ⟨m, t, fun b U => bag b (projV U), fun U => rootOf (projV U), ?_, ?_, ?_⟩
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := (hint_iff U).mp hU
      simpa only [hproj_lift V] using hroot V hV
    · intro U₁ U₂ hU₁₂
      obtain ⟨V₁, _, rfl⟩ := (hint_iff U₁).mp hU₁₂.1
      obtain ⟨V₂, _, rfl⟩ := (hint_iff U₂).mp hU₁₂.2.1
      obtain ⟨b, hb₁, hb₂⟩ := hcov V₁ V₂ ((hcov_iff V₁ V₂).mp hU₁₂)
      refine ⟨b, ?_, ?_⟩
      · simpa only [hproj_lift V₁] using hb₁
      · simpa only [hproj_lift V₂] using hb₂
    · intro b
      apply bagAntichainLe_of_orderReflecting
        (P := IsIntentOf L) (Q := IsIntentOf M)
        (sub₁ := BoolSub) (sub₂ := BoolSub)
        (B := fun U => bag b (projV U)) (B' := bag b)
        (π := projV)
      · intro U hU _
        obtain ⟨V, hV, rfl⟩ := (hint_iff U).mp hU
        simpa only [hproj_lift V] using hV
      · intro _ _ hb; exact hb
      · intro U₁ U₂ hU₁ hU₂ _ _ hsub
        obtain ⟨V₁, _, rfl⟩ := (hint_iff U₁).mp hU₁
        obtain ⟨V₂, _, rfl⟩ := (hint_iff U₂).mp hU₂
        simpa only [hproj_lift V₁, hproj_lift V₂] using (hsub_iff V₁ V₂).mpr
          (by simpa only [hproj_lift V₁, hproj_lift V₂] using hsub)
      · exact hanti b

/-- **Chordal-Bipartite Spine-Lift Invariance (`spineLift_chordalBipartite_iff`)**:
All-`true` spine columns can never participate in an induced `2k`-hole (`k ≥ 3`), so
`spineLiftMatrix` preserves `ChordalBipartite` in both directions. -/
theorem spineLift_chordalBipartite_iff {nR nC mC : Nat}
    (isTooth : Fin mC → Bool)
    (unTooth : (j : Fin mC) → isTooth j = true → Fin nC)
    (emb : Fin nC → Fin mC)
    (hemb_tooth : ∀ k : Fin nC, isTooth (emb k) = true)
    (hun_emb : ∀ k : Fin nC, unTooth (emb k) (hemb_tooth k) = k)
    (hemb_un : ∀ (j : Fin mC) (hj : isTooth j = true), emb (unTooth j hj) = j)
    (M : Fin nR → Fin nC → Bool) :
    ChordalBipartite (spineLiftMatrix isTooth unTooth M) ↔ ChordalBipartite M := by
  let L := spineLiftMatrix isTooth unTooth M
  have hemb_inj : ∀ k₁ k₂ : Fin nC, emb k₁ = emb k₂ → k₁ = k₂ := by
    let unOpt : Fin mC → Option (Fin nC) := fun j =>
      if hj : isTooth j = true then some (unTooth j hj) else none
    have hunOpt : ∀ k : Fin nC, unOpt (emb k) = some k := by
      intro k
      dsimp only [unOpt]
      rw [dif_pos (hemb_tooth k), hun_emb k]
    intro k₁ k₂ heq
    have hs : some k₁ = some k₂ := by rw [← hunOpt k₁, ← hunOpt k₂, heq]
    exact Option.some.inj hs
  constructor
  · intro hcbL k r c hk hhole
    refine hcbL k r (fun t => emb (c t)) hk ⟨?_, ?_⟩
    · intro i j hij hjk
      exact ⟨(hhole.1 i j hij hjk).1,
        fun heq => (hhole.1 i j hij hjk).2 (hemb_inj _ _ heq)⟩
    · intro i j hik hjk
      show L (r i) (emb (c j)) = true ↔ i = j ∨ i = cycNext k j
      have hL : L (r i) (emb (c j)) = M (r i) (c j) := by
        dsimp only [L, spineLiftMatrix, spineLiftVec]
        simp [hemb_tooth (c j), hun_emb (c j)]
      rw [hL]
      exact hhole.2 i j hik hjk
  · intro hcbM k r c hk hhole
    -- Every column `c j` (`j < k`) in a `2k`-hole (`k ≥ 3`) has a `false` entry at row `cycNext k (cycNext k j)`,
    -- so `isTooth (c j)` must be `true`!
    have htooth : ∀ j : Nat, j < k → isTooth (c j) = true := by
      intro j hjk
      apply Classical.byContradiction
      intro hnot
      let i := cycNext k (cycNext k j)
      have hik : i < k := cycNext_lt (cycNext_lt hjk)
      have htrue : L (r i) (c j) = true := by
        dsimp only [L, spineLiftMatrix, spineLiftVec]
        exact dif_neg hnot
      have hor := (hhole.2 i j hik hjk).mp htrue
      dsimp only [i] at hor
      unfold cycNext at hor
      split at hor <;> split at hor <;> omega
    let c₀ : Nat → Fin nC := fun j =>
      if hj : j < k then unTooth (c j) (htooth j hj)
      else unTooth (c 0) (htooth 0 (by omega))
    refine hcbM k r c₀ hk ⟨?_, ?_⟩
    · intro i j hij hjk
      have hik : i < k := by omega
      refine ⟨(hhole.1 i j hij hjk).1, ?_⟩
      intro heq
      dsimp only [c₀] at heq
      rw [dif_pos hik, dif_pos hjk] at heq
      have hcej : c i = c j := by
        rw [← hemb_un (c i) (htooth i hik), ← hemb_un (c j) (htooth j hjk), heq]
      exact (hhole.1 i j hij hjk).2 hcej
    · intro i j hik hjk
      dsimp only [c₀]
      rw [dif_pos hjk]
      have hL : L (r i) (c j) = M (r i) (unTooth (c j) (htooth j hjk)) := by
        dsimp only [L, spineLiftMatrix, spineLiftVec]
        exact dif_pos (htooth j hjk)
      rw [← hL]
      exact hhole.2 i j hik hjk

theorem starLift_matrixBagWidthLe_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) (w : Nat) :
    MatrixBagWidthLe (starLift M) w ↔ MatrixBagWidthLe M w :=
  spineLift_matrixBagWidthLe_iff isStarTooth unStarTooth starEmb
    (fun k => decide_eq_true (by dsimp [starEmb]; omega))
    (fun k => Fin.ext (by dsimp [unStarTooth, starEmb])) M w

/-- **All-Width Diameter-`2` Bi-Star Lift Invariance (`biStarLift_matrixBagWidthLe_iff`)**:
For every binary matrix `M` and every width `w : Nat`,
`MatrixBagWidthLe (biStarLift M) w ↔ MatrixBagWidthLe M w`. -/
theorem biStarLift_matrixBagWidthLe_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) (w : Nat) :
    MatrixBagWidthLe (biStarLift M) w ↔ MatrixBagWidthLe M w := by
  dsimp only [biStarLift]
  rw [← matrixBagWidthLe_transpose_iff, starLift_matrixBagWidthLe_iff,
      ← matrixBagWidthLe_transpose_iff, starLift_matrixBagWidthLe_iff]

theorem biStarLift_chordalBipartite_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    ChordalBipartite (biStarLift M) ↔ ChordalBipartite M := by
  have hstar : ∀ {a b : Nat} (X : Fin a → Fin b → Bool),
      ChordalBipartite (starLift X) ↔ ChordalBipartite X :=
    fun X => spineLift_chordalBipartite_iff isStarTooth unStarTooth starEmb
      (fun k => decide_eq_true (by dsimp [starEmb]; omega))
      (fun k => Fin.ext (by dsimp [unStarTooth, starEmb]))
      (fun j hj => Fin.ext (by have := of_decide_eq_true hj; dsimp [starEmb, unStarTooth]; omega)) X
  have htr : ∀ {a b : Nat} (X : Fin a → Fin b → Bool),
      ChordalBipartite (transposeMatrix X) ↔ ChordalBipartite X := by
    intro a b X
    rw [← npChordalBipartite_iff_piChordalBipartite, ← npChordalBipartite_iff_piChordalBipartite]
    exact chordalBipartite_transpose_iff X
  dsimp only [biStarLift]
  rw [htr, hstar, htr, hstar]

theorem combLift_matrixBagWidthLe_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) (w : Nat) :
    MatrixBagWidthLe (combLift M) w ↔ MatrixBagWidthLe M w :=
  spineLift_matrixBagWidthLe_iff isCombTooth unCombTooth combEmb
    (fun k => decide_eq_true (by dsimp [combEmb]; omega))
    (fun k => Fin.ext (by dsimp [unCombTooth, combEmb]; omega)) M w

/-- **All-Width Subcubic (`Δ ≤ 3`) Bi-Comb Lift Invariance (`biCombLift_matrixBagWidthLe_iff`)**:
For every binary matrix `M` and every width `w : Nat`,
`MatrixBagWidthLe (biCombLift M) w ↔ MatrixBagWidthLe M w`. -/
theorem biCombLift_matrixBagWidthLe_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) (w : Nat) :
    MatrixBagWidthLe (biCombLift M) w ↔ MatrixBagWidthLe M w := by
  dsimp only [biCombLift]
  rw [← matrixBagWidthLe_transpose_iff, combLift_matrixBagWidthLe_iff,
      ← matrixBagWidthLe_transpose_iff, combLift_matrixBagWidthLe_iff]

theorem biCombLift_chordalBipartite_iff {nR nC : Nat} (M : Fin nR → Fin nC → Bool) :
    ChordalBipartite (biCombLift M) ↔ ChordalBipartite M := by
  have hcomb : ∀ {a b : Nat} (X : Fin a → Fin b → Bool),
      ChordalBipartite (combLift X) ↔ ChordalBipartite X :=
    fun X => spineLift_chordalBipartite_iff isCombTooth unCombTooth combEmb
      (fun k => decide_eq_true (by dsimp [combEmb]; omega))
      (fun k => Fin.ext (by dsimp [unCombTooth, combEmb]; omega))
      (fun j hj => Fin.ext (by have := of_decide_eq_true hj; dsimp [combEmb, unCombTooth]; omega)) X
  have htr : ∀ {a b : Nat} (X : Fin a → Fin b → Bool),
      ChordalBipartite (transposeMatrix X) ↔ ChordalBipartite X := by
    intro a b X
    rw [← npChordalBipartite_iff_piChordalBipartite, ← npChordalBipartite_iff_piChordalBipartite]
    exact chordalBipartite_transpose_iff X
  dsimp only [biCombLift]
  rw [htr, hcomb, htr, hcomb]

private abbrev sqDim {N : Nat} (_ : Fin N → Fin N → Bool) : Nat := N

/-- Matrix dimension of `NPCompleteness.sat123ToMatrix F`. -/
abbrev sat123MatrixDim {n : Nat} (F : List (NPCompleteness.Clause123 n)) : Nat :=
  sqDim (NPCompleteness.sat123ToMatrix F)

/-- `(1,2,3)-CNF` reduction matrix lifted to a diameter-`2` bi-star-convex `Γ`-free matrix. -/
def sat123StarMatrix {n : Nat} (F : List (NPCompleteness.Clause123 n)) :
    Fin (sat123MatrixDim F + 1) → Fin (sat123MatrixDim F + 1) → Bool :=
  biStarLift (NPCompleteness.sat123ToMatrix F)

/-- `(1,2,3)-CNF` reduction matrix lifted to a subcubic (`Δ ≤ 3`) bi-comb-convex `Γ`-free matrix. -/
def sat123CombMatrix {n : Nat} (F : List (NPCompleteness.Clause123 n)) :
    Fin (2 * sat123MatrixDim F + 1) → Fin (2 * sat123MatrixDim F + 1) → Bool :=
  biCombLift (NPCompleteness.sat123ToMatrix F)

/-- **Full `(1,2,3)-SAT` Diameter-`2` Bi-Star-Convex `Γ`-Free NP-Completeness
(`sat123_iff_biStarLift_chainBags`)**:
Every `(1,2,3)-CNF` formula `F` reduces to `sat123StarMatrix F`, which is simultaneously
bi-tree-convex on diameter-`≤ 2` stars, `Γ`-free, chordal bipartite, and has bag-width `1`
iff `Sat123 F`. -/
theorem sat123_iff_biStarLift_chainBags {n : Nat} (F : List (NPCompleteness.Clause123 n)) :
    IsBitreeConvex (sat123StarMatrix F)
      (starTree (sat123MatrixDim F))
      (starTree (sat123MatrixDim F)) ∧
    (∀ x y, treeDist (starTree (sat123MatrixDim F)) x y ≤ 2) ∧
    (∃ rKey cKey, IsGammaFree (sat123StarMatrix F) rKey cKey) ∧
    ChordalBipartite (sat123StarMatrix F) ∧
    (NPCompleteness.Sat123 F ↔ MatrixBagWidthLe (sat123StarMatrix F) 1) := by
  obtain ⟨hgf, _, hsat⟩ := NPCompleteness.sat123_iff_matrixChainBags F
  have hgf_np := biStarLift_isGammaFree hgf
  have hgf_pi := (npIsGammaFree_iff_piIsGammaFree _ _ _).mp hgf_np
  refine ⟨biStarLift_bitreeConvex _,
    starTree_diam_le_two (sat123MatrixDim F),
    ⟨_, _, hgf_pi⟩,
    chordalBipartite_of_gammaFree hgf_pi, ?_⟩
  dsimp only [sat123StarMatrix]
  rw [biStarLift_matrixBagWidthLe_iff, matrixBagWidthLe_one_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags]
  exact hsat

/-- **Full `(1,2,3)-SAT` Subcubic (`Δ ≤ 3`) Bi-Comb-Convex `Γ`-Free NP-Completeness
(`sat123_iff_biCombLift_chainBags`)**:
Every `(1,2,3)-CNF` formula `F` reduces to `sat123CombMatrix F`, which is simultaneously
bi-tree-convex on subcubic combs (`treeDeg ≤ 3`), `Γ`-free, chordal bipartite, and has
bag-width `1` iff `Sat123 F`. -/
theorem sat123_iff_biCombLift_chainBags {n : Nat} (F : List (NPCompleteness.Clause123 n)) :
    IsBitreeConvex (sat123CombMatrix F)
      (combTree (sat123MatrixDim F))
      (combTree (sat123MatrixDim F)) ∧
    (∀ v, treeDeg (combTree (sat123MatrixDim F)) v ≤ 3) ∧
    (∃ rKey cKey, IsGammaFree (sat123CombMatrix F) rKey cKey) ∧
    ChordalBipartite (sat123CombMatrix F) ∧
    (NPCompleteness.Sat123 F ↔ MatrixBagWidthLe (sat123CombMatrix F) 1) := by
  obtain ⟨hgf, _, hsat⟩ := NPCompleteness.sat123_iff_matrixChainBags F
  have hgf_np := biCombLift_isGammaFree hgf
  have hgf_pi := (npIsGammaFree_iff_piIsGammaFree _ _ _).mp hgf_np
  refine ⟨biCombLift_bitreeConvex _,
    combTree_subcubic (sat123MatrixDim F),
    ⟨_, _, hgf_pi⟩,
    chordalBipartite_of_gammaFree hgf_pi, ?_⟩
  dsimp only [sat123CombMatrix]
  rw [biCombLift_matrixBagWidthLe_iff, matrixBagWidthLe_one_iff,
      ← npMatrixChainBags_iff_piMatrixChainBags]
  exact hsat

end SpineLiftWidthInvariance

/-! ============================================================================
    SECTION 5: BIPARTITE CHARGE ENCODING (THEOREM 3 OF `chain-bags.tex`),
    FOREST DICHOTOMY, `K_{p,q}` EXACT WIDTH, AND UNBOUNDED CHORDAL-BIPARTITE WIDTH
    ============================================================================ -/

section BipartiteChargeEncoding

/-! ### 5A. Bipartite Edge Enumeration, `bipartiteEncode` (`A(F)`), and Chordal Bipartiteness -/

private theorem nodup_filter_bool {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p a with
    | false => exact nodup_filter_bool p h.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons, List.mem_filter]
      exact ⟨fun hm => h.1 hm.1, nodup_filter_bool p h.2⟩

private theorem nodup_map_inj_local {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨b, hb, hfb⟩ => h.1 (hinj b a hfb ▸ hb), nodup_map_inj_local hinj h.2⟩

private theorem nodup_append_disj_local {α : Type} :
    ∀ {A B : List α}, A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) → (A ++ B).Nodup
  | [], _, _, hB, _ => hB
  | a :: as, B, hA, hB, hdisj => by
    rw [List.nodup_cons] at hA
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨fun hm => hm.elim hA.1 (hdisj a List.mem_cons_self),
      nodup_append_disj_local hA.2 hB (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩

private def bipEdgesAux {p q : Nat} (E : Fin p → Fin q → Bool) :
    List (Fin p) → List (Fin p × Fin q)
  | [] => []
  | x :: xs => ((finList q).filter (E x)).map (fun y => (x, y)) ++ bipEdgesAux E xs

/-- Canonical duplicate-free list of edges `(x, y)` of a finite bipartite graph `E : Fin p → Fin q → Bool`. -/
def bipEdges {p q : Nat} (E : Fin p → Fin q → Bool) : List (Fin p × Fin q) :=
  bipEdgesAux E (finList p)

private theorem mem_bipEdgesAux_iff {p q : Nat} (E : Fin p → Fin q → Bool) :
    ∀ (xs : List (Fin p)) (x : Fin p) (y : Fin q),
      (x, y) ∈ bipEdgesAux E xs ↔ x ∈ xs ∧ E x y = true
  | [], x, y => by simp [bipEdgesAux]
  | x₀ :: xs, x, y => by
    simp only [bipEdgesAux, List.mem_append, List.mem_map, List.mem_filter,
      Prod.mk.injEq, mem_bipEdgesAux_iff E xs x y, List.mem_cons]
    constructor
    · rintro (⟨y', ⟨_, hEy'⟩, rfl, rfl⟩ | ⟨hx_xs, hExy⟩)
      · exact ⟨.inl rfl, hEy'⟩
      · exact ⟨.inr hx_xs, hExy⟩
    · rintro ⟨rfl | hx_xs, hExy⟩
      · exact .inl ⟨y, ⟨mem_finList y, hExy⟩, rfl, rfl⟩
      · exact .inr ⟨hx_xs, hExy⟩

theorem mem_bipEdges_iff {p q : Nat} (E : Fin p → Fin q → Bool) (x : Fin p) (y : Fin q) :
    (x, y) ∈ bipEdges E ↔ E x y = true := by
  dsimp only [bipEdges]
  rw [mem_bipEdgesAux_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_finList x, h⟩⟩

theorem nodup_bipEdges {p q : Nat} (E : Fin p → Fin q → Bool) : (bipEdges E).Nodup := by
  suffices ∀ (xs : List (Fin p)), xs.Nodup → (bipEdgesAux E xs).Nodup from
    this (finList p) (nodup_finList p)
  intro xs hnd
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x₀ xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [bipEdgesAux]
    refine nodup_append_disj_local ?_ (ih hnd.2) ?_
    · exact nodup_map_inj_local (fun _ _ h => (Prod.mk.inj h).2)
        (nodup_filter_bool (E x₀) (nodup_finList q))
    · intro pair hmem_left hmem_right
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hmem_left
      exact hnd.1 ((mem_bipEdgesAux_iff E xs x₀ y).mp hmem_right).1

/-- Number of edges of `E : Fin p → Fin q → Bool`. -/
abbrev numEdges {p q : Nat} (E : Fin p → Fin q → Bool) : Nat :=
  (bipEdges E).length

/-- `X`-endpoint of edge `e : Fin (numEdges E)`. -/
def edgeEndX {p q : Nat} (E : Fin p → Fin q → Bool) (e : Fin (numEdges E)) : Fin p :=
  ((bipEdges E)[e.val]'e.isLt).1

/-- `Y`-endpoint of edge `e : Fin (numEdges E)`. -/
def edgeEndY {p q : Nat} (E : Fin p → Fin q → Bool) (e : Fin (numEdges E)) : Fin q :=
  ((bipEdges E)[e.val]'e.isLt).2

theorem edge_valid {p q : Nat} (E : Fin p → Fin q → Bool) (e : Fin (numEdges E)) :
    E (edgeEndX E e) (edgeEndY E e) = true := by
  have hmem : (edgeEndX E e, edgeEndY E e) ∈ bipEdges E := by
    dsimp only [edgeEndX, edgeEndY]
    rw [Prod.eta]
    exact List.getElem_mem e.isLt
  exact (mem_bipEdges_iff E _ _).mp hmem

theorem exists_edge_of_adj {p q : Nat} {E : Fin p → Fin q → Bool} {x : Fin p} {y : Fin q}
    (hxy : E x y = true) :
    ∃ e : Fin (numEdges E), edgeEndX E e = x ∧ edgeEndY E e = y := by
  have hmem : (x, y) ∈ bipEdges E := (mem_bipEdges_iff E x y).mpr hxy
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨k, hk⟩, congrArg Prod.fst hget, congrArg Prod.snd hget⟩

theorem edge_ext {p q : Nat} {E : Fin p → Fin q → Bool} {e₁ e₂ : Fin (numEdges E)}
    (hx : edgeEndX E e₁ = edgeEndX E e₂) (hy : edgeEndY E e₁ = edgeEndY E e₂) :
    e₁ = e₂ := by
  apply Classical.byContradiction
  intro hne
  have hval : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h)
  have hneq := getElem_ne_of_nodup (nodup_bipEdges E) e₁.isLt e₂.isLt hval
  exact hneq (Prod.ext hx hy)

/-- Every vertex in `X = Fin p` and `Y = Fin q` has at least one incident edge. -/
def NoIsolates {p q : Nat} (E : Fin p → Fin q → Bool) : Prop :=
  (∀ x : Fin p, ∃ y : Fin q, E x y = true) ∧
  (∀ y : Fin q, ∃ x : Fin p, E x y = true)

/-- High row index `R_y` (`y : Fin q`) in `Fin (q + numEdges E)`. -/
def rowHigh {p q : Nat} (E : Fin p → Fin q → Bool) (y : Fin q) : Fin (q + numEdges E) :=
  ⟨y.val, by omega⟩

/-- Private edge row index `S_e` (`e : Fin (numEdges E)`) in `Fin (q + numEdges E)`. -/
def rowPriv {p q : Nat} (E : Fin p → Fin q → Bool) (e : Fin (numEdges E)) : Fin (q + numEdges E) :=
  ⟨q + e.val, by omega⟩

/-- Part-`X` column index `x` (`x : Fin p`) in `Fin (p + numEdges E)`. -/
def colX {p q : Nat} (E : Fin p → Fin q → Bool) (x : Fin p) : Fin (p + numEdges E) :=
  ⟨x.val, by omega⟩

/-- Private edge-tag column index `t_e` (`e : Fin (numEdges E)`) in `Fin (p + numEdges E)`. -/
def colTag {p q : Nat} (E : Fin p → Fin q → Bool) (e : Fin (numEdges E)) : Fin (p + numEdges E) :=
  ⟨p + e.val, by omega⟩

theorem row_dichotomy {p q : Nat} (E : Fin p → Fin q → Bool) (i : Fin (q + numEdges E)) :
    (∃ y : Fin q, i = rowHigh E y) ∨ (∃ e : Fin (numEdges E), i = rowPriv E e) := by
  by_cases hi : i.val < q
  · exact .inl ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨i.val - q, by omega⟩, Fin.ext (by dsimp [rowPriv]; omega)⟩

theorem col_dichotomy {p q : Nat} (E : Fin p → Fin q → Bool) (j : Fin (p + numEdges E)) :
    (∃ x : Fin p, j = colX E x) ∨ (∃ e : Fin (numEdges E), j = colTag E e) := by
  by_cases hj : j.val < p
  · exact .inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨j.val - p, by omega⟩, Fin.ext (by dsimp [colTag]; omega)⟩

/-- **Bipartite Charge Encoding Matrix `bipartiteEncode E` (`A(F)` in Section 3 of `chain-bags.tex`)**:
Rows are `R_y = X ∪ {t_e : edgeEndY e = y}` (`y ∈ Y`) and `S_e = {edgeEndX e, t_e}` (`e ∈ E`),
over columns `X ⊔ {t_e : e ∈ E}`. -/
def bipartiteEncode {p q : Nat} (E : Fin p → Fin q → Bool)
    (i : Fin (q + numEdges E)) (j : Fin (p + numEdges E)) : Bool :=
  if hi : i.val < q then
    if _hj : j.val < p then true
    else decide (edgeEndY E ⟨j.val - p, by omega⟩ = ⟨i.val, hi⟩)
  else
    let e : Fin (numEdges E) := ⟨i.val - q, by omega⟩
    if hj : j.val < p then decide (⟨j.val, hj⟩ = edgeEndX E e)
    else decide (⟨j.val - p, by omega⟩ = e)

@[simp] theorem bipartiteEncode_rowHigh_colX {p q : Nat} (E : Fin p → Fin q → Bool)
    (y : Fin q) (x : Fin p) :
    bipartiteEncode E (rowHigh E y) (colX E x) = true := by
  dsimp only [bipartiteEncode, rowHigh, colX]
  rw [dif_pos y.isLt, dif_pos x.isLt]

@[simp] theorem bipartiteEncode_rowHigh_colTag {p q : Nat} (E : Fin p → Fin q → Bool)
    (y : Fin q) (e : Fin (numEdges E)) :
    bipartiteEncode E (rowHigh E y) (colTag E e) = decide (edgeEndY E e = y) := by
  dsimp only [bipartiteEncode, rowHigh, colTag]
  have hnp : ¬ (p + e.val < p) := by omega
  rw [dif_pos y.isLt, dif_neg hnp]
  have heq : (⟨p + e.val - p, by omega⟩ : Fin (numEdges E)) = e := Fin.ext (by dsimp only; omega)
  rw [heq]

@[simp] theorem bipartiteEncode_rowPriv_colX {p q : Nat} (E : Fin p → Fin q → Bool)
    (e : Fin (numEdges E)) (x : Fin p) :
    bipartiteEncode E (rowPriv E e) (colX E x) = decide (x = edgeEndX E e) := by
  dsimp only [bipartiteEncode, rowPriv, colX]
  have hnq : ¬ (q + e.val < q) := by omega
  rw [dif_neg hnq, dif_pos x.isLt]
  have heq : (⟨q + e.val - q, by omega⟩ : Fin (numEdges E)) = e := Fin.ext (by dsimp only; omega)
  rw [heq]

@[simp] theorem bipartiteEncode_rowPriv_colTag {p q : Nat} (E : Fin p → Fin q → Bool)
    (e e' : Fin (numEdges E)) :
    bipartiteEncode E (rowPriv E e) (colTag E e') = decide (e' = e) := by
  dsimp only [bipartiteEncode, rowPriv, colTag]
  have hnq : ¬ (q + e.val < q) := by omega
  have hnp : ¬ (p + e'.val < p) := by omega
  rw [dif_neg hnq, dif_neg hnp]
  have heq₁ : (⟨q + e.val - q, by omega⟩ : Fin (numEdges E)) = e := Fin.ext (by dsimp only; omega)
  have heq₂ : (⟨p + e'.val - p, by omega⟩ : Fin (numEdges E)) = e' := Fin.ext (by dsimp only; omega)
  rw [heq₁, heq₂]

/-- **Chordal Bipartiteness of `bipartiteEncode E`**:
For EVERY finite bipartite graph `E` (without any connectivity or acyclicity assumption),
its incidence encoding `bipartiteEncode E` (`A(F)`) is chordal bipartite. -/
theorem bipartiteEncode_chordalBipartite {p q : Nat} (E : Fin p → Fin q → Bool) :
    ChordalBipartite (bipartiteEncode E) := by
  intro k r c hk hhole
  have hno_tag : ∀ j < k, ∀ e : Fin (numEdges E), c j ≠ colTag E e := by
    intro j hjk e hcj
    let i₁ := j
    let i₂ := cycNext k j
    have hi₁ : i₁ < k := hjk
    have hi₂ : i₂ < k := cycNext_lt hjk
    have hi_ne : i₁ ≠ i₂ := by dsimp only [i₁, i₂]; unfold cycNext; split <;> omega
    have hr_ne : r i₁ ≠ r i₂ :=
      if hlt : i₁ < i₂ then (hhole.1 i₁ i₂ hlt hi₂).1
      else fun heq => (hhole.1 i₂ i₁ (by omega) hi₁).1 heq.symm
    have ht₁ : bipartiteEncode E (r i₁) (colTag E e) = true := by
      rw [← hcj]; exact (hhole.2 i₁ j hi₁ hjk).mpr (.inl rfl)
    have ht₂ : bipartiteEncode E (r i₂) (colTag E e) = true := by
      rw [← hcj]; exact (hhole.2 i₂ j hi₂ hjk).mpr (.inr rfl)
    have htag_rows : ∀ r₀ : Fin (q + numEdges E),
        bipartiteEncode E r₀ (colTag E e) = true →
        r₀ = rowHigh E (edgeEndY E e) ∨ r₀ = rowPriv E e := by
      intro r₀ hr₀
      rcases row_dichotomy E r₀ with ⟨y, rfl⟩ | ⟨e', rfl⟩
      · rw [bipartiteEncode_rowHigh_colTag] at hr₀
        exact .inl (congrArg (rowHigh E) (of_decide_eq_true hr₀).symm)
      · rw [bipartiteEncode_rowPriv_colTag] at hr₀
        exact .inr (congrArg (rowPriv E) (of_decide_eq_true hr₀).symm)
    have hex_pair : ∃ ip ih : Nat, ip < k ∧ ih < k ∧ ip ≠ ih ∧
        r ip = rowPriv E e ∧ r ih = rowHigh E (edgeEndY E e) := by
      rcases htag_rows (r i₁) ht₁ with h1 | h1 <;> rcases htag_rows (r i₂) ht₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hr_ne
      · exact ⟨i₂, i₁, hi₂, hi₁, hi_ne.symm, h2, h1⟩
      · exact ⟨i₁, i₂, hi₁, hi₂, hi_ne, h1, h2⟩
      · exact absurd (h1.trans h2.symm) hr_ne
    obtain ⟨ip, ih, hip, hih, hip_ne, hrip, hrih⟩ := hex_pair
    let ja := ip
    let jb := cycPrev k ip
    have hja : ja < k := hip
    have hjb : jb < k := cycPrev_lt hip
    have hjab_ne : ja ≠ jb := by dsimp only [ja, jb]; unfold cycPrev; split <;> omega
    have hta : bipartiteEncode E (rowPriv E e) (c ja) = true := by
      rw [← hrip]; exact (hhole.2 ip ja hip hja).mpr (.inl rfl)
    have htb : bipartiteEncode E (rowPriv E e) (c jb) = true := by
      rw [← hrip]; exact (hhole.2 ip jb hip hjb).mpr (.inr (cycNext_prev hip).symm)
    let j' := if ja = j then jb else ja
    have hj'_lt : j' < k := by dsimp only [j']; split <;> assumption
    have hj'_ne : j' ≠ j := by dsimp only [j']; split <;> omega
    have hcj'_ne : c j' ≠ c j :=
      if hlt : j' < j then (hhole.1 j' j hlt hjk).2
      else fun heq => (hhole.1 j j' (by omega) hj'_lt).2 heq.symm
    have htj' : bipartiteEncode E (rowPriv E e) (c j') = true := by
      dsimp only [j']; split <;> assumption
    have hcj'_eq : c j' = colX E (edgeEndX E e) := by
      rcases col_dichotomy E (c j') with ⟨x, hx⟩ | ⟨e', he'⟩
      · rw [hx, bipartiteEncode_rowPriv_colX] at htj'
        exact hx.trans (congrArg (colX E) (of_decide_eq_true htj'))
      · rw [he', bipartiteEncode_rowPriv_colTag] at htj'
        have he'e : e' = e := of_decide_eq_true htj'
        exact absurd (he'.trans (he'e ▸ hcj.symm)) hcj'_ne
    have hchord : bipartiteEncode E (r ih) (c j') = true := by
      rw [hrih, hcj'_eq, bipartiteEncode_rowHigh_colX]
    have hip_j : ip = j ∨ ip = cycNext k j :=
      (hhole.2 ip j hip hjk).mp (by rw [hrip, hcj, bipartiteEncode_rowPriv_colTag]; simp)
    have hih_j : ih = j ∨ ih = cycNext k j :=
      (hhole.2 ih j hih hjk).mp (by rw [hrih, hcj, bipartiteEncode_rowHigh_colTag]; simp)
    have hip_j' : ip = j' ∨ ip = cycNext k j' :=
      (hhole.2 ip j' hip hj'_lt).mp (by rw [hrip]; exact htj')
    have hih_j' : ih = j' ∨ ih = cycNext k j' :=
      (hhole.2 ih j' hih hj'_lt).mp hchord
    have h12 : (ip = j ∧ ih = cycNext k j) ∨ (ip = cycNext k j ∧ ih = j) := by
      rcases hip_j with h1 | h1 <;> rcases hih_j with h2 | h2
      · exact absurd (h1.trans h2.symm) hip_ne
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hip_ne
    have h34 : (ip = j' ∧ ih = cycNext k j') ∨ (ip = cycNext k j' ∧ ih = j') := by
      rcases hip_j' with h3 | h3 <;> rcases hih_j' with h4 | h4
      · exact absurd (h3.trans h4.symm) hip_ne
      · exact .inl ⟨h3, h4⟩
      · exact .inr ⟨h3, h4⟩
      · exact absurd (h3.trans h4.symm) hip_ne
    have hmut : j' = cycNext k j ∧ j = cycNext k j' := by
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd h3.symm hj'_ne
      · exact ⟨h4.symm, h3⟩
      · exact ⟨h3.symm, h4⟩
      · exact absurd h4.symm hj'_ne
    obtain ⟨hm1, hm2⟩ := hmut
    unfold cycNext at hm1 hm2
    split at hm1 <;> split at hm2 <;> omega
  have hall_colX : ∀ j < k, ∃ x : Fin p, c j = colX E x := by
    intro j hjk
    rcases col_dichotomy E (c j) with hx | ⟨e, he⟩
    · exact hx
    · exact False.elim (hno_tag j hjk e he)
  rcases row_dichotomy E (r 0) with ⟨y, hr0⟩ | ⟨e, hr0⟩
  · obtain ⟨x₁, hc1⟩ := hall_colX 1 (by omega)
    have ht01 : bipartiteEncode E (r 0) (c 1) = true := by
      rw [hr0, hc1, bipartiteEncode_rowHigh_colX]
    have hor := (hhole.2 0 1 (by omega) (by omega)).mp ht01
    unfold cycNext at hor
    split at hor <;> omega
  · obtain ⟨x₀, hc0⟩ := hall_colX 0 (by omega)
    obtain ⟨xlast, hclast⟩ := hall_colX (k - 1) (by omega)
    have ht0 : bipartiteEncode E (r 0) (c 0) = true :=
      (hhole.2 0 0 (by omega) (by omega)).mpr (.inl rfl)
    have htlast : bipartiteEncode E (r 0) (c (k - 1)) = true := by
      refine (hhole.2 0 (k - 1) (by omega) (by omega)).mpr (.inr ?_)
      unfold cycNext; split <;> omega
    rw [hr0, hc0, bipartiteEncode_rowPriv_colX] at ht0
    rw [hr0, hclast, bipartiteEncode_rowPriv_colX] at htlast
    have hx0 : x₀ = edgeEndX E e := of_decide_eq_true ht0
    have hxlast : xlast = edgeEndX E e := of_decide_eq_true htlast
    have hceq : c 0 = c (k - 1) := by rw [hc0, hclast, hx0, hxlast]
    exact (hhole.1 0 (k - 1) (by omega) (by omega)).2 hceq

/-! ### 5B. Complete 6-Class Intent Lattice & Cover Classification of `bipartiteEncode E` -/

/-- Six-constructor syntax for the exact closed intents of `bipartiteEncode E` (`A(F)`):
`⊥ = ∅`, `{x}` (`x ∈ X`), `X`, `S_e` (`e ∈ E`), `R_y` (`y ∈ Y`), and `⊤ = U`. -/
inductive BipIntentCode {p q : Nat} (_E : Fin p → Fin q → Bool) where
  | bot : BipIntentCode _E
  | single : Fin p → BipIntentCode _E
  | partX : BipIntentCode _E
  | priv : Fin (numEdges _E) → BipIntentCode _E
  | high : Fin q → BipIntentCode _E
  | top : BipIntentCode _E
  deriving DecidableEq

/-- Concrete column-characteristic vector corresponding to each `BipIntentCode E`. -/
def evalBipCode {p q : Nat} {E : Fin p → Fin q → Bool} :
    BipIntentCode E → (Fin (p + numEdges E) → Bool)
  | .bot => fun _ => false
  | .single x => fun j => decide (j = colX E x)
  | .partX => fun j => decide (j.val < p)
  | .priv e => bipartiteEncode E (rowPriv E e)
  | .high y => bipartiteEncode E (rowHigh E y)
  | .top => fun _ => true

/-- Decidable partial order on `BipIntentCode E` matching `BoolSub` on `evalBipCode`. -/
def bipCodeLe {p q : Nat} {E : Fin p → Fin q → Bool} :
    BipIntentCode E → BipIntentCode E → Bool
  | .bot, _ => true
  | _, .top => true
  | .single x₁, .single x₂ => decide (x₁ = x₂)
  | .single _, .partX => true
  | .single x, .priv e => decide (x = edgeEndX E e)
  | .single _, .high _ => true
  | .partX, .partX => true
  | .partX, .high _ => true
  | .priv e₁, .priv e₂ => decide (e₁ = e₂)
  | .priv e, .high y => decide (edgeEndY E e = y)
  | .high y₁, .high y₂ => decide (y₁ = y₂)
  | _, _ => false

/-- Binary meet operation on `BipIntentCode E` matching `rowAnd` on `evalBipCode`. -/
def bipCodeMeet {p q : Nat} {E : Fin p → Fin q → Bool} :
    BipIntentCode E → BipIntentCode E → BipIntentCode E
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, c => c
  | c, .top => c
  | .single x₁, .single x₂ => if x₁ = x₂ then .single x₁ else .bot
  | .single x, .partX => .single x
  | .partX, .single x => .single x
  | .single x, .priv e => if x = edgeEndX E e then .single x else .bot
  | .priv e, .single x => if x = edgeEndX E e then .single x else .bot
  | .single x, .high _ => .single x
  | .high _, .single x => .single x
  | .partX, .partX => .partX
  | .partX, .priv e => .single (edgeEndX E e)
  | .priv e, .partX => .single (edgeEndX E e)
  | .partX, .high _ => .partX
  | .high _, .partX => .partX
  | .priv e₁, .priv e₂ =>
      if e₁ = e₂ then .priv e₁
      else if edgeEndX E e₁ = edgeEndX E e₂ then .single (edgeEndX E e₁)
      else .bot
  | .priv e, .high y => if edgeEndY E e = y then .priv e else .single (edgeEndX E e)
  | .high y, .priv e => if edgeEndY E e = y then .priv e else .single (edgeEndX E e)
  | .high y₁, .high y₂ => if y₁ = y₂ then .high y₁ else .partX

theorem evalBipCode_meet {p q : Nat} {E : Fin p → Fin q → Bool}
    (c₁ c₂ : BipIntentCode E) :
    rowAnd (evalBipCode c₁) (evalBipCode c₂) = evalBipCode (bipCodeMeet c₁ c₂) := by
  funext j
  rcases col_dichotomy E j with ⟨x, rfl⟩ | ⟨e, rfl⟩ <;>
  · cases c₁ <;> cases c₂ <;>
    dsimp only [rowAnd, bipCodeMeet] <;>
    (try split) <;> (try split) <;>
    simp only [evalBipCode, bipartiteEncode_rowPriv_colX, bipartiteEncode_rowPriv_colTag,
      bipartiteEncode_rowHigh_colX, bipartiteEncode_rowHigh_colTag] <;>
    (try rfl) <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, decide_eq_true_iff] at * <;>
    (try trivial) <;>
    constructor <;> intro h <;>
    (try rcases h with ⟨h1, h2⟩) <;>
    (try subst_vars) <;>
    (try contradiction) <;>
    (try trivial) <;>
    (try assumption) <;>
    simp only [Fin.ext_iff, colX, colTag] at * <;>
    (try constructor) <;>
    omega

private def finAlt {n : Nat} (hn : 2 ≤ n) (a : Fin n) : Fin n :=
  if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem finAlt_ne {n : Nat} (hn : 2 ≤ n) (a : Fin n) : finAlt hn a ≠ a := by
  dsimp only [finAlt]
  split
  · rename_i h0
    intro heq
    have hv : 1 = a.val := congrArg Fin.val heq
    omega
  · rename_i h0
    intro heq
    have hv : 0 = a.val := congrArg Fin.val heq
    omega

theorem evalBipCode_isIntentOf {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E) (c : BipIntentCode E) :
    IsIntentOf (bipartiteEncode E) (evalBipCode c) := by
  have hrow_priv : ∀ e : Fin (numEdges E),
      bipartiteEncode E (rowPriv E e) ∈ (finList (q + numEdges E)).map (bipartiteEncode E) :=
    fun e => List.mem_map.mpr ⟨rowPriv E e, mem_finList _, rfl⟩
  have hrow_high : ∀ y : Fin q,
      bipartiteEncode E (rowHigh E y) ∈ (finList (q + numEdges E)).map (bipartiteEncode E) :=
    fun y => List.mem_map.mpr ⟨rowHigh E y, mem_finList _, rfl⟩
  have htwo_sub : ∀ (r₁ r₂ : Fin (p + numEdges E) → Bool),
      r₁ ∈ (finList (q + numEdges E)).map (bipartiteEncode E) →
      r₂ ∈ (finList (q + numEdges E)).map (bipartiteEncode E) →
      IsIntentOf (bipartiteEncode E) (rowAnd r₁ r₂) := by
    intro r₁ r₂ hr₁ hr₂
    refine ⟨[r₁, r₂], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hrest
      · exact hr₁
      · rcases List.mem_cons.mp hrest with rfl | hnil
        · exact hr₂
        · exact False.elim (List.not_mem_nil hnil)
    · funext j; dsimp [foldRowAnd, rowAnd]; cases r₁ j <;> cases r₂ j <;> rfl
  cases c with
  | top =>
    exact allOnes_isIntentOf (bipartiteEncode E)
  | priv e =>
    refine ⟨[bipartiteEncode E (rowPriv E e)], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hnil
      · exact hrow_priv e
      · exact False.elim (List.not_mem_nil hnil)
    · funext j; dsimp [foldRowAnd, rowAnd, evalBipCode]; cases bipartiteEncode E (rowPriv E e) j <;> rfl
  | high y =>
    refine ⟨[bipartiteEncode E (rowHigh E y)], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hnil
      · exact hrow_high y
      · exact False.elim (List.not_mem_nil hnil)
    · funext j; dsimp [foldRowAnd, rowAnd, evalBipCode]; cases bipartiteEncode E (rowHigh E y) j <;> rfl
  | partX =>
    let y₀ : Fin q := ⟨0, by omega⟩
    let y₁ : Fin q := finAlt hq y₀
    have hne : y₀ ≠ y₁ := (finAlt_ne hq y₀).symm
    have hmeet := evalBipCode_meet (E := E) (.high y₀) (.high y₁)
    dsimp only [bipCodeMeet] at hmeet
    rw [if_neg hne] at hmeet
    rw [← hmeet]
    exact htwo_sub _ _ (hrow_high y₀) (hrow_high y₁)
  | single x =>
    obtain ⟨y, hxy⟩ := hiso.1 x
    obtain ⟨e, hex, hey⟩ := exists_edge_of_adj hxy
    let y' : Fin q := finAlt hq y
    have hy_ne : y ≠ y' := (finAlt_ne hq y).symm
    have hey_ne : edgeEndY E e ≠ y' := fun h => hy_ne (hey.symm.trans h)
    have hmeet := evalBipCode_meet (E := E) (.priv e) (.high y')
    dsimp only [bipCodeMeet] at hmeet
    rw [if_neg hey_ne, hex] at hmeet
    rw [← hmeet]
    exact htwo_sub _ _ (hrow_priv e) (hrow_high y')
  | bot =>
    let x₀ : Fin p := ⟨0, by omega⟩
    let x₁ : Fin p := finAlt hp x₀
    obtain ⟨y₀, hxy₀⟩ := hiso.1 x₀
    obtain ⟨y₁, hxy₁⟩ := hiso.1 x₁
    obtain ⟨e₀, hex₀, _⟩ := exists_edge_of_adj hxy₀
    obtain ⟨e₁, hex₁, _⟩ := exists_edge_of_adj hxy₁
    have hx_ne : edgeEndX E e₀ ≠ edgeEndX E e₁ := by
      rw [hex₀, hex₁]; exact (finAlt_ne hp x₀).symm
    have he_ne : e₀ ≠ e₁ := fun h => hx_ne (congrArg (edgeEndX E) h)
    have hmeet := evalBipCode_meet (E := E) (.priv e₀) (.priv e₁)
    dsimp only [bipCodeMeet] at hmeet
    rw [if_neg he_ne, if_neg hx_ne] at hmeet
    rw [← hmeet]
    exact htwo_sub _ _ (hrow_priv e₀) (hrow_priv e₁)

/-- Complete characterization of intents of `bipartiteEncode E`: every intent is `evalBipCode c`. -/
theorem bipartiteEncode_isIntentOf_iff {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E)
    (z : Fin (p + numEdges E) → Bool) :
    IsIntentOf (bipartiteEncode E) z ↔ ∃ c : BipIntentCode E, evalBipCode c = z := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    suffices ∀ L : List (Fin (p + numEdges E) → Bool),
        (∀ r ∈ L, ∃ c : BipIntentCode E, evalBipCode c = r) →
        ∀ (acc : Fin (p + numEdges E) → Bool) (c₀ : BipIntentCode E),
          evalBipCode c₀ = acc →
          ∃ c : BipIntentCode E, evalBipCode c = foldRowAnd acc L by
      refine this S ?_ (fun _ => true) .top rfl
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS r hr)
      rcases row_dichotomy E i with ⟨y, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨.high y, rfl⟩
      · exact ⟨.priv e, rfl⟩
    intro L hL acc c₀ hc₀
    induction L generalizing acc c₀ with
    | nil => exact ⟨c₀, hc₀⟩
    | cons r rs ih =>
      obtain ⟨c₁, rfl⟩ := hL r List.mem_cons_self
      refine ih (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr'))
        (rowAnd acc (evalBipCode c₁)) (bipCodeMeet c₀ c₁) ?_
      rw [← hc₀, evalBipCode_meet]
  · rintro ⟨c, rfl⟩
    exact evalBipCode_isIntentOf hp hq hiso c

/-- Order equivalence between `BoolSub` on `evalBipCode` and `bipCodeLe = true` under `2 ≤ p, 2 ≤ q, NoIsolates E`. -/
theorem evalBipCode_sub_iff {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E)
    (c₁ c₂ : BipIntentCode E) :
    BoolSub (evalBipCode c₁) (evalBipCode c₂) ↔ bipCodeLe c₁ c₂ = true := by
  constructor
  · intro hsub
    let hx0 : Fin p := ⟨0, by omega⟩
    cases c₁ with
    | bot => cases c₂ <;> rfl
    | single x₁ =>
      cases c₂ with
      | bot =>
        have h := hsub (colX E x₁) (by simp [evalBipCode])
        exact False.elim (Bool.false_ne_true h)
      | single x₂ =>
        have h := hsub (colX E x₁) (by simp [evalBipCode])
        dsimp only [evalBipCode, colX] at h
        exact decide_eq_true (Fin.ext (Fin.mk.inj (of_decide_eq_true h)))
      | partX => rfl
      | priv e =>
        have h := hsub (colX E x₁) (by simp [evalBipCode])
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowPriv_colX] at h
        exact h
      | high _ => rfl
      | top => rfl
    | partX =>
      cases c₂ with
      | bot =>
        have h := hsub (colX E hx0) (by dsimp [evalBipCode, colX]; exact decide_eq_true hx0.isLt)
        exact False.elim (Bool.false_ne_true h)
      | single x₂ =>
        let x' : Fin p := finAlt hp x₂
        have hne : x' ≠ x₂ := finAlt_ne hp x₂
        have h := hsub (colX E x') (by dsimp [evalBipCode, colX]; exact decide_eq_true x'.isLt)
        dsimp only [evalBipCode, colX] at h
        exact False.elim (hne (Fin.ext (Fin.mk.inj (of_decide_eq_true h))))
      | partX => rfl
      | priv e =>
        let x' : Fin p := finAlt hp (edgeEndX E e)
        have hne : x' ≠ edgeEndX E e := finAlt_ne hp (edgeEndX E e)
        have h := hsub (colX E x') (by dsimp [evalBipCode, colX]; exact decide_eq_true x'.isLt)
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowPriv_colX] at h
        exact False.elim (hne (of_decide_eq_true h))
      | high _ => rfl
      | top => rfl
    | priv e₁ =>
      cases c₂ with
      | bot =>
        have h := hsub (colTag E e₁) (by dsimp [evalBipCode]; rw [bipartiteEncode_rowPriv_colTag]; simp)
        exact False.elim (Bool.false_ne_true h)
      | single x₂ =>
        have h := hsub (colTag E e₁) (by dsimp [evalBipCode]; rw [bipartiteEncode_rowPriv_colTag]; simp)
        dsimp only [evalBipCode, colTag, colX] at h
        have := Fin.mk.inj (of_decide_eq_true h)
        omega
      | partX =>
        have h := hsub (colTag E e₁) (by dsimp [evalBipCode]; rw [bipartiteEncode_rowPriv_colTag]; simp)
        dsimp only [evalBipCode, colTag] at h
        have := of_decide_eq_true h
        omega
      | priv e₂ =>
        have h := hsub (colTag E e₁) (by dsimp [evalBipCode]; rw [bipartiteEncode_rowPriv_colTag]; simp)
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowPriv_colTag] at h
        exact h
      | high y =>
        have h := hsub (colTag E e₁) (by dsimp [evalBipCode]; rw [bipartiteEncode_rowPriv_colTag]; simp)
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowHigh_colTag] at h
        exact h
      | top => rfl
    | high y₁ =>
      obtain ⟨x₁, hx₁y₁⟩ := hiso.2 y₁
      obtain ⟨e₁, _, hey₁⟩ := exists_edge_of_adj hx₁y₁
      have ht₁ : evalBipCode (.high y₁) (colTag E e₁) = true := by
        dsimp [evalBipCode]; rw [bipartiteEncode_rowHigh_colTag]; exact decide_eq_true hey₁
      cases c₂ with
      | bot =>
        have h := hsub (colTag E e₁) ht₁
        exact False.elim (Bool.false_ne_true h)
      | single x₂ =>
        have h := hsub (colTag E e₁) ht₁
        dsimp only [evalBipCode, colTag, colX] at h
        have := Fin.mk.inj (of_decide_eq_true h); omega
      | partX =>
        have h := hsub (colTag E e₁) ht₁
        dsimp only [evalBipCode, colTag] at h
        have := of_decide_eq_true h; omega
      | priv e₂ =>
        let x' : Fin p := finAlt hp (edgeEndX E e₂)
        have hne : x' ≠ edgeEndX E e₂ := finAlt_ne hp (edgeEndX E e₂)
        have h := hsub (colX E x') (by dsimp [evalBipCode]; rw [bipartiteEncode_rowHigh_colX])
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowPriv_colX] at h
        exact False.elim (hne (of_decide_eq_true h))
      | high y₂ =>
        have h := hsub (colTag E e₁) ht₁
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowHigh_colTag] at h
        exact decide_eq_true (hey₁.symm.trans (of_decide_eq_true h))
      | top => rfl
    | top =>
      let y₀ : Fin q := ⟨0, by omega⟩
      let y₁ : Fin q := ⟨1, by omega⟩
      obtain ⟨x₀, hx₀y₀⟩ := hiso.2 y₀
      obtain ⟨x₁, hx₁y₁⟩ := hiso.2 y₁
      obtain ⟨e₀, _, hey₀⟩ := exists_edge_of_adj hx₀y₀
      obtain ⟨e₁, _, hey₁⟩ := exists_edge_of_adj hx₁y₁
      cases c₂ with
      | bot =>
        have h := hsub (colX E x₀) rfl
        exact False.elim (Bool.false_ne_true h)
      | single x₂ =>
        have h := hsub (colTag E e₀) rfl
        dsimp only [evalBipCode, colTag, colX] at h
        have := Fin.mk.inj (of_decide_eq_true h); omega
      | partX =>
        have h := hsub (colTag E e₀) rfl
        dsimp only [evalBipCode, colTag] at h
        have := of_decide_eq_true h; omega
      | priv e₂ =>
        let x' : Fin p := finAlt hp (edgeEndX E e₂)
        have hne : x' ≠ edgeEndX E e₂ := finAlt_ne hp (edgeEndX E e₂)
        have h := hsub (colX E x') rfl
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowPriv_colX] at h
        exact False.elim (hne (of_decide_eq_true h))
      | high y₂ =>
        let e_other := if y₂.val = 0 then e₁ else e₀
        have hey_ne : edgeEndY E e_other ≠ y₂ := by
          dsimp only [e_other]
          split
          · rename_i hy2_0
            rw [hey₁]; intro h
            have hv : 1 = y₂.val := congrArg Fin.val h
            omega
          · rename_i hy2_ne0
            rw [hey₀]; intro h
            have hv : 0 = y₂.val := congrArg Fin.val h
            omega
        have h := hsub (colTag E e_other) rfl
        dsimp only [evalBipCode] at h
        rw [bipartiteEncode_rowHigh_colTag] at h
        exact False.elim (hey_ne (of_decide_eq_true h))
      | top => rfl
  · intro hle j hj
    rcases col_dichotomy E j with ⟨x, rfl⟩ | ⟨e, rfl⟩ <;>
    · cases c₁ <;> cases c₂ <;> dsimp only [bipCodeLe] at hle <;>
        (try exact False.elim (Bool.false_ne_true hle)) <;>
        simp only [evalBipCode, bipartiteEncode_rowPriv_colX, bipartiteEncode_rowPriv_colTag,
          bipartiteEncode_rowHigh_colX, bipartiteEncode_rowHigh_colTag,
          decide_eq_true_iff] at hle hj ⊢ <;>
        (try subst_vars) <;>
        (try contradiction) <;>
        (try trivial) <;>
        (try assumption) <;>
        simp only [Fin.ext_iff, colX, colTag] at * <;>
        omega

theorem bipCodeLe_antisymm {p q : Nat} {E : Fin p → Fin q → Bool}
    {c₁ c₂ : BipIntentCode E}
    (h12 : bipCodeLe c₁ c₂ = true) (h21 : bipCodeLe c₂ c₁ = true) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> dsimp only [bipCodeLe] at h12 h21 <;>
    (try exact False.elim (Bool.false_ne_true h12)) <;>
    (try exact False.elim (Bool.false_ne_true h21))
  · rfl
  · exact congrArg BipIntentCode.single (of_decide_eq_true h12)
  · rfl
  · exact congrArg BipIntentCode.priv (of_decide_eq_true h12)
  · exact congrArg BipIntentCode.high (of_decide_eq_true h12)
  · rfl

theorem bipCodeLe_refl {p q : Nat} {E : Fin p → Fin q → Bool} (c : BipIntentCode E) :
    bipCodeLe c c = true := by
  cases c <;> simp [bipCodeLe]

theorem evalBipCode_inj {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E)
    {c₁ c₂ : BipIntentCode E}
    (heq : evalBipCode c₁ = evalBipCode c₂) : c₁ = c₂ := by
  have h12 : bipCodeLe c₁ c₂ = true :=
    (evalBipCode_sub_iff hp hq hiso c₁ c₂).mp (heq ▸ boolSub_refl _)
  have h21 : bipCodeLe c₂ c₁ = true :=
    (evalBipCode_sub_iff hp hq hiso c₂ c₁).mp (heq.symm ▸ boolSub_refl _)
  exact bipCodeLe_antisymm h12 h21

/-- Explicit Boolean cover predicate on `BipIntentCode E` matching the 6 cover families in
Theorem 3 of `chain-bags.tex`:
`⊥ ≺ {x} ≺ X ≺ R_y ≺ ⊤` and `{x} ≺ S_e ≺ R_y` (`e = xy`). -/
def bipCodeCover {p q : Nat} {E : Fin p → Fin q → Bool} :
    BipIntentCode E → BipIntentCode E → Bool
  | .bot, .single _ => true
  | .single _, .partX => true
  | .single x, .priv e => decide (x = edgeEndX E e)
  | .partX, .high _ => true
  | .priv e, .high y => decide (edgeEndY E e = y)
  | .high _, .top => true
  | _, _ => false

/-- Carrier-level Hasse cover relation on `(P, sub)`. -/
def CarrierCover {α : Type} (P : α → Prop) (sub : α → α → Prop) (x y : α) : Prop :=
  P x ∧ P y ∧ (sub x y ∧ x ≠ y) ∧
  ¬ ∃ z : α, P z ∧ (sub x z ∧ x ≠ z) ∧ (sub z y ∧ z ≠ y)

/-- Antichain bag-width `≤ w` on the 6-class code poset `(BipIntentCode E, bipCodeLe)`. -/
def BipCodeBagWidthLe {p q : Nat} (E : Fin p → Fin q → Bool) (w : Nat) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m)
    (bag : Fin m → BipIntentCode E → Bool)
    (rootOf : BipIntentCode E → Fin m),
    (∀ c : BipIntentCode E, True → Root t (fun b => bag b c = true) (rootOf c)) ∧
    (∀ c₁ c₂ : BipIntentCode E,
      CarrierCover (fun _ : BipIntentCode E => True) (fun a b => bipCodeLe a b = true) c₁ c₂ →
      ∃ b : Fin m, bag b c₁ = true ∧ bag b c₂ = true) ∧
    (∀ b : Fin m,
      BagAntichainLe (fun _ : BipIntentCode E => True)
        (fun a b => bipCodeLe a b = true) (bag b) w)

theorem bipCode_posetCover_iff {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q)
    (c₁ c₂ : BipIntentCode E) :
    CarrierCover (fun _ : BipIntentCode E => True) (fun a b => bipCodeLe a b = true) c₁ c₂ ↔
      bipCodeCover c₁ c₂ = true := by
  let hx0 : Fin p := ⟨0, by omega⟩
  let hy0 : Fin q := ⟨0, by omega⟩
  constructor
  · rintro ⟨_, _, ⟨hle, hne⟩, hno⟩
    cases c₁ <;> cases c₂ <;> dsimp only [bipCodeLe] at hle <;>
      (try exact False.elim (Bool.false_ne_true hle))
    · exact absurd rfl hne
    · rfl
    · exfalso
      exact hno ⟨.single hx0, trivial, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    · exfalso
      rename_i e
      exact hno ⟨.single (edgeEndX E e), trivial, ⟨rfl, by simp⟩, ⟨by simp [bipCodeLe], by simp⟩⟩
    · exfalso
      exact hno ⟨.partX, trivial, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    · exfalso
      exact hno ⟨.partX, trivial, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    · exact absurd (congrArg BipIntentCode.single (of_decide_eq_true hle)) hne
    · rfl
    · exact hle
    · exfalso
      exact hno ⟨.partX, trivial, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    · exfalso
      exact hno ⟨.partX, trivial, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    · exact absurd rfl hne
    · rfl
    · exfalso
      exact hno ⟨.high hy0, trivial, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    · exact absurd (congrArg BipIntentCode.priv (of_decide_eq_true hle)) hne
    · exact hle
    · exfalso
      rename_i e
      exact hno ⟨.high (edgeEndY E e), trivial, ⟨by simp [bipCodeLe], by simp⟩, ⟨rfl, by simp⟩⟩
    · exact absurd (congrArg BipIntentCode.high (of_decide_eq_true hle)) hne
    · rfl
    · exact absurd rfl hne
  · intro hcov
    cases c₁ <;> cases c₂ <;> dsimp only [bipCodeCover] at hcov <;>
      (try exact False.elim (Bool.false_ne_true hcov))
    · refine ⟨trivial, trivial, ⟨rfl, by simp⟩, ?_⟩
      rintro ⟨z, _, ⟨_, hne1⟩, ⟨hz2, hne2⟩⟩
      cases z <;> dsimp only [bipCodeLe] at hz2 <;>
        (try exact False.elim (Bool.false_ne_true hz2))
      · exact hne1 rfl
      · exact hne2 (congrArg BipIntentCode.single (of_decide_eq_true hz2))
    · refine ⟨trivial, trivial, ⟨rfl, by simp⟩, ?_⟩
      rintro ⟨z, _, ⟨hz1, hne1⟩, ⟨hz2, hne2⟩⟩
      cases z <;> dsimp only [bipCodeLe] at hz1 hz2 <;>
        (try exact False.elim (Bool.false_ne_true hz1)) <;>
        (try exact False.elim (Bool.false_ne_true hz2))
      · exact hne1 (congrArg BipIntentCode.single (of_decide_eq_true hz1))
      · exact hne2 rfl
    · refine ⟨trivial, trivial, ⟨hcov, by simp⟩, ?_⟩
      rintro ⟨z, _, ⟨hz1, hne1⟩, ⟨hz2, hne2⟩⟩
      cases z <;> dsimp only [bipCodeLe] at hz1 hz2 <;>
        (try exact False.elim (Bool.false_ne_true hz1)) <;>
        (try exact False.elim (Bool.false_ne_true hz2))
      · exact hne1 (congrArg BipIntentCode.single (of_decide_eq_true hz1))
      · exact hne2 (congrArg BipIntentCode.priv (of_decide_eq_true hz2))
    · refine ⟨trivial, trivial, ⟨rfl, by simp⟩, ?_⟩
      rintro ⟨z, _, ⟨hz1, hne1⟩, ⟨hz2, hne2⟩⟩
      cases z <;> dsimp only [bipCodeLe] at hz1 hz2 <;>
        (try exact False.elim (Bool.false_ne_true hz1)) <;>
        (try exact False.elim (Bool.false_ne_true hz2))
      · exact hne1 rfl
      · exact hne2 (congrArg BipIntentCode.high (of_decide_eq_true hz2))
    · refine ⟨trivial, trivial, ⟨hcov, by simp⟩, ?_⟩
      rintro ⟨z, _, ⟨hz1, hne1⟩, ⟨hz2, hne2⟩⟩
      cases z <;> dsimp only [bipCodeLe] at hz1 hz2 <;>
        (try exact False.elim (Bool.false_ne_true hz1)) <;>
        (try exact False.elim (Bool.false_ne_true hz2))
      · exact hne1 (congrArg BipIntentCode.priv (of_decide_eq_true hz1))
      · exact hne2 (congrArg BipIntentCode.high (of_decide_eq_true hz2))
    · refine ⟨trivial, trivial, ⟨rfl, by simp⟩, ?_⟩
      rintro ⟨z, _, ⟨hz1, hne1⟩, ⟨_, hne2⟩⟩
      cases z <;> dsimp only [bipCodeLe] at hz1 <;>
        (try exact False.elim (Bool.false_ne_true hz1))
      · exact hne1 (congrArg BipIntentCode.high (of_decide_eq_true hz1))
      · exact hne2 rfl

/-- Order-isomorphism equivalence between `MatrixBagWidthLe (bipartiteEncode E) w` and
`BipCodeBagWidthLe E w`. -/
theorem matrixBagWidthLe_bipartiteEncode_iff_codePoset {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E) (w : Nat) :
    MatrixBagWidthLe (bipartiteEncode E) w ↔ BipCodeBagWidthLe E w := by
  constructor
  · rintro ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩
    refine ⟨m, t, fun b c => bag b (evalBipCode c), fun c => rootOf (evalBipCode c), ?_, ?_, ?_⟩
    · intro c _
      exact hroot (evalBipCode c) (evalBipCode_isIntentOf hp hq hiso c)
    · rintro c₁ c₂ ⟨_, _, ⟨hle_c, hne_c⟩, hno_c⟩
      have hcov_intent : IsIntentCover (bipartiteEncode E) (evalBipCode c₁) (evalBipCode c₂) := by
        refine ⟨evalBipCode_isIntentOf hp hq hiso c₁,
          evalBipCode_isIntentOf hp hq hiso c₂, ?_, ?_⟩
        · refine ⟨(evalBipCode_sub_iff hp hq hiso c₁ c₂).mpr hle_c, ?_⟩
          intro heq
          exact hne_c (evalBipCode_inj hp hq hiso heq)
        · rintro z hz ⟨⟨hs1, hne1⟩, ⟨hs2, hne2⟩⟩
          obtain ⟨cz, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z).mp hz
          exact hno_c ⟨cz, trivial,
            ⟨(evalBipCode_sub_iff hp hq hiso c₁ cz).mp hs1, fun h => hne1 (congrArg evalBipCode h)⟩,
            ⟨(evalBipCode_sub_iff hp hq hiso cz c₂).mp hs2, fun h => hne2 (congrArg evalBipCode h)⟩⟩
      exact hcov (evalBipCode c₁) (evalBipCode c₂) hcov_intent
    · intro b
      exact bagAntichainLe_of_orderReflecting
        (evalBipCode (E := E))
        (fun c _ _ => evalBipCode_isIntentOf hp hq hiso c)
        (fun _ _ h => h)
        (fun c₁ c₂ _ _ _ _ hsub => (evalBipCode_sub_iff hp hq hiso c₁ c₂).mp hsub)
        (hanti b)
  · rintro ⟨m, t, bagC, rootC, hrootC, hcovC, hantiC⟩
    let decode : (Fin (p + numEdges E) → Bool) → Option (BipIntentCode E) := fun z =>
      @dite _ (∃ c : BipIntentCode E, evalBipCode c = z) (Classical.propDecidable _)
        (fun h => some (Classical.choose h)) (fun _ => none)
    have hdecode_eval : ∀ c : BipIntentCode E, decode (evalBipCode c) = some c := by
      intro c
      have hex : ∃ c' : BipIntentCode E, evalBipCode c' = evalBipCode c := ⟨c, rfl⟩
      dsimp only [decode]
      rw [dif_pos hex]
      exact congrArg some (evalBipCode_inj hp hq hiso (Classical.choose_spec hex))
    let bag : Fin m → (Fin (p + numEdges E) → Bool) → Bool := fun b z =>
      match decode z with
      | some c => bagC b c
      | none => false
    let rootOf : (Fin (p + numEdges E) → Bool) → Fin m := fun z =>
      match decode z with
      | some c => rootC c
      | none => t.root
    refine ⟨m, t, bag, rootOf, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨c, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z).mp hz
      have hpred : (fun b => bag b (evalBipCode c) = true) = (fun b => bagC b c = true) := by
        funext b; dsimp only [bag]; rw [hdecode_eval c]
      dsimp only [rootOf]
      rw [hdecode_eval c, hpred]
      exact hrootC c trivial
    · rintro z₁ z₂ ⟨hz₁, hz₂, ⟨hsub_z, hne_z⟩, hno_z⟩
      obtain ⟨c₁, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z₁).mp hz₁
      obtain ⟨c₂, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z₂).mp hz₂
      have hcov_code : CarrierCover (fun _ : BipIntentCode E => True)
          (fun a b => bipCodeLe a b = true) c₁ c₂ := by
        refine ⟨trivial, trivial, ?_, ?_⟩
        · refine ⟨(evalBipCode_sub_iff hp hq hiso c₁ c₂).mp hsub_z,
            fun h => hne_z (congrArg evalBipCode h)⟩
        · rintro ⟨cz, _, ⟨hs1, hne1⟩, ⟨hs2, hne2⟩⟩
          exact hno_z (evalBipCode cz)
            (evalBipCode_isIntentOf hp hq hiso cz)
            ⟨⟨(evalBipCode_sub_iff hp hq hiso c₁ cz).mpr hs1,
                fun h => hne1 (evalBipCode_inj hp hq hiso h)⟩,
              ⟨(evalBipCode_sub_iff hp hq hiso cz c₂).mpr hs2,
                fun h => hne2 (evalBipCode_inj hp hq hiso h)⟩⟩
      obtain ⟨b, hb1, hb2⟩ := hcovC c₁ c₂ hcov_code
      refine ⟨b, ?_, ?_⟩
      · dsimp only [bag]; rw [hdecode_eval c₁]; exact hb1
      · dsimp only [bag]; rw [hdecode_eval c₂]; exact hb2
    · intro b
      let π : (Fin (p + numEdges E) → Bool) → BipIntentCode E := fun z =>
        match decode z with
        | some c => c
        | none => .bot
      refine bagAntichainLe_of_orderReflecting (π := π)
        (fun _ _ _ => trivial) ?_ ?_ (hantiC b)
      · intro z hz hbz
        obtain ⟨c, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z).mp hz
        dsimp only [bag, π] at hbz ⊢
        rw [hdecode_eval c] at hbz ⊢
        exact hbz
      · intro z₁ z₂ hz₁ hz₂ _ _ hle
        obtain ⟨c₁, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z₁).mp hz₁
        obtain ⟨c₂, rfl⟩ := (bipartiteEncode_isIntentOf_iff hp hq hiso z₂).mp hz₂
        dsimp only [π] at hle
        rw [hdecode_eval c₁, hdecode_eval c₂] at hle
        exact (evalBipCode_sub_iff hp hq hiso c₁ c₂).mpr hle

/-! ### 5C. Bipartite Bag-Charge `BipChargeLe` and Theorem 3 (`w(A(F)) = b(F)`) -/

/-- **Bipartite Bag-Charge Bound `BipChargeLe E w` (`b(F) ≤ w` in Section 3 of `chain-bags.tex`)**:
Existence of a rooted tree decomposition `(t, bagX, bagY)` of `F = (Fin p, Fin q; E)` such that
every edge `(x, y)` of `E` shares a bag and every bag `b` has at most `w` vertices from `X` and
at most `w` vertices from `Y` (`max(|B ∩ X|, |B ∩ Y|) ≤ w`). -/
def BipChargeLe {p q : Nat} (E : Fin p → Fin q → Bool) (w : Nat) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m)
    (bagX : Fin m → Fin p → Bool) (bagY : Fin m → Fin q → Bool)
    (rootX : Fin p → Fin m) (rootY : Fin q → Fin m),
    (∀ x : Fin p, Root t (fun b => bagX b x = true) (rootX x)) ∧
    (∀ y : Fin q, Root t (fun b => bagY b y = true) (rootY y)) ∧
    (∀ (x : Fin p) (y : Fin q), E x y = true →
      ∃ b : Fin m, bagX b x = true ∧ bagY b y = true) ∧
    (∀ b : Fin m,
      ((finList p).filter (bagX b)).length ≤ w ∧
      ((finList q).filter (bagY b)).length ≤ w)

private theorem root_union_meeting_base {α : Type} {m : Nat} {t : FinRootedTree m}
    (P₀ : Fin m → Prop) (r₀ : Fin m) (h₀ : Root t P₀ r₀)
    (Q : α → Fin m → Prop) (rQ : α → Fin m)
    (hQ : ∀ a, Root t (Q a) (rQ a)) :
    ∀ (L : List α), (∀ a ∈ L, ∃ b, P₀ b ∧ Q a b) →
      ∃ r : Fin m, Root t (fun v => P₀ v ∨ ∃ a ∈ L, Q a v) r
  | [], _ => by
    refine ⟨r₀, ?_⟩
    have hpred : (fun v => P₀ v ∨ ∃ a ∈ ([] : List α), Q a v) = P₀ := by funext v; simp
    rw [hpred]; exact h₀
  | a :: as, hmeet => by
    obtain ⟨r_tail, hr_tail⟩ := root_union_meeting_base P₀ r₀ h₀ Q rQ hQ as
      (fun a' ha' => hmeet a' (List.mem_cons_of_mem _ ha'))
    obtain ⟨b, hbP, hbQ⟩ := hmeet a List.mem_cons_self
    obtain ⟨r, _, hr⟩ := root_or_of_inter hr_tail (hQ a) ⟨b, .inl hbP, hbQ⟩
    refine ⟨r, ?_⟩
    have hpred : (fun v => P₀ v ∨ ∃ a' ∈ a :: as, Q a' v) =
        (fun v => (P₀ v ∨ ∃ a' ∈ as, Q a' v) ∨ Q a v) := by
      funext v
      apply propext
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (hP | ha | has')
        · exact .inl (.inl hP)
        · exact .inr ha
        · exact .inl (.inr has')
      · rintro ((hP | has') | ha)
        · exact .inl hP
        · exact .inr (.inr has')
        · exact .inr (.inl ha)
    rw [hpred]; exact hr

/-- **Theorem 3 of `chain-bags.tex` — Exact Width–Charge Equality (`bipartiteEncode_matrixBagWidthLe_iff`)**:
For every finite isolate-free bipartite graph `E : Fin p → Fin q → Bool` with `2 ≤ p` and `2 ≤ q`,
and for every `w : Nat`,
`MatrixBagWidthLe (bipartiteEncode E) w ↔ BipChargeLe E w` (i.e. `w(A(F)) = b(F)`). -/
theorem bipartiteEncode_matrixBagWidthLe_iff {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E) (w : Nat) :
    MatrixBagWidthLe (bipartiteEncode E) w ↔ BipChargeLe E w := by
  rw [matrixBagWidthLe_bipartiteEncode_iff_codePoset hp hq hiso w]
  let mE := numEdges E
  constructor
  · -- Direction 1: `PosetBagWidthLe (BipIntentCode E) w → BipChargeLe E w`
    rintro ⟨m, t, bagC, rootC, hrootC, hcovC, hantiC⟩
    let bagX : Fin m → Fin p → Bool := fun b x =>
      bagC b (.single x) ||
        (finList mE).any (fun e => decide (edgeEndX E e = x) && bagC b (.priv e))
    let bagY : Fin m → Fin q → Bool := fun b y => bagC b (.high y)
    have hrootX_ex : ∀ x : Fin p, ∃ rx : Fin m, Root t (fun b => bagX b x = true) rx := by
      intro x
      let incEdges : List (Fin mE) := (finList mE).filter (fun e => decide (edgeEndX E e = x))
      have hmeet : ∀ e ∈ incEdges,
          ∃ b : Fin m, bagC b (.single x) = true ∧ bagC b (.priv e) = true := by
        intro e he
        have hex : x = edgeEndX E e := (of_decide_eq_true (List.mem_filter.mp he).2).symm
        have hcov_xe : CarrierCover (fun _ : BipIntentCode E => True)
            (fun a b => bipCodeLe a b = true) (.single x) (.priv e) :=
          (bipCode_posetCover_iff hp hq (.single x) (.priv e)).mpr (decide_eq_true hex)
        exact hcovC (.single x) (.priv e) hcov_xe
      obtain ⟨rx, hrx⟩ := root_union_meeting_base
        (fun b => bagC b (.single x) = true) (rootC (.single x)) (hrootC (.single x) trivial)
        (fun e b => bagC b (.priv e) = true) (fun e => rootC (.priv e))
        (fun e => hrootC (.priv e) trivial) incEdges hmeet
      refine ⟨rx, ?_⟩
      have hpred : (fun b => bagX b x = true) =
          (fun b => bagC b (.single x) = true ∨ ∃ e ∈ incEdges, bagC b (.priv e) = true) := by
        funext b
        apply propext
        dsimp only [bagX, incEdges]
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_filter]
        constructor
        · rintro (hs | ⟨e, hmem, hex, hbp⟩)
          · exact .inl hs
          · exact .inr ⟨e, ⟨hmem, hex⟩, hbp⟩
        · rintro (hs | ⟨e, ⟨hmem, hex⟩, hbp⟩)
          · exact .inl hs
          · exact .inr ⟨e, hmem, hex, hbp⟩
      rw [hpred]; exact hrx
    let rootX : Fin p → Fin m := fun x => Classical.choose (hrootX_ex x)
    let rootY : Fin q → Fin m := fun y => rootC (.high y)
    refine ⟨m, t, bagX, bagY, rootX, rootY,
      fun x => Classical.choose_spec (hrootX_ex x),
      fun y => hrootC (.high y) trivial, ?_, ?_⟩
    · intro x y hExy
      obtain ⟨e, hex, hey⟩ := exists_edge_of_adj hExy
      have hcov_ey : CarrierCover (fun _ : BipIntentCode E => True)
          (fun a b => bipCodeLe a b = true) (.priv e) (.high y) :=
        (bipCode_posetCover_iff hp hq (.priv e) (.high y)).mpr (decide_eq_true hey)
      obtain ⟨b, hbe, hby⟩ := hcovC (.priv e) (.high y) hcov_ey
      refine ⟨b, ?_, hby⟩
      dsimp only [bagX]
      apply Bool.or_eq_true_iff.mpr
      exact .inr (List.any_eq_true.mpr ⟨e, mem_finList e, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hex, hbe⟩⟩)
    · intro b
      have hlist_le := (bagAntichainLe_iff_antichainList_le
        (P := fun _ : BipIntentCode E => True)
        (sub := fun c₁ c₂ => bipCodeLe c₁ c₂ = true)
        (fun c _ => bipCodeLe_refl c) (bagC b) w).mp (hantiC b)
      constructor
      · -- Bound `|B ∩ X| ≤ w`
        let Xs := (finList p).filter (bagX b)
        have hrep_ex : ∀ x : Fin p, bagX b x = true →
            ∃ c : BipIntentCode E, bagC b c = true ∧
              (c = .single x ∨ ∃ e : Fin mE, edgeEndX E e = x ∧ c = .priv e) := by
          intro x hbx
          dsimp only [bagX] at hbx
          rcases Bool.or_eq_true_iff.mp hbx with hs | hp_any
          · exact ⟨.single x, hs, .inl rfl⟩
          · obtain ⟨e, _, hboth⟩ := List.any_eq_true.mp hp_any
            obtain ⟨hex, hbe⟩ := Bool.and_eq_true_iff.mp hboth
            exact ⟨.priv e, hbe, .inr ⟨e, of_decide_eq_true hex, rfl⟩⟩
        let rep : Fin p → BipIntentCode E := fun x =>
          if h : bagX b x = true then Classical.choose (hrep_ex x h) else .single x
        have hrep_spec : ∀ x : Fin p, bagX b x = true →
            bagC b (rep x) = true ∧
              (rep x = .single x ∨ ∃ e : Fin mE, edgeEndX E e = x ∧ rep x = .priv e) := by
          intro x hbx
          dsimp only [rep]
          rw [dif_pos hbx]
          exact Classical.choose_spec (hrep_ex x hbx)
        have hrep_incomp : ∀ x₁ x₂ : Fin p,
            bagX b x₁ = true → bagX b x₂ = true → x₁ ≠ x₂ →
            bipCodeLe (rep x₁) (rep x₂) = false := by
          intro x₁ x₂ hb1 hb2 hne
          rcases (hrep_spec x₁ hb1).2 with h1 | ⟨e₁, he₁, h1⟩ <;>
            rcases (hrep_spec x₂ hb2).2 with h2 | ⟨e₂, he₂, h2⟩
          · rw [h1, h2]; dsimp [bipCodeLe]; exact decide_eq_false hne
          · rw [h1, h2]; dsimp [bipCodeLe]; exact decide_eq_false (fun h => hne (h.trans he₂))
          · rw [h1, h2]; dsimp [bipCodeLe]
          · rw [h1, h2]; dsimp [bipCodeLe]
            exact decide_eq_false (fun h => hne (he₁.symm.trans ((congrArg (edgeEndX E) h).trans he₂)))
        have hrep_inj : ∀ x₁ ∈ Xs, ∀ x₂ ∈ Xs, rep x₁ = rep x₂ → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ heq
          apply Classical.byContradiction
          intro hne
          have hle := bipCodeLe_refl (rep x₁)
          rw [heq] at hle
          have hf := hrep_incomp x₁ x₂ (List.mem_filter.mp hx₁).2 (List.mem_filter.mp hx₂).2 hne
          rw [heq] at hf
          exact Bool.false_ne_true (hf.symm.trans hle)
        let L := Xs.map rep
        have hndX : Xs.Nodup := nodup_filter_bool (bagX b) (nodup_finList p)
        have hndL : L.Nodup := by
          have haux : ∀ (xs : List (Fin p)), xs.Nodup →
              (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, rep x₁ = rep x₂ → x₁ = x₂) → (xs.map rep).Nodup := by
            intro xs hnd hinj
            induction xs with
            | nil => exact List.Pairwise.nil
            | cons a as ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.nodup_cons, List.mem_map]
              refine ⟨?_, ih hnd.2 (fun x₁ hx₁ x₂ hx₂ => hinj x₁ (List.mem_cons_of_mem _ hx₁)
                x₂ (List.mem_cons_of_mem _ hx₂))⟩
              rintro ⟨a', ha', hrep_eq⟩
              exact hnd.1 (hinj a' (List.mem_cons_of_mem _ ha') a List.mem_cons_self hrep_eq ▸ ha')
          exact haux Xs hndX hrep_inj
        have hantiL : IsAntichainList (fun _ : BipIntentCode E => True)
            (fun c₁ c₂ => bipCodeLe c₁ c₂ = true) (bagC b) L := by
          refine ⟨hndL, ?_, ?_⟩
          · intro c hc
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
            exact ⟨trivial, (hrep_spec x (List.mem_filter.mp hx).2).1⟩
          · intro c₁ hc₁ c₂ hc₂ hne hle
            obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hc₁
            obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hc₂
            have hx_ne : x₁ ≠ x₂ := fun h => hne (congrArg rep h)
            have hf := hrep_incomp x₁ x₂ (List.mem_filter.mp hx₁).2 (List.mem_filter.mp hx₂).2 hx_ne
            exact Bool.false_ne_true (hf.symm.trans hle)
        have hlen := hlist_le L hantiL
        dsimp only [L, Xs] at hlen
        rw [List.length_map] at hlen
        exact hlen
      · -- Bound `|B ∩ Y| ≤ w`
        let Ys := (finList q).filter (bagY b)
        let L := Ys.map (BipIntentCode.high ( _E := E ))
        have hndL : L.Nodup := nodup_map_inj_local
          (fun _ _ h => BipIntentCode.high.inj h)
          (nodup_filter_bool (bagY b) (nodup_finList q))
        have hantiL : IsAntichainList (fun _ : BipIntentCode E => True)
            (fun c₁ c₂ => bipCodeLe c₁ c₂ = true) (bagC b) L := by
          refine ⟨hndL, ?_, ?_⟩
          · intro c hc
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
            exact ⟨trivial, (List.mem_filter.mp hy).2⟩
          · intro c₁ hc₁ c₂ hc₂ hne hle
            obtain ⟨y₁, _, rfl⟩ := List.mem_map.mp hc₁
            obtain ⟨y₂, _, rfl⟩ := List.mem_map.mp hc₂
            dsimp only [bipCodeLe] at hle
            exact hne (congrArg BipIntentCode.high (of_decide_eq_true hle))
        have hlen := hlist_le L hantiL
        dsimp only [L, Ys] at hlen
        rw [List.length_map] at hlen
        exact hlen
  · -- Direction 2: `BipChargeLe E w → BipCodeBagWidthLe E w`
    rintro ⟨m, t, bagX, bagY, rootX, rootY, hrootX, hrootY, hcovE, hcharge⟩
    let hx0 : Fin p := ⟨0, by omega⟩
    have hw_pos : 1 ≤ w := by
      have hmem0 : hx0 ∈ (finList p).filter (bagX (rootX hx0)) :=
        List.mem_filter.mpr ⟨mem_finList hx0, (hrootX hx0).mem⟩
      have hpos_len : 1 ≤ ((finList p).filter (bagX (rootX hx0))).length := by
        cases hfl : (finList p).filter (bagX (rootX hx0)) with
        | nil => rw [hfl] at hmem0; exact False.elim (List.not_mem_nil hmem0)
        | cons _ _ => simp
      exact Nat.le_trans hpos_len (hcharge (rootX hx0)).1
    let witBag : Fin mE → Fin m := fun e =>
      Classical.choose (hcovE (edgeEndX E e) (edgeEndY E e) (edge_valid E e))
    have hwitX : ∀ e : Fin mE, bagX (witBag e) (edgeEndX E e) = true :=
      fun e => (Classical.choose_spec (hcovE (edgeEndX E e) (edgeEndY E e) (edge_valid E e))).1
    have hwitY : ∀ e : Fin mE, bagY (witBag e) (edgeEndY E e) = true :=
      fun e => (Classical.choose_spec (hcovE (edgeEndX E e) (edgeEndY E e) (edge_valid E e))).2
    let oldNode : Fin m → Fin (m + mE) := fun b => ⟨b.val, by omega⟩
    let leafNode : Fin mE → Fin (m + mE) := fun e => ⟨m + e.val, by omega⟩
    let t' : FinRootedTree (m + mE) := {
      root := oldNode t.root
      parent := fun u =>
        if hu : u.val < m then oldNode (t.parent ⟨u.val, hu⟩)
        else oldNode (witBag ⟨u.val - m, by omega⟩)
      depth := fun u =>
        if hu : u.val < m then t.depth ⟨u.val, hu⟩
        else t.depth (witBag ⟨u.val - m, by omega⟩) + 1
      depth_root := by dsimp [oldNode]; rw [dif_pos t.root.isLt]; exact t.depth_root
      parent_root := by dsimp [oldNode]; rw [dif_pos t.root.isLt]; exact congrArg oldNode t.parent_root
      depth_parent := by
        intro u hne
        by_cases hu : u.val < m
        · rw [dif_pos hu, dif_pos hu, dif_pos (t.parent ⟨u.val, hu⟩).isLt]
          have hne_b : (⟨u.val, hu⟩ : Fin m) ≠ t.root :=
            fun h => hne (Fin.ext (by dsimp only [oldNode]; exact congrArg Fin.val h))
          exact t.depth_parent ⟨u.val, hu⟩ hne_b
        · rw [dif_neg hu, dif_neg hu]
          dsimp only [oldNode]
          rw [dif_pos (witBag ⟨u.val - m, by omega⟩).isLt]
    }
    have hiter_old : ∀ (k : Nat) (b : Fin m),
        iterParent t' k (oldNode b) = oldNode (iterParent t k b) := by
      intro k
      induction k with
      | zero => intro b; rfl
      | succ k ih =>
        intro b
        dsimp only [iterParent, t', oldNode]
        rw [dif_pos b.isLt]
        exact ih (t.parent b)
    have hanc_old_iff : ∀ a b : Fin m, anc t' (oldNode a) (oldNode b) ↔ anc t a b := by
      intro a b
      dsimp only [anc, t', oldNode]
      rw [dif_pos a.isLt, dif_pos b.isLt, hiter_old]
      constructor
      · rintro ⟨hd, hp⟩; exact ⟨hd, Fin.ext (Fin.mk.inj hp)⟩
      · rintro ⟨hd, hp⟩; exact ⟨hd, congrArg oldNode hp⟩
    have hanc_from_leaf : ∀ (e : Fin mE) (u : Fin (m + mE)),
        anc t' (leafNode e) u → u = leafNode e := by
      intro e u ⟨_, hp⟩
      by_cases hu : u.val < m
      · exfalso
        have hexp : iterParent t' (t'.depth u - t'.depth (leafNode e)) (oldNode ⟨u.val, hu⟩) = leafNode e :=
          hp
        rw [hiter_old] at hexp
        have := Fin.mk.inj hexp
        dsimp only [oldNode, leafNode] at this
        have := (iterParent t (t'.depth u - t'.depth (leafNode e)) ⟨u.val, hu⟩).isLt
        omega
      · by_cases h0 : t'.depth u - t'.depth (leafNode e) = 0
        · rw [h0] at hp; exact hp
        · exfalso
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [hk] at hp
          dsimp only [iterParent, t'] at hp
          rw [dif_neg hu, hiter_old] at hp
          have := congrArg Fin.val hp
          dsimp only [oldNode, leafNode] at this
          have := (iterParent t k (witBag ⟨u.val - m, by omega⟩)).isLt
          omega
    let bagC : Fin (m + mE) → BipIntentCode E → Bool := fun u c =>
      if hu : u.val < m then
        let b : Fin m := ⟨u.val, hu⟩
        match c with
        | .bot => true
        | .single x => bagX b x
        | .partX => true
        | .priv _ => false
        | .high y => bagY b y
        | .top => true
      else
        let e : Fin mE := ⟨u.val - m, by omega⟩
        match c with
        | .single x => decide (x = edgeEndX E e)
        | .priv e' => decide (e' = e)
        | .high y => decide (y = edgeEndY E e)
        | _ => false
    let rootC : BipIntentCode E → Fin (m + mE) := fun c =>
      match c with
      | .bot => oldNode t.root
      | .single x => oldNode (rootX x)
      | .partX => oldNode t.root
      | .priv e => leafNode e
      | .high y => oldNode (rootY y)
      | .top => oldNode t.root
    have hroot_all_old : Root t' (fun u => u.val < m) (oldNode t.root) := by
      refine ⟨t.root.isLt, ?_, ?_⟩
      · intro u hu
        have hu_eq : u = oldNode ⟨u.val, hu⟩ := Fin.ext rfl
        rw [hu_eq, hanc_old_iff]
        refine ⟨by rw [t.depth_root]; exact Nat.zero_le _, ?_⟩
        have hiter_root : ∀ (k : Nat) (b : Fin m), t.depth b ≤ k → iterParent t k b = t.root := by
          intro k
          induction k with
          | zero =>
            intro b hb
            exact eq_root_of_depth_zero t (Nat.eq_zero_of_le_zero hb)
          | succ k ih =>
            intro b hb
            dsimp only [iterParent]
            by_cases hbr : b = t.root
            · subst hbr; rw [t.parent_root]; exact ih t.root (by rw [t.depth_root]; omega)
            · have hp := t.depth_parent b hbr
              exact ih (t.parent b) (by omega)
        exact hiter_root _ _ (by rw [t.depth_root]; omega)
      · intro x y hx _ hay
        obtain ⟨_, hpy⟩ := hay
        have hx_eq : x = oldNode ⟨x.val, hx⟩ := Fin.ext rfl
        rw [hx_eq, hiter_old] at hpy
        rw [← hpy]
        exact (iterParent t _ _).isLt
    have hroot_ext_subtree : ∀ (P₀ : Fin m → Bool) (r₀ : Fin m)
        (h₀ : Root t (fun b => P₀ b = true) r₀)
        (inc : Fin mE → Bool)
        (hinc_wit : ∀ e : Fin mE, inc e = true → P₀ (witBag e) = true),
        Root t' (fun u => if hu : u.val < m then P₀ ⟨u.val, hu⟩ = true
                          else inc ⟨u.val - m, by omega⟩ = true) (oldNode r₀) := by
      intro P₀ r₀ h₀ inc hinc_wit
      refine ⟨by dsimp [oldNode]; rw [dif_pos r₀.isLt]; exact h₀.mem, ?_, ?_⟩
      · intro u hu_mem
        by_cases hu : u.val < m
        · rw [dif_pos hu] at hu_mem
          have hu_eq : u = oldNode ⟨u.val, hu⟩ := Fin.ext rfl
          rw [hu_eq, hanc_old_iff]
          exact h₀.above hu_mem
        · rw [dif_neg hu] at hu_mem
          let e : Fin mE := ⟨u.val - m, by omega⟩
          have hu_eq : u = leafNode e := Fin.ext (by dsimp [leafNode, e]; omega)
          have hpar_eq : t'.parent (leafNode e) = oldNode (witBag e) := by
            dsimp [t', leafNode, oldNode]
            have hnm : ¬ (m + e.val < m) := by omega
            rw [dif_neg hnm]
            have he_eq : (⟨m + e.val - m, by omega⟩ : Fin mE) = e := Fin.ext (by dsimp only; omega)
            rw [he_eq]
          have hanc1 : anc t' (oldNode r₀) (oldNode (witBag e)) :=
            (hanc_old_iff r₀ (witBag e)).mpr (h₀.above (hinc_wit e hu_mem))
          have hanc2 : anc t' (oldNode (witBag e)) (leafNode e) := by
            rw [← hpar_eq]; exact anc_parent t' (leafNode e)
          rw [hu_eq]
          exact anc_trans t' hanc1 hanc2
      · intro x y hx_mem hry hyx
        by_cases hy : y.val < m
        · rw [dif_pos hy]
          have hy_eq : y = oldNode ⟨y.val, hy⟩ := Fin.ext rfl
          have hry_old : anc t r₀ ⟨y.val, hy⟩ := by
            rw [← hanc_old_iff]; rw [← hy_eq]; exact hry
          by_cases hx : x.val < m
          · rw [dif_pos hx] at hx_mem
            have hx_eq : x = oldNode ⟨x.val, hx⟩ := Fin.ext rfl
            have hyx_old : anc t ⟨y.val, hy⟩ ⟨x.val, hx⟩ := by
              rw [← hanc_old_iff, ← hy_eq, ← hx_eq]; exact hyx
            exact h₀.path hx_mem hry_old hyx_old
          · rw [dif_neg hx] at hx_mem
            let e : Fin mE := ⟨x.val - m, by omega⟩
            obtain ⟨_, hpyx⟩ := hyx
            have hd_strict : t'.depth y < t'.depth x := by
              apply Classical.byContradiction
              intro hnge
              have h0 : t'.depth x - t'.depth y = 0 := by omega
              rw [h0] at hpyx
              dsimp [iterParent] at hpyx
              rw [← hpyx] at hy
              exact hx hy
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t'.depth x - t'.depth y ≠ 0)
            rw [hk] at hpyx
            dsimp only [iterParent, t'] at hpyx
            rw [dif_neg hx] at hpyx
            have hanc_yw : anc t ⟨y.val, hy⟩ (witBag e) := by
              refine ⟨?_, ?_⟩
              · dsimp only [t', e] at hd_strict ⊢
                rw [dif_pos hy, dif_neg hx] at hd_strict
                omega
              · have hkeq : k = t.depth (witBag e) - t.depth ⟨y.val, hy⟩ := by
                  dsimp only [t', e] at hk ⊢
                  rw [dif_neg hx, dif_pos hy] at hk
                  omega
                rw [hiter_old] at hpyx
                rw [← hkeq]
                dsimp only [e]
                apply Fin.ext
                have hv := congrArg Fin.val hpyx
                dsimp only [oldNode] at hv ⊢
                exact hv
            exact h₀.path (hinc_wit e hx_mem) hry_old hanc_yw
        · have hyx_eq : x = y := by
            let ey : Fin mE := ⟨y.val - m, by omega⟩
            have hy_eq : y = leafNode ey := Fin.ext (by dsimp [leafNode, ey]; omega)
            rw [hy_eq] at hyx
            exact (hanc_from_leaf ey x hyx).trans hy_eq.symm
          rw [← hyx_eq]; exact hx_mem
    refine ⟨m + mE, t', bagC, rootC, ?_, ?_, ?_⟩
    · -- `Root t'` for each `c : BipIntentCode E`
      intro c _
      cases c with
      | bot =>
        have hpred : (fun u : Fin (m + mE) => bagC u .bot = true) = (fun u => u.val < m) := by
          funext u; dsimp only [bagC]; split <;> simp [*]
        rw [hpred]; exact hroot_all_old
      | partX =>
        have hpred : (fun u : Fin (m + mE) => bagC u .partX = true) = (fun u => u.val < m) := by
          funext u; dsimp only [bagC]; split <;> simp [*]
        rw [hpred]; exact hroot_all_old
      | top =>
        have hpred : (fun u : Fin (m + mE) => bagC u .top = true) = (fun u => u.val < m) := by
          funext u; dsimp only [bagC]; split <;> simp [*]
        rw [hpred]; exact hroot_all_old
      | single x =>
        have hpred : (fun u : Fin (m + mE) => bagC u (.single x) = true) =
            (fun u => if hu : u.val < m then bagX ⟨u.val, hu⟩ x = true
                      else decide (x = edgeEndX E ⟨u.val - m, by omega⟩) = true) := by
          funext u; dsimp only [bagC]; split <;> rfl
        dsimp only [rootC]
        rw [hpred]
        exact hroot_ext_subtree (fun b => bagX b x) (rootX x) (hrootX x)
          (fun e => decide (x = edgeEndX E e))
          (fun e he => by rw [of_decide_eq_true he]; exact hwitX e)
      | high y =>
        have hpred : (fun u : Fin (m + mE) => bagC u (.high y) = true) =
            (fun u => if hu : u.val < m then bagY ⟨u.val, hu⟩ y = true
                      else decide (y = edgeEndY E ⟨u.val - m, by omega⟩) = true) := by
          funext u; dsimp only [bagC]; split <;> rfl
        dsimp only [rootC]
        rw [hpred]
        exact hroot_ext_subtree (fun b => bagY b y) (rootY y) (hrootY y)
          (fun e => decide (y = edgeEndY E e))
          (fun e he => by rw [of_decide_eq_true he]; exact hwitY e)
      | priv e =>
        have hpred : (fun u : Fin (m + mE) => bagC u (.priv e) = true) = (fun u => u = leafNode e) := by
          funext u
          apply propext
          dsimp only [bagC]
          split
          · rename_i hu
            simp only [Bool.false_eq_true, false_iff]
            intro heq; rw [heq] at hu; dsimp [leafNode] at hu; omega
          · rename_i hu
            simp only [decide_eq_true_iff, Fin.ext_iff, leafNode]
            omega
        dsimp only [rootC]
        rw [hpred]
        refine ⟨rfl, fun {x} hx => hx ▸ anc_refl t' _, fun {x y} hx h1 _ => ?_⟩
        subst hx
        exact (hanc_from_leaf e y h1)
    · -- Witness every `CarrierCover` on `BipIntentCode E`
      intro c₁ c₂ hcov
      have hbc := (bipCode_posetCover_iff hp hq c₁ c₂).mp hcov
      cases c₁ <;> cases c₂ <;> dsimp only [bipCodeCover] at hbc <;>
        (try exact False.elim (Bool.false_ne_true hbc))
      · rename_i x
        refine ⟨oldNode (rootX x), ?_, ?_⟩ <;>
          (dsimp only [bagC, oldNode]; rw [dif_pos (rootX x).isLt])
        exact (hrootX x).mem
      · rename_i x
        refine ⟨oldNode (rootX x), ?_, ?_⟩ <;>
          (dsimp only [bagC, oldNode]; rw [dif_pos (rootX x).isLt])
        exact (hrootX x).mem
      · rename_i x e
        have hex : x = edgeEndX E e := of_decide_eq_true hbc
        refine ⟨leafNode e, ?_, ?_⟩ <;>
          (dsimp only [bagC, leafNode]; rw [dif_neg (by omega : ¬ (m + e.val < m))])
        · exact decide_eq_true (by rw [hex]; congr 1; exact Fin.ext (by dsimp only; omega))
        · exact decide_eq_true (Fin.ext (by dsimp only; omega))
      · rename_i y
        refine ⟨oldNode (rootY y), ?_, ?_⟩ <;>
          (dsimp only [bagC, oldNode]; rw [dif_pos (rootY y).isLt])
        exact (hrootY y).mem
      · rename_i e y
        have hey : edgeEndY E e = y := of_decide_eq_true hbc
        refine ⟨leafNode e, ?_, ?_⟩ <;>
          (dsimp only [bagC, leafNode]; rw [dif_neg (by omega : ¬ (m + e.val < m))])
        · exact decide_eq_true (Fin.ext (by dsimp only; omega))
        · exact decide_eq_true (by rw [← hey]; congr 1; exact Fin.ext (by dsimp only; omega))
      · rename_i y
        refine ⟨oldNode (rootY y), ?_, ?_⟩ <;>
          (dsimp only [bagC, oldNode]; rw [dif_pos (rootY y).isLt])
        exact (hrootY y).mem
    · -- Antichain width `≤ w` in every bag `u : Fin (m + mE)`
      intro u
      apply (bagAntichainLe_iff_antichainList_le
        (P := fun _ : BipIntentCode E => True)
        (sub := fun c₁ c₂ => bipCodeLe c₁ c₂ = true)
        (fun c _ => bipCodeLe_refl c) (bagC u) w).mpr
      intro L ⟨hndL, hmemL, hantiL⟩
      by_cases hu : u.val < m
      · -- Original node `oldNode b`: only `.bot, .single x, .partX, .high y, .top` can appear
        let b : Fin m := ⟨u.val, hu⟩
        by_cases hlen1 : L.length ≤ 1
        · exact Nat.le_trans hlen1 hw_pos
        · obtain ⟨c₀, c₁, rest, hLeq⟩ : ∃ c₀ c₁ rest, L = c₀ :: c₁ :: rest := by
            cases L with
            | nil => simp at hlen1
            | cons a as =>
              cases as with
              | nil => simp at hlen1
              | cons a₂ rest => exact ⟨a, a₂, rest, rfl⟩
          have hc₀_ne_c₁ : c₀ ≠ c₁ := by
            rw [hLeq, List.nodup_cons] at hndL
            exact fun h => hndL.1 (h ▸ List.mem_cons_self)
          have hno_univ : ∀ c ∈ L,
              (∃ x : Fin p, bagX b x = true ∧ c = .single x) ∨
              (∃ y : Fin q, bagY b y = true ∧ c = .high y) := by
            intro c hc
            have hc_bag : bagC u c = true := (hmemL c hc).2
            dsimp only [bagC] at hc_bag
            rw [dif_pos hu] at hc_bag
            obtain ⟨other, hother_mem, hc_ne_other⟩ : ∃ other ∈ L, c ≠ other := by
              by_cases heq : c = c₀
              · refine ⟨c₁, ?_, heq ▸ hc₀_ne_c₁⟩
                rw [hLeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · refine ⟨c₀, ?_, heq⟩
                rw [hLeq]; exact List.mem_cons_self
            have hother_bag : bagC u other = true := (hmemL other hother_mem).2
            dsimp only [bagC] at hother_bag
            rw [dif_pos hu] at hother_bag
            cases c with
            | bot =>
              exfalso
              exact hantiL .bot hc other hother_mem hc_ne_other (by cases other <;> rfl)
            | top =>
              exfalso
              exact hantiL other hother_mem .top hc hc_ne_other.symm (by cases other <;> rfl)
            | priv _ => nomatch hc_bag
            | partX =>
              exfalso
              cases other with
              | bot => exact hantiL .bot hother_mem .partX hc hc_ne_other.symm rfl
              | single _ => exact hantiL _ hother_mem .partX hc hc_ne_other.symm rfl
              | partX => exact hc_ne_other rfl
              | priv _ => nomatch hother_bag
              | high _ => exact hantiL .partX hc _ hother_mem hc_ne_other rfl
              | top => exact hantiL .partX hc .top hother_mem hc_ne_other rfl
            | single x => exact .inl ⟨x, hc_bag, rfl⟩
            | high y => exact .inr ⟨y, hc_bag, rfl⟩
          rcases hno_univ c₀ (by rw [hLeq]; exact List.mem_cons_self) with
            ⟨x₀, _, hc₀_eq⟩ | ⟨y₀, _, hc₀_eq⟩
          · -- `c₀ = .single x₀`: every element of `L` must be `.single x` (`bagX b x = true`)
            have hallX : ∀ c ∈ L, ∃ x : Fin p, bagX b x = true ∧ c = .single x := by
              intro c hc
              rcases hno_univ c hc with hx | ⟨y, _, hcy⟩
              · exact hx
              · exfalso
                have hc₀_mem : c₀ ∈ L := by rw [hLeq]; exact List.mem_cons_self
                have hne : c₀ ≠ c := by rw [hc₀_eq, hcy]; simp
                exact hantiL c₀ hc₀_mem c hc hne (by rw [hc₀_eq, hcy]; rfl)
            let projX : BipIntentCode E → Fin p := fun c =>
              match c with
              | .single x => x
              | _ => hx0
            have hnd_map : (L.map projX).Nodup := by
              clear hLeq hc₀_ne_c₁ hc₀_eq hno_univ hantiL hmemL hlen1
              induction L with
              | nil => exact List.Pairwise.nil
              | cons a as ih =>
                rw [List.nodup_cons] at hndL
                simp only [List.map_cons, List.nodup_cons, List.mem_map]
                obtain ⟨xa, _, rfl⟩ := hallX a List.mem_cons_self
                refine ⟨?_, ih hndL.2 (fun z hz => hallX z (List.mem_cons_of_mem _ hz))⟩
                rintro ⟨a', ha', heq⟩
                obtain ⟨xa', _, rfl⟩ := hallX a' (List.mem_cons_of_mem _ ha')
                dsimp only [projX] at heq
                subst heq
                exact hndL.1 ha'
            have hsub_map : ∀ x ∈ L.map projX, x ∈ (finList p).filter (bagX b) := by
              intro x hx
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
              obtain ⟨xc, hbx, rfl⟩ := hallX c hc
              exact List.mem_filter.mpr ⟨mem_finList xc, hbx⟩
            have hle := nodup_length_le_of_subset hnd_map hsub_map
            rw [List.length_map] at hle
            exact Nat.le_trans hle (hcharge b).1
          · -- `c₀ = .high y₀`: every element of `L` must be `.high y` (`bagY b y = true`)
            have hy_def : Fin q := ⟨0, by omega⟩
            have hallY : ∀ c ∈ L, ∃ y : Fin q, bagY b y = true ∧ c = .high y := by
              intro c hc
              rcases hno_univ c hc with ⟨x, _, hcx⟩ | hy
              · exfalso
                have hc₀_mem : c₀ ∈ L := by rw [hLeq]; exact List.mem_cons_self
                have hne : c ≠ c₀ := by rw [hcx, hc₀_eq]; simp
                exact hantiL c hc c₀ hc₀_mem hne (by rw [hcx, hc₀_eq]; rfl)
              · exact hy
            let projY : BipIntentCode E → Fin q := fun c =>
              match c with
              | .high y => y
              | _ => hy_def
            have hnd_map : (L.map projY).Nodup := by
              clear hLeq hc₀_ne_c₁ hc₀_eq hno_univ hantiL hmemL hlen1
              induction L with
              | nil => exact List.Pairwise.nil
              | cons a as ih =>
                rw [List.nodup_cons] at hndL
                simp only [List.map_cons, List.nodup_cons, List.mem_map]
                obtain ⟨ya, _, rfl⟩ := hallY a List.mem_cons_self
                refine ⟨?_, ih hndL.2 (fun z hz => hallY z (List.mem_cons_of_mem _ hz))⟩
                rintro ⟨a', ha', heq⟩
                obtain ⟨ya', _, rfl⟩ := hallY a' (List.mem_cons_of_mem _ ha')
                dsimp only [projY] at heq
                subst heq
                exact hndL.1 ha'
            have hsub_map : ∀ y ∈ L.map projY, y ∈ (finList q).filter (bagY b) := by
              intro y hy
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              obtain ⟨yc, hby, rfl⟩ := hallY c hc
              exact List.mem_filter.mpr ⟨mem_finList yc, hby⟩
            have hle := nodup_length_le_of_subset hnd_map hsub_map
            rw [List.length_map] at hle
            exact Nat.le_trans hle (hcharge b).2
      · -- Leaf node `leafNode e`: bag `{.single x_e, .priv e, .high y_e}` is a 3-element chain!
        let e : Fin mE := ⟨u.val - m, by omega⟩
        have hchain_leaf : ∀ c₁ c₂ : BipIntentCode E,
            bagC u c₁ = true → bagC u c₂ = true →
            bipCodeLe c₁ c₂ = true ∨ bipCodeLe c₂ c₁ = true := by
          intro c₁ c₂ hb1 hb2
          dsimp only [bagC] at hb1 hb2
          rw [dif_neg hu] at hb1 hb2
          have hmem_leaf : ∀ c : BipIntentCode E,
              (match c with
               | .single x => decide (x = edgeEndX E e)
               | .priv e' => decide (e' = e)
               | .high y => decide (y = edgeEndY E e)
               | _ => false) = true →
              c = .single (edgeEndX E e) ∨ c = .priv e ∨ c = .high (edgeEndY E e) := by
            intro c hc
            cases c <;> (try exact False.elim (Bool.false_ne_true hc))
            · exact .inl (congrArg BipIntentCode.single (of_decide_eq_true hc))
            · exact .inr (.inl (congrArg BipIntentCode.priv (of_decide_eq_true hc)))
            · exact .inr (.inr (congrArg BipIntentCode.high (of_decide_eq_true hc)))
          rcases hmem_leaf c₁ hb1 with rfl | rfl | rfl <;>
            rcases hmem_leaf c₂ hb2 with rfl | rfl | rfl <;>
            simp [bipCodeLe]
        have hlen1 : L.length ≤ 1 := by
          cases L with
          | nil => exact Nat.zero_le 1
          | cons c₀ rest =>
            cases rest with
            | nil => exact Nat.le_refl 1
            | cons c₁ rest' =>
              exfalso
              rw [List.nodup_cons] at hndL
              have hne : c₀ ≠ c₁ := fun h => hndL.1 (h ▸ List.mem_cons_self)
              have hb0 := (hmemL c₀ List.mem_cons_self).2
              have hb1 := (hmemL c₁ (List.mem_cons_of_mem _ List.mem_cons_self)).2
              rcases hchain_leaf c₀ c₁ hb0 hb1 with hle | hle
              · exact hantiL c₀ List.mem_cons_self c₁
                  (List.mem_cons_of_mem _ List.mem_cons_self) hne hle
              · exact hantiL c₁ (List.mem_cons_of_mem _ List.mem_cons_self) c₀
                  List.mem_cons_self hne.symm hle
        exact Nat.le_trans hlen1 hw_pos

/-! ### 5D. Bipartite Forests (`w = 1` Characterization) & Even-Cycle Corollary 4 (`w(A(C_{2k})) = 2`) -/

/-- Simple undirected adjacency matrix on `Fin (p + q)` induced by `E : Fin p → Fin q → Bool`. -/
def bipGraphAdj {p q : Nat} (E : Fin p → Fin q → Bool) (u v : Fin (p + q)) : Bool :=
  if hu : u.val < p then
    if hv : v.val < p then false
    else E ⟨u.val, hu⟩ ⟨v.val - p, by omega⟩
  else
    if hv : v.val < p then E ⟨v.val, hv⟩ ⟨u.val - p, by omega⟩
    else false

/-- Complete bipartite adjacency `K_{p,q}` on `Fin (p + q)` (opposite parts). -/
def bipPartDiff (p q : Nat) (u v : Fin (p + q)) : Bool :=
  decide ((u.val < p) ≠ (v.val < p))

theorem bipGraphAdj_irrefl {p q : Nat} (E : Fin p → Fin q → Bool) (u : Fin (p + q)) :
    bipGraphAdj E u u = false := by
  dsimp only [bipGraphAdj]
  by_cases hu : u.val < p <;> simp [hu]

theorem bipGraphAdj_symm {p q : Nat} (E : Fin p → Fin q → Bool) (u v : Fin (p + q)) :
    bipGraphAdj E u v = bipGraphAdj E v u := by
  dsimp only [bipGraphAdj]
  by_cases hu : u.val < p <;> by_cases hv : v.val < p <;> simp [hu, hv]

theorem bipGraphAdj_bipartite {p q : Nat} {E : Fin p → Fin q → Bool} {u v : Fin (p + q)}
    (h : bipGraphAdj E u v = true) : (u.val < p) ↔ ¬ (v.val < p) := by
  dsimp only [bipGraphAdj] at h
  by_cases hu : u.val < p <;> by_cases hv : v.val < p <;> simp [hu, hv] at h ⊢

/-- Acyclicity of the bipartite graph `F = (Fin p, Fin q; E)`: no simple cycle of length `≥ 4`
(triangles are already impossible by bipartiteness). -/
def IsBipartiteForest {p q : Nat} (E : Fin p → Fin q → Bool) : Prop :=
  ¬ ∃ cyc : List (Fin (p + q)), SimpleCycle (fun u v => bipGraphAdj E u v = true) cyc

/-- Every PEO graph `D` whose edges cross a bipartition has no simple cycles of length `≥ 4`:
the minimum-`pos` vertex on any simple cycle has two distinct cycle neighbors whose simplicial
chord closes a triangle, violating bipartiteness. -/
private theorem peo_bipartite_acyclic {p q : Nat} {D : Fin (p + q) → Fin (p + q) → Bool}
    {pos : Fin (p + q) → Nat}
    (hpeo : IsPEO D pos)
    (hbip : ∀ u v : Fin (p + q), D u v = true → ((u.val < p) ↔ ¬ (v.val < p))) :
    ¬ ∃ cyc : List (Fin (p + q)), SimpleCycle (fun u v => D u v = true) cyc := by
  obtain ⟨_, hsym, hinj, hsimp⟩ := hpeo
  rintro ⟨cyc, hlen, hnd, hedge⟩
  let k := cyc.length
  obtain ⟨⟨i₀, hi₀⟩, hmin⟩ := exists_argmin_fin k (by omega) (fun t => pos (cyc[t.val]'t.isLt))
  let pr := cycPrev k i₀
  let nx := cycNext k i₀
  have hpr : pr < k := cycPrev_lt hi₀
  have hnx : nx < k := cycNext_lt hi₀
  have hpri : pr ≠ i₀ := by unfold pr cycPrev; split <;> omega
  have hnxi : nx ≠ i₀ := by unfold nx cycNext; split <;> omega
  have hprnx : pr ≠ nx := by unfold pr nx cycPrev cycNext; split <;> split <;> omega
  have hvpr : cyc[pr] ≠ cyc[i₀] := getElem_ne_of_nodup hnd hpr hi₀ hpri
  have hvnx : cyc[nx] ≠ cyc[i₀] := getElem_ne_of_nodup hnd hnx hi₀ hnxi
  have hvprnx : cyc[pr] ≠ cyc[nx] := getElem_ne_of_nodup hnd hpr hnx hprnx
  have hlt_pr : pos cyc[i₀] < pos cyc[pr] := by
    have hle : pos cyc[i₀] ≤ pos cyc[pr] := hmin ⟨pr, hpr⟩
    have hne : pos cyc[i₀] ≠ pos cyc[pr] := fun heq => hvpr (hinj _ _ heq.symm)
    omega
  have hlt_nx : pos cyc[i₀] < pos cyc[nx] := by
    have hle : pos cyc[i₀] ≤ pos cyc[nx] := hmin ⟨nx, hnx⟩
    have hne : pos cyc[i₀] ≠ pos cyc[nx] := fun heq => hvnx (hinj _ _ heq.symm)
    omega
  have hep_raw := hedge pr hpr
  have hnp_eq : cycNext k pr = i₀ := cycNext_prev hi₀
  have hep : D cyc[i₀] cyc[pr] = true := by
    rw [hsym]
    have hget : cyc[cycNext k pr]'(cycNext_lt hpr) = cyc[i₀]'hi₀ := by simp [hnp_eq]
    rw [← hget]
    exact hep_raw
  have hen : D cyc[i₀] cyc[nx] = true := hedge i₀ hi₀
  have hchord : D cyc[pr] cyc[nx] = true :=
    hsimp cyc[i₀] cyc[pr] cyc[nx] hep hen hlt_pr hlt_nx hvprnx
  have hb1 := hbip cyc[i₀] cyc[pr] hep
  have hb2 := hbip cyc[i₀] cyc[nx] hen
  have hb3 := hbip cyc[pr] cyc[nx] hchord
  by_cases h0 : (cyc[i₀]'hi₀).val < p
  · have h1 : ¬ (cyc[pr]'hpr).val < p := hb1.mp h0
    have h2 : ¬ (cyc[nx]'hnx).val < p := hb2.mp h0
    by_cases hnx_lt : (cyc[nx]'hnx).val < p
    · exact h2 hnx_lt
    · exact h1 (hb3.mpr hnx_lt)
  · have h1 : (cyc[pr]'hpr).val < p := by
      by_cases hpr_lt : (cyc[pr]'hpr).val < p
      · exact hpr_lt
      · exact absurd (hb1.mpr hpr_lt) h0
    have h2 : (cyc[nx]'hnx).val < p := by
      by_cases hnx_lt : (cyc[nx]'hnx).val < p
      · exact hnx_lt
      · exact absurd (hb2.mpr hnx_lt) h0
    exact (hb3.mp h1) h2

private def takeN {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, a :: as => a :: takeN k as

private theorem mem_of_mem_takeN {α : Type} : ∀ {k : Nat} {L : List α} {x : α},
    x ∈ takeN k L → x ∈ L
  | 0, _, _, h => nomatch h
  | _ + 1, [], _, h => nomatch h
  | _ + 1, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_takeN hm)

private theorem nodup_takeN {α : Type} : ∀ (k : Nat) {L : List α}, L.Nodup → (takeN k L).Nodup
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | k + 1, _ :: as, hnd => by
    rw [List.nodup_cons] at hnd
    dsimp only [takeN]
    rw [List.nodup_cons]
    exact ⟨fun hm => hnd.1 (mem_of_mem_takeN hm), nodup_takeN k hnd.2⟩

private theorem length_takeN_of_le {α : Type} : ∀ {k : Nat} {L : List α},
    k ≤ L.length → (takeN k L).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => by simp at h
  | k + 1, _ :: as, h => by
    dsimp only [takeN, List.length_cons] at h ⊢
    rw [length_takeN_of_le (by omega)]

private theorem getElem_takeN {α : Type} : ∀ {k : Nat} {L : List α} {i : Nat}
    (hk : k ≤ L.length) (hi : i < (takeN k L).length),
    (takeN k L)[i]'hi = L[i]'(by have := length_takeN_of_le hk; omega)
  | 0, _, _, _, hi => nomatch hi
  | _ + 1, [], _, hk, _ => by simp at hk
  | _ + 1, _ :: _, 0, _, _ => rfl
  | k + 1, _ :: as, i + 1, hk, hi => by
    have hi' : i < (takeN k as).length := by simp [takeN] at hi; omega
    exact getElem_takeN (by simp at hk; omega) hi'

private theorem filter_and_ne_eq_filter {α : Type} [DecidableEq α] (P : α → Bool) (u₀ : α) :
    ∀ {L : List α}, u₀ ∉ L → L.filter (fun x => P x && decide (x ≠ u₀)) = L.filter P
  | [], _ => rfl
  | b :: bs, hnot => by
    have hbu₀ : b ≠ u₀ := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_bs : u₀ ∉ bs := fun h => hnot (List.mem_cons_of_mem _ h)
    have hdec : decide (b ≠ u₀) = true := decide_eq_true hbu₀
    simp only [List.filter_cons, hdec, Bool.and_true]
    rw [filter_and_ne_eq_filter P u₀ hnot_bs]

private theorem filter_erase_one_len {α : Type} [DecidableEq α] (P : α → Bool) (u₀ : α) :
    ∀ {L : List α}, L.Nodup → u₀ ∈ L → P u₀ = true →
      (L.filter (fun x => P x && decide (x ≠ u₀))).length + 1 = (L.filter P).length
  | [], _, hmem, _ => nomatch hmem
  | a :: as, hnd, hmem, hPu₀ => by
    rw [List.nodup_cons] at hnd
    by_cases hau₀ : a = u₀
    · subst hau₀
      have heq := filter_and_ne_eq_filter P a hnd.1
      have hdec : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
      simp only [List.filter_cons, hPu₀, hdec, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, heq]
    · have hmem_as : u₀ ∈ as := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hau₀
        · exact h
      have ih := filter_erase_one_len P u₀ hnd.2 hmem_as hPu₀
      have hdec : decide (a ≠ u₀) = true := decide_eq_true hau₀
      simp only [List.filter_cons, hdec, Bool.and_true]
      cases P a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem filter_len_le_one_of_eq {N : Nat} (P : Fin N → Bool) (a : Fin N)
    (h : ∀ x : Fin N, P x = true → x = a) :
    ((finList N).filter P).length ≤ 1 := by
  have hsub : ∀ x ∈ (finList N).filter P, x ∈ [a] := by
    intro x hx
    exact List.mem_singleton.mpr (h x (List.mem_filter.mp hx).2)
  exact nodup_length_le_of_subset (nodup_filter_bool P (nodup_finList N)) hsub

private theorem filter_len_le_two_of_two {N : Nat} (P : Fin N → Bool) (a b : Fin N)
    (h : ∀ x : Fin N, P x = true → x = a ∨ x = b) :
    ((finList N).filter P).length ≤ 2 := by
  by_cases hab : a = b
  · subst hab
    exact Nat.le_trans (filter_len_le_one_of_eq P a (fun x hx => (h x hx).elim id id)) (by omega)
  · have hnd2 : ([a, b] : List (Fin N)).Nodup :=
      List.Pairwise.cons (fun y hy => by rw [List.mem_singleton.mp hy]; exact hab)
        (List.Pairwise.cons (fun _ hy => nomatch hy) List.Pairwise.nil)
    have hsub : ∀ x ∈ (finList N).filter P, x ∈ ([a, b] : List (Fin N)) := by
      intro x hx
      rcases h x (List.mem_filter.mp hx).2 with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    exact nodup_length_le_of_subset (nodup_filter_bool P (nodup_finList N)) hsub

/-- Active-vertex-restricted tree-bag decomposition where every bag is a `G`-clique (`≤ 2` vertices). -/
private def HasActiveTreeBagDecomp {N : Nat} (G : Fin N → Fin N → Bool) (active : Fin N → Bool) : Prop :=
  ∃ (m : Nat) (t : FinRootedTree m) (bag : Fin m → Fin N → Bool) (rootOf : Fin N → Fin m),
    (∀ u : Fin N, active u = true → Root t (fun b => bag b u = true) (rootOf u)) ∧
    (∀ u v : Fin N, active u = true → active v = true → u ≠ v → G u v = true →
      ∃ b : Fin m, bag b u = true ∧ bag b v = true) ∧
    (∀ (b : Fin m) (u v : Fin N), u ≠ v → bag b u = true → bag b v = true → G u v = true) ∧
    (∀ (b : Fin m) (u : Fin N), bag b u = true → active u = true)

/-- Attach a single leaf node `⟨m, _⟩` under `wit : Fin m` in a `FinRootedTree m`. -/
private def addLeafTree {m : Nat} (t : FinRootedTree m) (wit : Fin m) : FinRootedTree (m + 1) where
  root := ⟨t.root.val, by omega⟩
  parent := fun u =>
    if hu : u.val < m then ⟨(t.parent ⟨u.val, hu⟩).val, by omega⟩
    else ⟨wit.val, by omega⟩
  depth := fun u =>
    if hu : u.val < m then t.depth ⟨u.val, hu⟩
    else t.depth wit + 1
  depth_root := by dsimp only; rw [dif_pos t.root.isLt]; exact t.depth_root
  parent_root := by
    dsimp only; rw [dif_pos t.root.isLt]
    exact Fin.ext (by dsimp only; exact congrArg Fin.val t.parent_root)
  depth_parent := by
    intro u hu_ne
    by_cases hu : u.val < m
    · rw [dif_pos hu, dif_pos (t.parent ⟨u.val, hu⟩).isLt, dif_pos hu]
      have hne_old : (⟨u.val, hu⟩ : Fin m) ≠ t.root :=
        fun h => hu_ne (Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; exact this))
      exact t.depth_parent ⟨u.val, hu⟩ hne_old
    · rw [dif_neg hu, dif_pos wit.isLt, dif_neg hu]

private theorem addLeafTree_depth_old {m : Nat} (t : FinRootedTree m) (wit b : Fin m) :
    (addLeafTree t wit).depth ⟨b.val, by omega⟩ = t.depth b := by
  dsimp only [addLeafTree]; rw [dif_pos b.isLt]

private theorem addLeafTree_depth_leaf {m : Nat} (t : FinRootedTree m) (wit : Fin m) :
    (addLeafTree t wit).depth ⟨m, by omega⟩ = t.depth wit + 1 := by
  dsimp only [addLeafTree]; rw [dif_neg (by omega : ¬ (m < m))]

private theorem addLeafTree_parent_leaf {m : Nat} (t : FinRootedTree m) (wit : Fin m) :
    (addLeafTree t wit).parent ⟨m, by omega⟩ = ⟨wit.val, by omega⟩ := by
  dsimp only [addLeafTree]; rw [dif_neg (by omega : ¬ (m < m))]

private theorem addLeafTree_iterParent_old {m : Nat} (t : FinRootedTree m) (wit : Fin m) :
    ∀ (k : Nat) (b : Fin m),
      iterParent (addLeafTree t wit) k ⟨b.val, by omega⟩ = ⟨(iterParent t k b).val, by omega⟩
  | 0, _ => rfl
  | k + 1, b => by
    dsimp only [iterParent, addLeafTree]
    rw [dif_pos b.isLt]
    exact addLeafTree_iterParent_old t wit k (t.parent b)

private theorem addLeafTree_anc_old_iff {m : Nat} (t : FinRootedTree m) (wit a b : Fin m) :
    anc (addLeafTree t wit) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ↔ anc t a b := by
  constructor
  · rintro ⟨hd, hp⟩
    rw [addLeafTree_depth_old, addLeafTree_depth_old] at hd hp
    rw [addLeafTree_iterParent_old] at hp
    refine ⟨hd, Fin.ext ?_⟩
    have hval := congrArg Fin.val hp
    simp at hval
    exact hval
  · rintro ⟨hd, hp⟩
    refine ⟨?_, ?_⟩
    · rw [addLeafTree_depth_old, addLeafTree_depth_old]; exact hd
    · rw [addLeafTree_depth_old, addLeafTree_depth_old, addLeafTree_iterParent_old]
      exact Fin.ext (by simp [hp])

private theorem addLeafTree_anc_leaf {m : Nat} (t : FinRootedTree m) (wit : Fin m)
    (u : Fin (m + 1))
    (ha : anc (addLeafTree t wit) ⟨m, by omega⟩ u) : u = ⟨m, by omega⟩ := by
  obtain ⟨_, hp⟩ := ha
  by_cases hu : u.val < m
  · exfalso
    let k_step := (addLeafTree t wit).depth u - (addLeafTree t wit).depth ⟨m, by omega⟩
    have hp' : iterParent (addLeafTree t wit) k_step u = ⟨m, by omega⟩ := hp
    have h_eq : u = ⟨(⟨u.val, hu⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
    rw [h_eq, addLeafTree_iterParent_old] at hp'
    have hlt : (iterParent t k_step ⟨u.val, hu⟩).val < m := (iterParent t k_step ⟨u.val, hu⟩).isLt
    have hval := congrArg Fin.val hp'
    simp at hval
    omega
  · have := u.isLt
    exact Fin.ext (by dsimp only; omega)

private theorem addLeafTree_anc_to_leaf_iff {m : Nat} (t : FinRootedTree m) (wit a : Fin m) :
    anc (addLeafTree t wit) ⟨a.val, by omega⟩ ⟨m, by omega⟩ ↔ anc t a wit := by
  constructor
  · rintro ⟨hd, hp⟩
    rw [addLeafTree_depth_old, addLeafTree_depth_leaf] at hd hp
    by_cases hle : t.depth a ≤ t.depth wit
    · refine ⟨hle, ?_⟩
      have hdiff : (t.depth wit + 1) - t.depth a = (t.depth wit - t.depth a) + 1 := by omega
      rw [hdiff] at hp
      dsimp only [iterParent] at hp
      rw [addLeafTree_parent_leaf, addLeafTree_iterParent_old] at hp
      have hval := congrArg Fin.val hp
      simp at hval
      exact Fin.ext hval
    · exfalso
      have hdiff : (t.depth wit + 1) - t.depth a = 0 := by omega
      rw [hdiff] at hp
      dsimp only [iterParent] at hp
      have hval := congrArg Fin.val hp
      simp at hval
      have := a.isLt
      omega
  · rintro ⟨hd, hp⟩
    refine ⟨?_, ?_⟩
    · rw [addLeafTree_depth_old, addLeafTree_depth_leaf]; omega
    · rw [addLeafTree_depth_old, addLeafTree_depth_leaf]
      have hdiff : (t.depth wit + 1) - t.depth a = (t.depth wit - t.depth a) + 1 := by omega
      rw [hdiff]
      dsimp only [iterParent]
      rw [addLeafTree_parent_leaf, addLeafTree_iterParent_old]
      exact Fin.ext (by simp [hp])

private theorem root_addLeafTree_old {m : Nat} (t : FinRootedTree m) (wit r : Fin m)
    {P : Fin m → Prop} {Q : Fin (m + 1) → Prop}
    (hr : Root t P r) (hQm : ¬ Q ⟨m, by omega⟩)
    (hQold : ∀ b : Fin m, Q ⟨b.val, by omega⟩ ↔ P b) :
    Root (addLeafTree t wit) Q ⟨r.val, by omega⟩ where
  mem := (hQold r).mpr hr.mem
  above := fun {u} hQu => by
    by_cases hu : u.val < m
    · have hu_eq : u = ⟨(⟨u.val, hu⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
      rw [hu_eq] at hQu ⊢
      exact (addLeafTree_anc_old_iff t wit r ⟨u.val, hu⟩).mpr (hr.above ((hQold _).mp hQu))
    · exfalso
      have hu_eq : u = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
      exact hQm (hu_eq ▸ hQu)
  path := fun {x y} hQx hay hyx => by
    by_cases hx : x.val < m
    · by_cases hy : y.val < m
      · have hx_eq : x = ⟨(⟨x.val, hx⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
        have hy_eq : y = ⟨(⟨y.val, hy⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
        have hQx' : Q ⟨(⟨x.val, hx⟩ : Fin m).val, by omega⟩ := hx_eq ▸ hQx
        have hay' : anc (addLeafTree t wit) ⟨r.val, by omega⟩ ⟨(⟨y.val, hy⟩ : Fin m).val, by omega⟩ :=
          hy_eq ▸ hay
        have hyx' : anc (addLeafTree t wit) ⟨(⟨y.val, hy⟩ : Fin m).val, by omega⟩
            ⟨(⟨x.val, hx⟩ : Fin m).val, by omega⟩ := by
          rw [← hy_eq, ← hx_eq]; exact hyx
        rw [hy_eq]
        exact (hQold _).mpr (hr.path ((hQold _).mp hQx')
          ((addLeafTree_anc_old_iff t wit r _).mp hay')
          ((addLeafTree_anc_old_iff t wit _ _).mp hyx'))
      · exfalso
        have hy_eq : y = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
        have hx_m := addLeafTree_anc_leaf t wit x (hy_eq ▸ hyx)
        have hval := congrArg Fin.val hx_m
        simp at hval
        omega
    · exfalso
      have hx_eq : x = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
      exact hQm (hx_eq ▸ hQx)

private theorem root_addLeafTree_extend {m : Nat} (t : FinRootedTree m) (wit r : Fin m)
    {P : Fin m → Prop} {Q : Fin (m + 1) → Prop}
    (hr : Root t P r) (hPwit : P wit) (hQm : Q ⟨m, by omega⟩)
    (hQold : ∀ b : Fin m, Q ⟨b.val, by omega⟩ ↔ P b) :
    Root (addLeafTree t wit) Q ⟨r.val, by omega⟩ where
  mem := (hQold r).mpr hr.mem
  above := fun {u} hQu => by
    by_cases hu : u.val < m
    · have hu_eq : u = ⟨(⟨u.val, hu⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
      rw [hu_eq] at hQu ⊢
      exact (addLeafTree_anc_old_iff t wit r ⟨u.val, hu⟩).mpr (hr.above ((hQold _).mp hQu))
    · have hu_eq : u = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hu_eq]
      exact (addLeafTree_anc_to_leaf_iff t wit r).mpr (hr.above hPwit)
  path := fun {x y} hQx hay hyx => by
    by_cases hy : y.val < m
    · have hy_eq : y = ⟨(⟨y.val, hy⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
      have hay_old : anc t r ⟨y.val, hy⟩ :=
        (addLeafTree_anc_old_iff t wit r ⟨y.val, hy⟩).mp (hy_eq ▸ hay)
      by_cases hx : x.val < m
      · have hx_eq : x = ⟨(⟨x.val, hx⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
        have hQx' : Q ⟨(⟨x.val, hx⟩ : Fin m).val, by omega⟩ := hx_eq ▸ hQx
        have hyx' : anc (addLeafTree t wit) ⟨(⟨y.val, hy⟩ : Fin m).val, by omega⟩
            ⟨(⟨x.val, hx⟩ : Fin m).val, by omega⟩ := by
          rw [← hy_eq, ← hx_eq]; exact hyx
        rw [hy_eq]
        exact (hQold _).mpr (hr.path ((hQold _).mp hQx') hay_old
          ((addLeafTree_anc_old_iff t wit _ _).mp hyx'))
      · have hx_eq : x = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
        have hyx' : anc (addLeafTree t wit) ⟨(⟨y.val, hy⟩ : Fin m).val, by omega⟩ ⟨m, by omega⟩ := by
          rw [← hy_eq, ← hx_eq]; exact hyx
        have hy_wit := (addLeafTree_anc_to_leaf_iff t wit ⟨y.val, hy⟩).mp hyx'
        rw [hy_eq]
        exact (hQold _).mpr (hr.path hPwit hay_old hy_wit)
    · have hy_eq : y = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
      exact hy_eq.symm ▸ hQm

private theorem root_addLeafTree_singleton {m : Nat} (t : FinRootedTree m) (wit : Fin m)
    {Q : Fin (m + 1) → Prop}
    (hQ : ∀ u : Fin (m + 1), Q u ↔ u = ⟨m, by omega⟩) :
    Root (addLeafTree t wit) Q ⟨m, by omega⟩ where
  mem := (hQ _).mpr rfl
  above := fun {u} hQu => by
    rw [(hQ u).mp hQu]
    exact anc_refl _ _
  path := fun {_ y} _ hay _ =>
    (hQ y).mpr (addLeafTree_anc_leaf t wit y hay)

private def ChainAdj {N : Nat} (G : Fin N → Fin N → Bool) : Fin N → List (Fin N) → Prop
  | _, [] => True
  | a, b :: bs => G a b = true ∧ ChainAdj G b bs

private theorem chainAdj_getElem {N : Nat} {G : Fin N → Fin N → Bool} :
    ∀ (a : Fin N) (bs : List (Fin N)) (i : Nat) (hi : i + 1 < (a :: bs).length),
      ChainAdj G a bs →
      G ((a :: bs)[i]'(by omega)) ((a :: bs)[i + 1]'hi) = true
  | _, [], _, hi, _ => by simp at hi
  | _, _ :: _, 0, _, h => h.1
  | _, b :: bs, i + 1, hi, h => chainAdj_getElem b bs i (by simp at hi ⊢; omega) h.2

private def extendHeadAux {N : Nat} (G : Fin N → Fin N → Bool) (active : Fin N → Bool) :
    Nat → Fin N → List (Fin N) → (Fin N × List (Fin N))
  | 0, u, rest => (u, rest)
  | fuel + 1, u, rest =>
    match (finList N).find? (fun v => active v && G u v && decide (v ≠ u) && decide (v ∉ rest)) with
    | none => (u, rest)
    | some v => extendHeadAux G active fuel v (u :: rest)

private theorem extendHeadAux_spec {N : Nat} {G : Fin N → Fin N → Bool}
    (hirrefl : ∀ u, G u u = false) (hsym : ∀ u v, G u v = G v u)
    (active : Fin N → Bool) :
    ∀ (fuel : Nat) (u : Fin N) (rest : List (Fin N)),
      (u :: rest).Nodup →
      (∀ x ∈ (u :: rest), active x = true) →
      ChainAdj G u rest →
      fuel + (u :: rest).length = N + 1 →
      let res := extendHeadAux G active fuel u rest
      (res.1 :: res.2).Nodup ∧
      (∀ x ∈ (res.1 :: res.2), active x = true) ∧
      ChainAdj G res.1 res.2 ∧
      (∀ v : Fin N, active v = true → G res.1 v = true → v ∈ res.2)
  | 0, u, rest, hnd, _, _, hfuel => by
    exfalso
    have hle : (u :: rest).length ≤ (finList N).length :=
      nodup_length_le_of_subset hnd (fun x _ => mem_finList x)
    rw [length_finList] at hle
    omega
  | fuel + 1, u, rest, hnd, hact, hch, hfuel => by
    dsimp only [extendHeadAux]
    cases hfind : (finList N).find?
        (fun v => active v && G u v && decide (v ≠ u) && decide (v ∉ rest)) with
    | none =>
      dsimp only
      refine ⟨hnd, hact, hch, ?_⟩
      intro v hv_act hv_adj
      have hnone := List.find?_eq_none.mp hfind v (mem_finList v)
      have hvu : v ≠ u := fun h => by rw [h, hirrefl] at hv_adj; exact Bool.false_ne_true hv_adj
      by_cases hmem : v ∈ rest
      · exact hmem
      · exfalso
        simp [hv_act, hv_adj, decide_eq_true hvu, decide_eq_true hmem] at hnone
    | some v =>
      dsimp only
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true_iff] at hpred
      obtain ⟨⟨⟨hv_act, hv_adj⟩, hvu_b⟩, hvnmem_b⟩ := hpred
      have hvu : v ≠ u := of_decide_eq_true hvu_b
      have hvnmem : v ∉ rest := of_decide_eq_true hvnmem_b
      have hnd' : (v :: u :: rest).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hvu rfl
        · exact hvnmem hm'
      have hact' : ∀ x ∈ (v :: u :: rest), active x = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv_act
        · exact hact x hx'
      have hch' : ChainAdj G v (u :: rest) := ⟨by rw [hsym]; exact hv_adj, hch⟩
      have hfuel' : fuel + (v :: u :: rest).length = N + 1 := by
        dsimp only [List.length_cons] at hfuel ⊢; omega
      exact extendHeadAux_spec hirrefl hsym active fuel v (u :: rest) hnd' hact' hch' hfuel'

/-- Every nonempty active vertex set in a bipartite forest contains a vertex of active degree `≤ 1`. -/
private theorem active_has_deg_le_one {p q : Nat} {E : Fin p → Fin q → Bool}
    (hforest : IsBipartiteForest E)
    (active : Fin (p + q) → Bool) (u_start : Fin (p + q)) (hu_start : active u_start = true) :
    ∃ u₀ : Fin (p + q), active u₀ = true ∧
      ∀ v₁ v₂ : Fin (p + q),
        active v₁ = true → bipGraphAdj E u₀ v₁ = true →
        active v₂ = true → bipGraphAdj E u₀ v₂ = true →
        v₁ = v₂ := by
  let G := bipGraphAdj E
  have hnd0 : ([u_start] : List (Fin (p + q))).Nodup := by simp
  have hact0 : ∀ x ∈ ([u_start] : List (Fin (p + q))), active x = true := by
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hu_start
  have hspec := extendHeadAux_spec (bipGraphAdj_irrefl E) (bipGraphAdj_symm E) active
    (p + q) u_start [] hnd0 hact0 trivial (by simp)
  let u₀ := (extendHeadAux G active (p + q) u_start []).1
  let rest := (extendHeadAux G active (p + q) u_start []).2
  obtain ⟨hnd, hact, hch, hclosed⟩ := hspec
  refine ⟨u₀, hact u₀ List.mem_cons_self, ?_⟩
  intro v₁ v₂ hv₁ he₁ hv₂ he₂
  by_cases heq : v₁ = v₂
  · exact heq
  · exfalso
    have hm₁ : v₁ ∈ rest := hclosed v₁ hv₁ he₁
    have hm₂ : v₂ ∈ rest := hclosed v₂ hv₂ he₂
    obtain ⟨k₁, hk₁, hget₁⟩ := List.mem_iff_getElem.mp hm₁
    obtain ⟨k₂, hk₂, hget₂⟩ := List.mem_iff_getElem.mp hm₂
    have hk_ne : k₁ ≠ k₂ := fun h => heq (by rw [← hget₁, ← hget₂]; simp [h])
    let k := if k₁ ≤ k₂ then k₂ else k₁
    have hk_lt : k < rest.length := by
      dsimp only [k]; split <;> omega
    have hk_pos : 1 ≤ k := by dsimp only [k]; split <;> omega
    have he_k : G u₀ (rest[k]'hk_lt) = true := by
      by_cases hle : k₁ ≤ k₂
      · have hk_eq : k = k₂ := by dsimp only [k]; rw [if_pos hle]
        have hget : rest[k]'hk_lt = rest[k₂]'hk₂ := by simp [hk_eq]
        rw [hget, hget₂]; exact he₂
      · have hk_eq : k = k₁ := by dsimp only [k]; rw [if_neg hle]
        have hget : rest[k]'hk_lt = rest[k₁]'hk₁ := by simp [hk_eq]
        rw [hget, hget₁]; exact he₁
    -- Rule out `k = 1` (triangle `(u₀, rest[0], rest[1])` violates bipartiteness)
    have hk_ge2 : 2 ≤ k := by
      by_cases hk1 : k = 1
      · exfalso
        have h0_lt : 0 < rest.length := by omega
        have h1_lt : 1 < rest.length := by omega
        have he01 : G u₀ (rest[0]'h0_lt) = true :=
          chainAdj_getElem u₀ rest 0 (by simp; omega) hch
        have he12 : G (rest[0]'h0_lt) (rest[1]'h1_lt) = true :=
          chainAdj_getElem u₀ rest 1 (by simp; omega) hch
        have he02 : G u₀ (rest[1]'h1_lt) = true := by
          have hget : rest[k]'hk_lt = rest[1]'h1_lt := by simp [hk1]
          rw [← hget]; exact he_k
        have hb1 := bipGraphAdj_bipartite he01
        have hb2 := bipGraphAdj_bipartite he12
        have hb3 := bipGraphAdj_bipartite he02
        by_cases h0 : u₀.val < p
        · have hr0 : ¬ (rest[0]'h0_lt).val < p := hb1.mp h0
          have hr1 : ¬ (rest[1]'h1_lt).val < p := hb3.mp h0
          by_cases hr1_lt : (rest[1]'h1_lt).val < p
          · exact hr1 hr1_lt
          · exact hr0 (hb2.mpr hr1_lt)
        · have hr0 : (rest[0]'h0_lt).val < p := by
            by_cases hr0_lt : (rest[0]'h0_lt).val < p
            · exact hr0_lt
            · exact absurd (hb1.mpr hr0_lt) h0
          have hr1 : (rest[1]'h1_lt).val < p := by
            by_cases hr1_lt : (rest[1]'h1_lt).val < p
            · exact hr1_lt
            · exact absurd (hb3.mpr hr1_lt) h0
          exact (hb2.mp hr0) hr1
      · omega
    -- Slice `takeN (k + 2) (u₀ :: rest)` forms a simple cycle of length `k + 2 ≥ 4`
    let cyc := takeN (k + 2) (u₀ :: rest)
    have hle_len : k + 2 ≤ (u₀ :: rest).length := by simp; omega
    have hcyc_len : cyc.length = k + 2 := length_takeN_of_le hle_len
    apply hforest
    refine ⟨cyc, by omega, nodup_takeN (k + 2) hnd, ?_⟩
    intro i hi
    have hi_bound : i < k + 2 := by rw [← hcyc_len]; exact hi
    by_cases hlast : i + 1 = cyc.length
    · have hi_eq : i = k + 1 := by omega
      have hnext : cycNext cyc.length i = 0 := by unfold cycNext; rw [if_pos hlast]
      have hget_i : cyc[i]'hi = rest[k]'hk_lt := by
        rw [getElem_takeN hle_len hi]
        have : (u₀ :: rest)[i]'(by omega) = (u₀ :: rest)[k + 1]'(by simp; omega) := by
          simp [hi_eq]
        rw [this]; rfl
      have hget_0 : cyc[cycNext cyc.length i]'(cycNext_lt hi) = u₀ := by
        have h0_lt : 0 < cyc.length := by omega
        have : cyc[cycNext cyc.length i]'(cycNext_lt hi) = cyc[0]'h0_lt := by simp [hnext]
        rw [this, getElem_takeN hle_len h0_lt]; rfl
      rw [hget_i, hget_0, bipGraphAdj_symm]
      exact he_k
    · have hnext : cycNext cyc.length i = i + 1 := by unfold cycNext; rw [if_neg hlast]
      have hi1_lt : i + 1 < cyc.length := by omega
      have hget_i : cyc[i]'hi = (u₀ :: rest)[i]'(by omega) := getElem_takeN hle_len hi
      have hget_n : cyc[cycNext cyc.length i]'(cycNext_lt hi) = (u₀ :: rest)[i + 1]'(by omega) := by
        have : cyc[cycNext cyc.length i]'(cycNext_lt hi) = cyc[i + 1]'hi1_lt := by simp [hnext]
        rw [this]; exact getElem_takeN hle_len hi1_lt
      rw [hget_i, hget_n]
      exact chainAdj_getElem u₀ rest i (by omega) hch

/-- Leaf-peeling tree-bag decomposition for any nonempty active set in a bipartite forest. -/
private theorem bipartiteForest_hasActiveTreeBagDecomp {p q : Nat} {E : Fin p → Fin q → Bool}
    (hforest : IsBipartiteForest E) :
    ∀ (k : Nat), 1 ≤ k → ∀ (active : Fin (p + q) → Bool),
      ((finList (p + q)).filter active).length = k →
      HasActiveTreeBagDecomp (bipGraphAdj E) active
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, active, hlen => by
    -- Single active vertex `u₀`: 1-node `pathTree 1`, `bag _ u = active u`
    have hne : (finList (p + q)).filter active ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    refine ⟨1, pathTree 1 (by omega), (fun _ u => active u), (fun _ => ⟨0, by omega⟩),
      ?_, ?_, ?_, ?_⟩
    · intro u hu
      exact {
        mem := hu
        above := fun _ => (root_all_at_tree_root (pathTree 1 (by omega))).above trivial
        path := fun _ _ _ => hu
      }
    · intro u v hu hv huv _
      exfalso
      cases hflt : (finList (p + q)).filter active with
      | nil => exact hne hflt
      | cons a as =>
        rw [hflt, List.length_cons] at hlen
        have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [has] at hflt
        have hmu : u ∈ [a] := hflt ▸ List.mem_filter.mpr ⟨mem_finList u, hu⟩
        have hmv : v ∈ [a] := hflt ▸ List.mem_filter.mpr ⟨mem_finList v, hv⟩
        exact huv ((List.mem_singleton.mp hmu).trans (List.mem_singleton.mp hmv).symm)
    · intro b u v huv hu hv
      exfalso
      cases hflt : (finList (p + q)).filter active with
      | nil => exact hne hflt
      | cons a as =>
        rw [hflt, List.length_cons] at hlen
        have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [has] at hflt
        have hmu : u ∈ [a] := hflt ▸ List.mem_filter.mpr ⟨mem_finList u, hu⟩
        have hmv : v ∈ [a] := hflt ▸ List.mem_filter.mpr ⟨mem_finList v, hv⟩
        exact huv ((List.mem_singleton.mp hmu).trans (List.mem_singleton.mp hmv).symm)
    · intro _ _ hu; exact hu
  | k + 2, _, active, hlen => by
    -- Pick an active vertex to start `active_has_deg_le_one`
    have hex_act : ∃ u_s : Fin (p + q), active u_s = true := by
      cases hflt : (finList (p + q)).filter active with
      | nil => rw [hflt] at hlen; simp at hlen
      | cons u_s _ =>
        exact ⟨u_s, (List.mem_filter.mp (hflt ▸ List.mem_cons_self)).2⟩
    obtain ⟨u_s, hu_s⟩ := hex_act
    obtain ⟨u₀, hu₀, huniq⟩ := active_has_deg_le_one hforest active u_s hu_s
    let active' : Fin (p + q) → Bool := fun x => active x && decide (x ≠ u₀)
    have hlen' : ((finList (p + q)).filter active').length = k + 1 := by
      have herase := filter_erase_one_len active u₀ (nodup_finList (p + q)) (mem_finList u₀) hu₀
      dsimp only [active']; omega
    obtain ⟨m, t, bag, rootOf, hroot, hedge, hcliq, hsub_act⟩ :=
      bipartiteForest_hasActiveTreeBagDecomp hforest (k + 1) (by omega) active' hlen'
    have hbag_u₀_false : ∀ b : Fin m, bag b u₀ = false := by
      intro b
      cases hbu : bag b u₀ with
      | false => rfl
      | true =>
        have hact' := hsub_act b u₀ hbu
        simp [active'] at hact'
    cases hfind : (finList (p + q)).find? (fun w => active' w && bipGraphAdj E u₀ w) with
    | none =>
      -- `u₀` is isolated in `active`: attach `{u₀}` under `t.root`
      have hno_nbr : ∀ v : Fin (p + q), active v = true → bipGraphAdj E u₀ v = false := by
        intro v hv
        cases hadj : bipGraphAdj E u₀ v with
        | false => rfl
        | true =>
          exfalso
          have hvu₀ : v ≠ u₀ := fun h => by
            rw [h, bipGraphAdj_irrefl] at hadj; exact Bool.false_ne_true hadj
          have hv' : active' v = true := by simp [active', hv, hvu₀]
          have hnone := List.find?_eq_none.mp hfind v (mem_finList v)
          simp [hv', hadj] at hnone
      let t' := addLeafTree t t.root
      let bag' : Fin (m + 1) → Fin (p + q) → Bool := fun b x =>
        if hb : b.val < m then bag ⟨b.val, hb⟩ x else decide (x = u₀)
      let rootOf' : Fin (p + q) → Fin (m + 1) := fun x =>
        if x = u₀ then ⟨m, by omega⟩ else ⟨(rootOf x).val, by omega⟩
      refine ⟨m + 1, t', bag', rootOf', ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxu₀ : x = u₀
        · subst hxu₀
          dsimp only [rootOf']
          rw [if_pos rfl]
          apply root_addLeafTree_singleton t t.root
          intro b
          dsimp only [bag']
          by_cases hb : b.val < m
          · rw [dif_pos hb]
            constructor
            · intro h; rw [hbag_u₀_false] at h; exact absurd h Bool.false_ne_true
            · intro h; have hval := congrArg Fin.val h; simp at hval; omega
          · rw [dif_neg hb]
            simp only [decide_eq_true_iff]
            exact ⟨fun _ => Fin.ext (by simp; omega), fun _ => trivial⟩
        · dsimp only [rootOf']
          rw [if_neg hxu₀]
          have hx' : active' x = true := by simp [active', hx, hxu₀]
          apply root_addLeafTree_old t t.root (rootOf x) (hroot x hx')
          · dsimp only [bag']
            rw [dif_neg (by omega : ¬ (m < m))]
            simp [hxu₀]
          · intro b
            dsimp only [bag']
            rw [dif_pos b.isLt]
      · intro u v hu hv huv hadj
        have hu_ne : u ≠ u₀ := fun h => by
          rw [h, hno_nbr v hv] at hadj; exact Bool.false_ne_true hadj
        have hv_ne : v ≠ u₀ := fun h => by
          rw [h, bipGraphAdj_symm, hno_nbr u hu] at hadj; exact Bool.false_ne_true hadj
        have hu' : active' u = true := by simp [active', hu, hu_ne]
        have hv' : active' v = true := by simp [active', hv, hv_ne]
        obtain ⟨b, hbu, hbv⟩ := hedge u v hu' hv' huv hadj
        refine ⟨⟨b.val, by omega⟩, ?_, ?_⟩ <;> dsimp only [bag'] <;> rw [dif_pos b.isLt]
        · exact hbu
        · exact hbv
      · intro b u v huv hbu hbv
        dsimp only [bag'] at hbu hbv
        by_cases hb : b.val < m
        · rw [dif_pos hb] at hbu hbv
          exact hcliq ⟨b.val, hb⟩ u v huv hbu hbv
        · rw [dif_neg hb] at hbu hbv
          exact absurd ((of_decide_eq_true hbu).trans (of_decide_eq_true hbv).symm) huv
      · intro b u hbu
        dsimp only [bag'] at hbu
        by_cases hb : b.val < m
        · rw [dif_pos hb] at hbu
          have hact' := hsub_act ⟨b.val, hb⟩ u hbu
          exact (Bool.and_eq_true_iff.mp hact').1
        · rw [dif_neg hb] at hbu
          rw [of_decide_eq_true hbu]
          exact hu₀
    | some w₀ =>
      -- `u₀` has unique active neighbor `w₀`: attach `{u₀, w₀}` under `rootOf w₀`
      have hpred := List.find?_some hfind
      obtain ⟨hw₀', hadj_u₀w₀⟩ := Bool.and_eq_true_iff.mp hpred
      obtain ⟨hw₀_act, hw₀_ne_b⟩ := Bool.and_eq_true_iff.mp hw₀'
      have hw₀_ne : w₀ ≠ u₀ := of_decide_eq_true hw₀_ne_b
      let t' := addLeafTree t (rootOf w₀)
      let bag' : Fin (m + 1) → Fin (p + q) → Bool := fun b x =>
        if hb : b.val < m then bag ⟨b.val, hb⟩ x else decide (x = u₀ ∨ x = w₀)
      let rootOf' : Fin (p + q) → Fin (m + 1) := fun x =>
        if x = u₀ then ⟨m, by omega⟩ else ⟨(rootOf x).val, by omega⟩
      refine ⟨m + 1, t', bag', rootOf', ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxu₀ : x = u₀
        · subst hxu₀
          dsimp only [rootOf']
          rw [if_pos rfl]
          apply root_addLeafTree_singleton t (rootOf w₀)
          intro b
          dsimp only [bag']
          by_cases hb : b.val < m
          · rw [dif_pos hb]
            constructor
            · intro h; rw [hbag_u₀_false] at h; exact absurd h Bool.false_ne_true
            · intro h; have hval := congrArg Fin.val h; simp at hval; omega
          · rw [dif_neg hb]
            constructor
            · intro _; exact Fin.ext (by simp; omega)
            · intro _; exact decide_eq_true (Or.inl rfl)
        · dsimp only [rootOf']
          rw [if_neg hxu₀]
          by_cases hxw₀ : x = w₀
          · subst hxw₀
            apply root_addLeafTree_extend t (rootOf x) (rootOf x) (hroot x hw₀') (hroot x hw₀').mem
            · dsimp only [bag']
              rw [dif_neg (by omega : ¬ (m < m))]
              exact decide_eq_true (Or.inr rfl)
            · intro b
              dsimp only [bag']
              rw [dif_pos b.isLt]
          · have hx' : active' x = true := by simp [active', hx, hxu₀]
            apply root_addLeafTree_old t (rootOf w₀) (rootOf x) (hroot x hx')
            · dsimp only [bag']
              rw [dif_neg (by omega : ¬ (m < m))]
              intro h
              rcases of_decide_eq_true h with h1 | h2
              · exact hxu₀ h1
              · exact hxw₀ h2
            · intro b
              dsimp only [bag']
              rw [dif_pos b.isLt]
      · intro u v hu hv huv hadj
        by_cases hu_eq : u = u₀
        · subst hu_eq
          have hvw₀ : v = w₀ := huniq v w₀ hv hadj hw₀_act hadj_u₀w₀
          subst hvw₀
          refine ⟨⟨m, by omega⟩, ?_, ?_⟩ <;> dsimp only [bag'] <;>
            rw [dif_neg (by omega : ¬ (m < m))]
          · exact decide_eq_true (Or.inl rfl)
          · exact decide_eq_true (Or.inr rfl)
        · by_cases hv_eq : v = u₀
          · subst hv_eq
            rw [bipGraphAdj_symm] at hadj
            have huw₀ : u = w₀ := huniq u w₀ hu hadj hw₀_act hadj_u₀w₀
            subst huw₀
            refine ⟨⟨m, by omega⟩, ?_, ?_⟩ <;> dsimp only [bag'] <;>
              rw [dif_neg (by omega : ¬ (m < m))]
            · exact decide_eq_true (Or.inr rfl)
            · exact decide_eq_true (Or.inl rfl)
          · have hu' : active' u = true := by simp [active', hu, hu_eq]
            have hv' : active' v = true := by simp [active', hv, hv_eq]
            obtain ⟨b, hbu, hbv⟩ := hedge u v hu' hv' huv hadj
            refine ⟨⟨b.val, by omega⟩, ?_, ?_⟩ <;> dsimp only [bag'] <;> rw [dif_pos b.isLt]
            · exact hbu
            · exact hbv
      · intro b u v huv hbu hbv
        dsimp only [bag'] at hbu hbv
        by_cases hb : b.val < m
        · rw [dif_pos hb] at hbu hbv
          exact hcliq ⟨b.val, hb⟩ u v huv hbu hbv
        · rw [dif_neg hb] at hbu hbv
          rcases of_decide_eq_true hbu with rfl | rfl <;>
            rcases of_decide_eq_true hbv with rfl | rfl
          · exact absurd rfl huv
          · exact hadj_u₀w₀
          · rw [bipGraphAdj_symm]; exact hadj_u₀w₀
          · exact absurd rfl huv
      · intro b u hbu
        dsimp only [bag'] at hbu
        by_cases hb : b.val < m
        · rw [dif_pos hb] at hbu
          exact (Bool.and_eq_true_iff.mp (hsub_act ⟨b.val, hb⟩ u hbu)).1
        · rw [dif_neg hb] at hbu
          rcases of_decide_eq_true hbu with rfl | rfl
          · exact hu₀
          · exact hw₀_act

/-- **Width-`1` Bipartite Charge ↔ Bipartite Forest**:
For `p, q ≥ 1`, `BipChargeLe E 1` holds if and only if `F = (Fin p, Fin q; E)` is a forest. -/
theorem bipChargeLe_one_iff_isBipartiteForest {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    BipChargeLe E 1 ↔ IsBipartiteForest E := by
  constructor
  · intro hchg
    obtain ⟨m, t, bagX, bagY, rX, rY, hrX, hrY, hedge, hcard⟩ := hchg
    -- Package `(t, bagX, bagY)` as `HasTreeBagDecomp (bipGraphAdj E) (bipPartDiff p q)`
    have hdecomp : HasTreeBagDecomp (bipGraphAdj E) (bipPartDiff p q) := by
      let bag : Fin m → Fin (p + q) → Bool := fun b u =>
        if hu : u.val < p then bagX b ⟨u.val, hu⟩
        else bagY b ⟨u.val - p, by omega⟩
      let rootOf : Fin (p + q) → Fin m := fun u =>
        if hu : u.val < p then rX ⟨u.val, hu⟩
        else rY ⟨u.val - p, by omega⟩
      refine ⟨m, t, bag, rootOf, ?_, ?_, ?_⟩
      · intro u
        dsimp only [bag, rootOf]
        by_cases hu : u.val < p
        · simp only [dif_pos hu]; exact hrX ⟨u.val, hu⟩
        · simp only [dif_neg hu]; exact hrY ⟨u.val - p, by omega⟩
      · intro u v _ hadj
        dsimp only [bipGraphAdj] at hadj
        by_cases hu : u.val < p
        · by_cases hv : v.val < p
          · simp [hu, hv] at hadj
          · simp only [dif_pos hu, dif_neg hv] at hadj
            obtain ⟨b, hbx, hby⟩ := hedge ⟨u.val, hu⟩ ⟨v.val - p, by omega⟩ hadj
            refine ⟨b, ?_, ?_⟩ <;> dsimp only [bag]
            · rw [dif_pos hu]; exact hbx
            · rw [dif_neg hv]; exact hby
        · by_cases hv : v.val < p
          · simp only [dif_neg hu, dif_pos hv] at hadj
            obtain ⟨b, hbx, hby⟩ := hedge ⟨v.val, hv⟩ ⟨u.val - p, by omega⟩ hadj
            refine ⟨b, ?_, ?_⟩ <;> dsimp only [bag]
            · rw [dif_neg hu]; exact hby
            · rw [dif_pos hv]; exact hbx
          · simp [hu, hv] at hadj
      · intro b u v huv hbu hbv
        dsimp only [bag] at hbu hbv
        dsimp only [bipPartDiff]
        by_cases hu : u.val < p <;> by_cases hv : v.val < p
        · exfalso
          rw [dif_pos hu] at hbu; rw [dif_pos hv] at hbv
          have hcX := (hcard b).1
          cases hflt : (finList p).filter (bagX b) with
          | nil =>
            have hm := List.mem_filter.mpr ⟨mem_finList ⟨u.val, hu⟩, hbu⟩
            rw [hflt] at hm; exact nomatch hm
          | cons a as =>
            rw [hflt, List.length_cons] at hcX
            have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [has] at hflt
            have hmu : (⟨u.val, hu⟩ : Fin p) ∈ [a] :=
              hflt ▸ List.mem_filter.mpr ⟨mem_finList _, hbu⟩
            have hmv : (⟨v.val, hv⟩ : Fin p) ∈ [a] :=
              hflt ▸ List.mem_filter.mpr ⟨mem_finList _, hbv⟩
            have heq := (List.mem_singleton.mp hmu).trans (List.mem_singleton.mp hmv).symm
            have hval := congrArg (@Fin.val p) heq
            exact huv (Fin.ext hval)
        · simp [hu, hv]
        · simp [hu, hv]
        · exfalso
          rw [dif_neg hu] at hbu; rw [dif_neg hv] at hbv
          have hcY := (hcard b).2
          cases hflt : (finList q).filter (bagY b) with
          | nil =>
            have hm := List.mem_filter.mpr ⟨mem_finList ⟨u.val - p, by omega⟩, hbu⟩
            rw [hflt] at hm; exact nomatch hm
          | cons a as =>
            rw [hflt, List.length_cons] at hcY
            have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [has] at hflt
            have hmu : (⟨u.val - p, by omega⟩ : Fin q) ∈ [a] :=
              hflt ▸ List.mem_filter.mpr ⟨mem_finList _, hbu⟩
            have hmv : (⟨v.val - p, by omega⟩ : Fin q) ∈ [a] :=
              hflt ▸ List.mem_filter.mpr ⟨mem_finList _, hbv⟩
            have heq := congrArg Fin.val
              ((List.mem_singleton.mp hmu).trans (List.mem_singleton.mp hmv).symm)
            dsimp only at heq
            exact huv (Fin.ext (by omega))
    obtain ⟨D, pos, hpeo, hsub1, hsub2⟩ := hasTreeBagDecomp_imp_hasPEOSandwich hdecomp
    have hD_bip : ∀ u v : Fin (p + q), D u v = true → ((u.val < p) ↔ ¬ (v.val < p)) := by
      intro u v hDuv
      have huv : u ≠ v := fun h => by rw [h, hpeo.1] at hDuv; exact Bool.false_ne_true hDuv
      have hdiff := of_decide_eq_true (hsub2 u v huv hDuv)
      by_cases hu : u.val < p <;> by_cases hv : v.val < p <;> simp [hu, hv] at hdiff ⊢
    have hno_D := peo_bipartite_acyclic hpeo hD_bip
    rintro ⟨cyc, hlen, hnd, hedge_E⟩
    apply hno_D
    refine ⟨cyc, hlen, hnd, ?_⟩
    intro i hi
    have hni : cycNext cyc.length i ≠ i := by
      unfold cycNext; split <;> omega
    have hv_ne : cyc[i]'hi ≠ cyc[cycNext cyc.length i]'(cycNext_lt hi) :=
      getElem_ne_of_nodup hnd hi (cycNext_lt hi) hni.symm
    exact hsub1 _ _ hv_ne (hedge_E i hi)
  · intro hforest
    have hlen_all : ((finList (p + q)).filter (fun _ => true)).length = p + q := by
      rw [List.filter_eq_self.mpr (fun _ _ => rfl), length_finList]
    obtain ⟨m, t, bag, rootOf, hroot, hedge, hcliq, _⟩ :=
      bipartiteForest_hasActiveTreeBagDecomp hforest (p + q) (by omega) (fun _ => true) hlen_all
    let bagX : Fin m → Fin p → Bool := fun b x => bag b ⟨x.val, by omega⟩
    let bagY : Fin m → Fin q → Bool := fun b y => bag b ⟨p + y.val, by omega⟩
    let rX : Fin p → Fin m := fun x => rootOf ⟨x.val, by omega⟩
    let rY : Fin q → Fin m := fun y => rootOf ⟨p + y.val, by omega⟩
    refine ⟨m, t, bagX, bagY, rX, rY,
      (fun x => hroot ⟨x.val, by omega⟩ rfl),
      (fun y => hroot ⟨p + y.val, by omega⟩ rfl), ?_, ?_⟩
    · intro x y hExy
      have huv : (⟨x.val, by omega⟩ : Fin (p + q)) ≠ ⟨p + y.val, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      have hadj : bipGraphAdj E ⟨x.val, by omega⟩ ⟨p + y.val, by omega⟩ = true := by
        dsimp only [bipGraphAdj]
        rw [dif_pos x.isLt, dif_neg (by omega : ¬ (p + y.val < p))]
        have hy_eq : (⟨p + y.val - p, by omega⟩ : Fin q) = y := Fin.ext (by dsimp only; omega)
        rw [hy_eq]; exact hExy
      exact hedge _ _ rfl rfl huv hadj
    · intro b
      refine ⟨?_, ?_⟩
      · -- At most 1 vertex in `bagX b` because `bag b` is a `bipGraphAdj E`-clique
        cases hflt : (finList p).filter (bagX b) with
        | nil => simp
        | cons x₀ xs =>
          rw [List.length_cons]
          have hxs : xs = [] := by
            cases xs with
            | nil => rfl
            | cons x₁ _ =>
              exfalso
              have hnd := nodup_filter_bool (bagX b) (nodup_finList p)
              rw [hflt, List.nodup_cons] at hnd
              have hne : x₀ ≠ x₁ := fun h => hnd.1 (h ▸ List.mem_cons_self)
              have hx₀ : bagX b x₀ = true :=
                (List.mem_filter.mp (hflt ▸ List.mem_cons_self)).2
              have hx₁ : bagX b x₁ = true :=
                (List.mem_filter.mp (hflt ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
              have huv : (⟨x₀.val, by omega⟩ : Fin (p + q)) ≠ ⟨x₁.val, by omega⟩ :=
                fun h => by
                  have hval : x₀.val = x₁.val := by
                    have hv := congrArg Fin.val h; simp at hv; exact hv
                  exact hne (Fin.ext hval)
              have hadj := hcliq b _ _ huv hx₀ hx₁
              have hbp := bipGraphAdj_bipartite hadj
              exact (hbp.mp x₀.isLt) x₁.isLt
          simp [hxs]
      · -- Symmetrically at most 1 vertex in `bagY b`
        cases hflt : (finList q).filter (bagY b) with
        | nil => simp
        | cons y₀ ys =>
          rw [List.length_cons]
          have hys : ys = [] := by
            cases ys with
            | nil => rfl
            | cons y₁ _ =>
              exfalso
              have hnd := nodup_filter_bool (bagY b) (nodup_finList q)
              rw [hflt, List.nodup_cons] at hnd
              have hne : y₀ ≠ y₁ := fun h => hnd.1 (h ▸ List.mem_cons_self)
              have hy₀ : bagY b y₀ = true :=
                (List.mem_filter.mp (hflt ▸ List.mem_cons_self)).2
              have hy₁ : bagY b y₁ = true :=
                (List.mem_filter.mp (hflt ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
              have huv : (⟨p + y₀.val, by omega⟩ : Fin (p + q)) ≠ ⟨p + y₁.val, by omega⟩ :=
                fun h => hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              have hadj := hcliq b _ _ huv hy₀ hy₁
              have hbp := bipGraphAdj_bipartite hadj
              have hn0 : ¬ (p + y₀.val < p) := by omega
              have hn1 : ¬ (p + y₁.val < p) := by omega
              exact hn0 (hbp.mpr hn1)
          simp [hys]

/-- **Chain-Bag Characterization of `A(F)`**:
For `p, q ≥ 2` without isolated vertices, `A(F)` admits chain bags (`w(A(F)) = 1`)
if and only if `F` is a bipartite forest. -/
theorem bipartiteEncode_matrixChainBags_iff {p q : Nat} {E : Fin p → Fin q → Bool}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hiso : NoIsolates E) :
    MatrixChainBags (bipartiteEncode E) ↔ IsBipartiteForest E := by
  rw [← matrixBagWidthLe_one_iff,
      bipartiteEncode_matrixBagWidthLe_iff hp hq hiso 1,
      bipChargeLe_one_iff_isBipartiteForest (by omega) (by omega)]

/-- `2`-regular bipartite incidence of the even cycle `C_{2k}` (`k ≥ 2`):
`X_i` is adjacent to `Y_i` and `Y_{cycNext k i}`. -/
def evenCycleBip (k : Nat) (i j : Fin k) : Bool :=
  decide (j.val = i.val ∨ j.val = cycNext k i.val)

theorem evenCycleBip_noIsolates {k : Nat} (_ : 2 ≤ k) : NoIsolates (evenCycleBip k) := by
  refine ⟨?_, ?_⟩
  · intro x
    exact ⟨x, decide_eq_true (Or.inl rfl)⟩
  · intro y
    exact ⟨y, decide_eq_true (Or.inl rfl)⟩

theorem evenCycleBip_not_forest {k : Nat} (hk : 2 ≤ k) : ¬ IsBipartiteForest (evenCycleBip k) := by
  intro hforest
  apply hforest
  let cycNode : Fin (2 * k) → Fin (k + k) := fun t =>
    if t.val % 2 = 0 then ⟨t.val / 2, by omega⟩
    else ⟨k + cycNext k (t.val / 2), by
      have hdiv : t.val / 2 < k := by omega
      have hcn := cycNext_lt hdiv
      omega⟩
  have hinj : ∀ a b : Fin (2 * k), cycNode a = cycNode b → a = b := by
    intro a b heq
    have hval := congrArg Fin.val heq
    dsimp only [cycNode] at hval
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · simp only [if_pos ha, if_pos hb] at hval
      exact Fin.ext (by omega)
    · simp only [if_pos ha, if_neg hb] at hval
      omega
    · simp only [if_neg ha, if_pos hb] at hval
      omega
    · simp only [if_neg ha, if_neg hb] at hval
      have hcn : cycNext k (a.val / 2) = cycNext k (b.val / 2) := by omega
      have hdiv : a.val / 2 = b.val / 2 := by
        unfold cycNext at hcn
        split at hcn <;> split at hcn <;> omega
      exact Fin.ext (by omega)
  let cyc : List (Fin (k + k)) := (finList (2 * k)).map cycNode
  have hlen : cyc.length = 2 * k := by simp [cyc, length_finList]
  have hnd : cyc.Nodup :=
    List.Pairwise.map cycNode (fun {a b} hne heq => hne (hinj a b heq)) (nodup_finList (2 * k))
  have hget_fin : ∀ (i : Nat) (hi : i < 2 * k),
      (finList (2 * k))[i]'(by rw [length_finList]; exact hi) = ⟨i, hi⟩ := by
    have hgen : ∀ (n : Nat) (i : Nat) (hi : i < n),
        (finList n)[i]'(by rw [length_finList]; exact hi) = ⟨i, hi⟩ := by
      intro n
      induction n with
      | zero => intro _ hi; omega
      | succ n ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ i =>
          dsimp only [finList, List.getElem_cons_succ]
          rw [List.getElem_map, ih i (by omega)]
          rfl
    exact hgen (2 * k)
  refine ⟨cyc, by omega, hnd, ?_⟩
  intro i hi
  have hi_lt : i < 2 * k := by rw [← hlen]; exact hi
  have hni_lt : cycNext cyc.length i < 2 * k := by
    rw [← hlen]; exact cycNext_lt hi
  have hgi : cyc[i]'hi = cycNode ⟨i, hi_lt⟩ := by
    dsimp only [cyc]
    rw [List.getElem_map, hget_fin i hi_lt]
  have hgn : cyc[cycNext cyc.length i]'(cycNext_lt hi) = cycNode ⟨cycNext (2 * k) i, by rw [hlen] at hni_lt; exact hni_lt⟩ := by
    dsimp only [cyc]
    rw [List.getElem_map]
    have hcn_eq : cycNext cyc.length i = cycNext (2 * k) i := by rw [hlen]
    have : (finList (2 * k))[cycNext cyc.length i]'(by rw [length_finList]; exact hni_lt) =
        (finList (2 * k))[cycNext (2 * k) i]'(by rw [length_finList]; rw [hlen] at hni_lt; exact hni_lt) := by
      simp [hcn_eq]
    rw [this, hget_fin]
  rw [hgi, hgn]
  by_cases heven : i % 2 = 0
  · -- Even step: `X_{i/2}` to `Y_{cycNext k (i/2)}`
    have hcn : cycNext (2 * k) i = i + 1 := by unfold cycNext; rw [if_neg (by omega)]
    have hodd : (cycNext (2 * k) i) % 2 ≠ 0 := by omega
    have hdiv_eq : (cycNext (2 * k) i) / 2 = i / 2 := by omega
    dsimp only [cycNode]
    rw [if_pos heven, if_neg hodd]
    dsimp only [bipGraphAdj]
    have hx_lt : i / 2 < k := by omega
    have hy_nlt : ¬ (k + cycNext k ((cycNext (2 * k) i) / 2) < k) := by omega
    rw [dif_pos hx_lt, dif_neg hy_nlt]
    dsimp only [evenCycleBip]
    apply decide_eq_true
    right
    rw [hdiv_eq]
    omega
  · -- Odd step: `Y_{cycNext k (i/2)}` to `X_{cycNext k (i/2)}`
    have hcn_even : (cycNext (2 * k) i) % 2 = 0 := by
      unfold cycNext; split <;> omega
    have hcn_div : (cycNext (2 * k) i) / 2 = cycNext k (i / 2) := by
      unfold cycNext; split <;> split <;> omega
    dsimp only [cycNode]
    rw [if_neg heven, if_pos hcn_even]
    dsimp only [bipGraphAdj]
    have hy_nlt : ¬ (k + cycNext k (i / 2) < k) := by omega
    have hx_lt : (cycNext (2 * k) i) / 2 < k := by
      have hdiv : i / 2 < k := by omega
      have hcn := cycNext_lt hdiv
      omega
    rw [dif_neg hy_nlt, dif_pos hx_lt]
    dsimp only [evenCycleBip]
    apply decide_eq_true
    left
    rw [hcn_div]
    omega

theorem evenCycleBip_bipChargeLe_two {k : Nat} (hk : 2 ≤ k) :
    BipChargeLe (evenCycleBip k) 2 := by
  let m := k - 1
  have hm : 0 < m := by omega
  let t := pathTree m hm
  let bagX : Fin m → Fin k → Bool := fun b x => decide (b.val ≤ x.val ∧ x.val ≤ b.val + 1)
  let bagY : Fin m → Fin k → Bool := fun b y => decide (y.val = 0 ∨ y.val = b.val + 1)
  let rX : Fin k → Fin m := fun x => ⟨x.val - 1, by omega⟩
  let rY : Fin k → Fin m := fun y => ⟨y.val - 1, by omega⟩
  refine ⟨m, t, bagX, bagY, rX, rY, ?_, ?_, ?_, ?_⟩
  · intro x
    let hi := if x.val ≤ k - 2 then x.val else k - 2
    apply root_pathTree_of_interval hm (lo := x.val - 1) (hi := hi)
      (by dsimp only [hi]; split <;> omega)
      (by dsimp only [hi, m]; split <;> omega)
    intro b
    have hb_lt : b.val < k - 1 := b.isLt
    dsimp only [bagX, hi]
    rw [decide_eq_true_iff]
    split <;> omega
  · intro y
    by_cases hy0 : y.val = 0
    · have hry : rY y = ⟨0, hm⟩ := Fin.ext (by dsimp only [rY]; omega)
      rw [hry]
      apply root_pathTree_of_interval hm (lo := 0) (hi := k - 2) (by omega) (by dsimp only [m]; omega)
      intro b
      have hb_lt : b.val < k - 1 := b.isLt
      dsimp only [bagY]
      rw [decide_eq_true_iff]
      omega
    · apply root_pathTree_of_interval hm (lo := y.val - 1) (hi := y.val - 1)
        (by omega) (by dsimp only [m]; omega)
      intro b
      have hb_lt : b.val < k - 1 := b.isLt
      dsimp only [bagY]
      rw [decide_eq_true_iff]
      omega
  · intro x y hexy
    rcases of_decide_eq_true hexy with hy_eq | hy_cn
    · by_cases hx0 : x.val = 0
      · refine ⟨⟨0, hm⟩, ?_, ?_⟩
        · dsimp only [bagX]; exact decide_eq_true (by omega)
        · dsimp only [bagY]; exact decide_eq_true (Or.inl (by omega))
      · refine ⟨⟨x.val - 1, by omega⟩, ?_, ?_⟩
        · dsimp only [bagX]; exact decide_eq_true (by omega)
        · dsimp only [bagY]; exact decide_eq_true (Or.inr (by omega))
    · by_cases hlast : x.val + 1 = k
      · have hy0 : y.val = 0 := by rw [hy_cn]; unfold cycNext; rw [if_pos hlast]
        refine ⟨⟨k - 2, by omega⟩, ?_, ?_⟩
        · dsimp only [bagX]; exact decide_eq_true (by omega)
        · dsimp only [bagY]; exact decide_eq_true (Or.inl hy0)
      · have hy1 : y.val = x.val + 1 := by rw [hy_cn]; unfold cycNext; rw [if_neg hlast]
        refine ⟨⟨x.val, by omega⟩, ?_, ?_⟩
        · dsimp only [bagX]; exact decide_eq_true (by omega)
        · dsimp only [bagY]; exact decide_eq_true (Or.inr (by omega))
  · intro b
    have hb_lt : b.val < k - 1 := b.isLt
    refine ⟨?_, ?_⟩
    · apply filter_len_le_two_of_two (bagX b) ⟨b.val, by omega⟩ ⟨b.val + 1, by omega⟩
      intro x hx
      have hxb := of_decide_eq_true hx
      by_cases heq : x.val = b.val
      · left; exact Fin.ext heq
      · right; exact Fin.ext (by simp; omega)
    · apply filter_len_le_two_of_two (bagY b) ⟨0, by omega⟩ ⟨b.val + 1, by omega⟩
      intro y hy
      rcases of_decide_eq_true hy with h0 | hb1
      · left; exact Fin.ext h0
      · right; exact Fin.ext (by simp; omega)

/-- **Corollary 4 of `chain-bags.tex` (`w(A(C_{2k})) = 2`)**:
For every `k ≥ 2`, the bipartite charge encoding `bipartiteEncode (evenCycleBip k)` of `C_{2k}`
is chordal bipartite and has exact antichain bag-width `2`. -/
theorem evenCycleEncode_exact_bagWidth_two {k : Nat} (hk : 2 ≤ k) :
    ChordalBipartite (bipartiteEncode (evenCycleBip k)) ∧
    MatrixBagWidthLe (bipartiteEncode (evenCycleBip k)) 2 ∧
    ¬ MatrixBagWidthLe (bipartiteEncode (evenCycleBip k)) 1 := by
  have hiso := evenCycleBip_noIsolates hk
  refine ⟨bipartiteEncode_chordalBipartite (evenCycleBip k),
    (bipartiteEncode_matrixBagWidthLe_iff hk hk hiso 2).mpr (evenCycleBip_bipChargeLe_two hk),
    ?_⟩
  rw [matrixBagWidthLe_one_iff, bipartiteEncode_matrixChainBags_iff hk hk hiso]
  exact evenCycleBip_not_forest hk

/-! ### 5E. Exact Width `min(p, q)` of `A(K_{p,q})` & Unbounded Chordal-Bipartite Bi-Star / Bi-Comb Width -/

/-- Complete bipartite incidence `K_{p,q}` on `(Fin p, Fin q)`. -/
def completeBip (p q : Nat) : Fin p → Fin q → Bool := fun _ _ => true

theorem completeBip_noIsolates {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    NoIsolates (completeBip p q) :=
  ⟨fun _ => ⟨⟨0, hq⟩, rfl⟩, fun _ => ⟨⟨0, hp⟩, rfl⟩⟩

/-- Exact bipartite charge of `K_{p,q}` (`p, q ≥ 1`): `b(K_{p,q}) = min(p, q)`.
Upper bound: fan / path decomposition holding all of the smaller part in every bag and one
vertex of the larger part per bag. Lower bound: `enter` between the deepest `rX(x*)` and
deepest `rY(y*)` forces either `bagX(rX(x*)) = Fin p` or `bagY(rY(y*)) = Fin q`. -/
theorem completeBip_bipChargeLe_iff {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (w : Nat) :
    BipChargeLe (completeBip p q) w ↔ min p q ≤ w := by
  constructor
  · intro hchg
    obtain ⟨m, t, bagX, bagY, rX, rY, hrX, hrY, hedge, hcard⟩ := hchg
    have hp_ne : finList p ≠ [] := by
      intro h; have hlen := congrArg List.length h; rw [length_finList] at hlen; simp at hlen; omega
    have hq_ne : finList q ≠ [] := by
      intro h; have hlen := congrArg List.length h; rw [length_finList] at hlen; simp at hlen; omega
    obtain ⟨x_star, _, hmaxX⟩ := exists_argmax_list (fun x : Fin p => t.depth (rX x)) hp_ne
    obtain ⟨y_star, _, hmaxY⟩ := exists_argmax_list (fun y : Fin q => t.depth (rY y)) hq_ne
    by_cases hd : t.depth (rX x_star) ≤ t.depth (rY y_star)
    · -- Every `x : Fin p` has `t.depth (rX x) ≤ t.depth (rY y_star)`, so `enter` puts `x ∈ bagX (rY y_star)`
      have hallX : ∀ x : Fin p, bagX (rY y_star) x = true := by
        intro x
        obtain ⟨b₀, hbX, hbY⟩ := hedge x y_star rfl
        have hdx : t.depth (rX x) ≤ t.depth (rY y_star) :=
          Nat.le_trans (hmaxX x (mem_finList x)) hd
        exact (enter (hrX x) (hrY y_star) ⟨b₀, hbX, hbY⟩ hdx).2
      have hlen_p : ((finList p).filter (bagX (rY y_star))).length = p := by
        have hfeq : (finList p).filter (bagX (rY y_star)) = finList p := by
          apply List.filter_eq_self.mpr
          intro x _; exact hallX x
        rw [hfeq, length_finList]
      have hpw : p ≤ w := hlen_p ▸ (hcard (rY y_star)).1
      exact Nat.le_trans (Nat.min_le_left p q) hpw
    · -- Symmetrically, every `y : Fin q` has `y ∈ bagY (rX x_star)`
      have hallY : ∀ y : Fin q, bagY (rX x_star) y = true := by
        intro y
        obtain ⟨b₀, hbX, hbY⟩ := hedge x_star y rfl
        have hdy : t.depth (rY y) ≤ t.depth (rX x_star) :=
          Nat.le_trans (hmaxY y (mem_finList y)) (by omega)
        exact (enter (hrY y) (hrX x_star) ⟨b₀, hbY, hbX⟩ hdy).2
      have hlen_q : ((finList q).filter (bagY (rX x_star))).length = q := by
        have hfeq : (finList q).filter (bagY (rX x_star)) = finList q := by
          apply List.filter_eq_self.mpr
          intro y _; exact hallY y
        rw [hfeq, length_finList]
      have hqw : q ≤ w := hlen_q ▸ (hcard (rX x_star)).2
      exact Nat.le_trans (Nat.min_le_right p q) hqw
  · intro hmin_le
    by_cases hpq : p ≤ q
    · -- `min p q = p ≤ w`: `pathTree q`, `bagX _ _ = true`, `bagY b y = decide (y = b)`
      have hpw : p ≤ w := by omega
      have h1w : 1 ≤ w := Nat.le_trans hp hpw
      let t := pathTree q hq
      refine ⟨q, t, (fun _ _ => true), (fun b y => decide (y = b)),
        (fun _ => ⟨0, hq⟩), (fun y => y), ?_, ?_, ?_, ?_⟩
      · intro _
        exact {
          mem := rfl
          above := fun _ => (root_all_at_tree_root t).above trivial
          path := fun _ _ _ => rfl
        }
      · intro y
        apply root_pathTree_of_interval hq (lo := y.val) (hi := y.val) (by omega) y.isLt
        intro b
        rw [decide_eq_true_iff]
        exact ⟨fun h => by subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
               fun ⟨h1, h2⟩ => Fin.ext (by omega)⟩
      · intro x y _
        exact ⟨y, rfl, decide_eq_true rfl⟩
      · intro b
        refine ⟨?_, ?_⟩
        · rw [List.filter_eq_self.mpr (fun _ _ => rfl), length_finList]; exact hpw
        · exact Nat.le_trans
            (filter_len_le_one_of_eq (fun y => decide (y = b)) b (fun _ h => of_decide_eq_true h))
            h1w
    · -- `q < p`, so `min p q = q ≤ w`: `pathTree p`, `bagX b x = decide (x = b)`, `bagY _ _ = true`
      have hqw : q ≤ w := by omega
      have h1w : 1 ≤ w := Nat.le_trans hq hqw
      let t := pathTree p hp
      refine ⟨p, t, (fun b x => decide (x = b)), (fun _ _ => true),
        (fun x => x), (fun _ => ⟨0, hp⟩), ?_, ?_, ?_, ?_⟩
      · intro x
        apply root_pathTree_of_interval hp (lo := x.val) (hi := x.val) (by omega) x.isLt
        intro b
        rw [decide_eq_true_iff]
        exact ⟨fun h => by subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
               fun ⟨h1, h2⟩ => Fin.ext (by omega)⟩
      · intro _
        exact {
          mem := rfl
          above := fun _ => (root_all_at_tree_root t).above trivial
          path := fun _ _ _ => rfl
        }
      · intro x _ _
        exact ⟨x, decide_eq_true rfl, rfl⟩
      · intro b
        refine ⟨?_, ?_⟩
        · exact Nat.le_trans
            (filter_len_le_one_of_eq (fun x => decide (x = b)) b (fun _ h => of_decide_eq_true h))
            h1w
        · rw [List.filter_eq_self.mpr (fun _ _ => rfl), length_finList]; exact hqw

/-- **Exact Bag-Width Equivalence for `A(K_{p,q})`**:
For `p, q ≥ 2`, `MatrixBagWidthLe (bipartiteEncode (completeBip p q)) w ↔ min p q ≤ w`. -/
theorem completeBipartite_matrixBagWidthLe_iff {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (w : Nat) :
    MatrixBagWidthLe (bipartiteEncode (completeBip p q)) w ↔ min p q ≤ w := by
  rw [bipartiteEncode_matrixBagWidthLe_iff hp hq
    (completeBip_noIsolates (by omega) (by omega)) w]
  exact completeBip_bipChargeLe_iff (by omega) (by omega) w

/-- **Exact Antichain Bag-Width `min(p, q)` of Chordal-Bipartite `A(K_{p,q})`**:
`bipartiteEncode (completeBip p q)` is chordal bipartite and has exact antichain bag-width
`min(p, q)` (`p, q ≥ 2`). -/
theorem completeBipartite_exact_bagWidth {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ChordalBipartite (bipartiteEncode (completeBip p q)) ∧
    MatrixBagWidthLe (bipartiteEncode (completeBip p q)) (min p q) ∧
    ¬ MatrixBagWidthLe (bipartiteEncode (completeBip p q)) (min p q - 1) := by
  refine ⟨bipartiteEncode_chordalBipartite (completeBip p q),
    (completeBipartite_matrixBagWidthLe_iff hp hq _).mpr (Nat.le_refl _),
    ?_⟩
  rw [completeBipartite_matrixBagWidthLe_iff hp hq]
  omega

/-- **Unbounded Antichain Bag-Width on Diameter-`2` Bi-Stars (`ChordalBipartite` Regime)**:
For every `w ≥ 2`, `biStarLift (bipartiteEncode (completeBip w w))` is bitree-convex on
diameter-`2` star host trees, chordal bipartite, and has exact antichain bag-width `w`.
This contrasts sharply with `3`-leaf host trees (`k13_max_bagWidth_exact_two`), where
every tree-convex matrix has `w(A) ≤ 2` and every chordal-bipartite tree-convex matrix has `w(A) ≤ 1`. -/
theorem biStar_chordalBipartite_unbounded_bagWidth (w : Nat) (hw : 2 ≤ w) :
    let A0 := bipartiteEncode (completeBip w w)
    let M := biStarLift A0
    IsBitreeConvex M (starTree _) (starTree _) ∧
    (∀ x y, treeDist (starTree (2 * w * w + w)) x y ≤ 2) ∧
    ChordalBipartite M ∧
    MatrixBagWidthLe M w ∧
    ¬ MatrixBagWidthLe M (w - 1) := by
  dsimp only
  obtain ⟨hcb, hle, hnle⟩ := completeBipartite_exact_bagWidth hw hw
  have hmin : min w w = w := Nat.min_self w
  rw [hmin] at hle hnle
  refine ⟨biStarLift_bitreeConvex _,
    starTree_diam_le_two _,
    (biStarLift_chordalBipartite_iff _).mpr hcb,
    (biStarLift_matrixBagWidthLe_iff _ w).mpr hle,
    ?_⟩
  rw [biStarLift_matrixBagWidthLe_iff _ (w - 1)]
  exact hnle

/-- **Unbounded Antichain Bag-Width on Subcubic (`Δ ≤ 3`) Bi-Combs (`ChordalBipartite` Regime)**:
For every `w ≥ 2`, `biCombLift (bipartiteEncode (completeBip w w))` is bitree-convex on
maximum-degree-`3` comb host trees, chordal bipartite, and has exact antichain bag-width `w`. -/
theorem biComb_chordalBipartite_unbounded_bagWidth (w : Nat) (hw : 2 ≤ w) :
    let A0 := bipartiteEncode (completeBip w w)
    let M := biCombLift A0
    IsBitreeConvex M (combTree _) (combTree _) ∧
    (∀ v, treeDeg (combTree (2 * w * w + w)) v ≤ 3) ∧
    ChordalBipartite M ∧
    MatrixBagWidthLe M w ∧
    ¬ MatrixBagWidthLe M (w - 1) := by
  dsimp only
  obtain ⟨hcb, hle, hnle⟩ := completeBipartite_exact_bagWidth hw hw
  have hmin : min w w = w := Nat.min_self w
  rw [hmin] at hle hnle
  refine ⟨biCombLift_bitreeConvex _,
    combTree_subcubic _,
    (biCombLift_chordalBipartite_iff _).mpr hcb,
    (biCombLift_matrixBagWidthLe_iff _ w).mpr hle,
    ?_⟩
  rw [biCombLift_matrixBagWidthLe_iff _ (w - 1)]
  exact hnle

end BipartiteChargeEncoding

/-! ## Master Synthesis Theorem (`antichainWidth_master_synthesis`) -/

/-- **Antichain Bag-Width & Bipartite Charge Master Synthesis**:
Unifies the five core structural pillars of `AntichainWidth.lean`:
1. **Duality, Mirsky Bound & Submatrix Heredity**:
   `w(A) = 1 ↔ MatrixChainBags A`, `w(A) = w(Aᵀ)` (FCA Galois duality),
   `|B| ≤ h · w` on height-`≤ h` posets, and induced submatrix monotonicity (`Lemma 2`).
2. **Universal Chordal-Bipartite Necessity, Nest-Point Bound & `K_{1,3}` Width-`2` Ceiling**:
   `MatrixChainBags A → ChordalBipartite A`, deleting a nest-point column shifts `w(A)` by at most `1`
   (`Equation (2)`), `w(gammaFreeWitness6) = 2`, and `max_{A on K_{1,3}} w(A) = 2`.
3. **Bipartite Charge Theorem (`Theorem 3` & `Corollary 4`)**:
   Every `A(F)` is chordal bipartite with `w(A(F)) = b(F)` (`bipartiteEncode_matrixBagWidthLe_iff`),
   `w(A(F)) = 1 ↔ F` is a forest, `w(A(C_{2k})) = 2`, and `w(A(K_{p,q})) = min(p, q)`.
4. **All-Width Bi-Star / Bi-Comb Invariance & Unbounded Chordal-Bipartite Width**:
   `biStarLift` (diameter `≤ 2`) and `biCombLift` (`Δ ≤ 3`) preserve exact `w(A) ≥ 1` and
   `ChordalBipartite`, producing chordal-bipartite bitree-convex families of every exact width `w ≥ 2`.
5. **Hardness of Width-`1` Recognition on Both Minimal Superclasses of `3`-Leaf Trees**:
   `(1,2,3)-SAT` reduces in polynomial size to `MatrixChainBags` (`w = 1`) on diameter-`2` bi-stars
   and on subcubic (`Δ ≤ 3`) bi-combs. -/
theorem antichainWidth_master_synthesis :
    -- (1) Duality & submatrix heredity
    (∀ {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (w : Nat),
      (MatrixBagWidthLe A 1 ↔ MatrixChainBags A) ∧
      (MatrixBagWidthLe A w ↔ MatrixBagWidthLe (transposeMatrix A) w)) ∧
    (∀ {mR mC nR nC : Nat} (B : Fin mR → Fin mC → Bool) (A : Fin nR → Fin nC → Bool) (w : Nat),
      IsSubmatrix B A → MatrixBagWidthLe A w → MatrixBagWidthLe B w) ∧
    -- (2) Universal necessity and exact K_{1,3} max width 2
    (∀ {nR nC : Nat} (A : Fin nR → Fin nC → Bool),
      MatrixChainBags A → ChordalBipartite A) ∧
    ((∀ {nR : Nat} (A : Fin nR → Fin 4 → Bool),
      IsRowTreeConvex A (starTree 3) → MatrixBagWidthLe A 2) ∧
     IsRowTreeConvex (starCrownMatrix 3) (starTree 3) ∧
     MatrixBagWidthLe (starCrownMatrix 3) 2 ∧
     ¬ MatrixBagWidthLe (starCrownMatrix 3) 1) ∧
    -- (3) Theorem 3 (`w(A(F)) = b(F)`), Corollary 4 (`w(A(C_{2k})) = 2`), and `w(A(K_{p,q})) = min(p,q)`
    (∀ {p q : Nat} (E : Fin p → Fin q → Bool) (w : Nat),
      2 ≤ p → 2 ≤ q → NoIsolates E →
      ChordalBipartite (bipartiteEncode E) ∧
      (MatrixBagWidthLe (bipartiteEncode E) w ↔ BipChargeLe E w)) ∧
    (∀ (k : Nat), 2 ≤ k →
      ChordalBipartite (bipartiteEncode (evenCycleBip k)) ∧
      MatrixBagWidthLe (bipartiteEncode (evenCycleBip k)) 2 ∧
      ¬ MatrixBagWidthLe (bipartiteEncode (evenCycleBip k)) 1) ∧
    -- (4) Unbounded chordal-bipartite width on diameter-2 bi-stars and Δ ≤ 3 bi-combs
    (∀ (w : Nat), 2 ≤ w →
      ChordalBipartite (biStarLift (bipartiteEncode (completeBip w w))) ∧
      MatrixBagWidthLe (biStarLift (bipartiteEncode (completeBip w w))) w ∧
      ¬ MatrixBagWidthLe (biStarLift (bipartiteEncode (completeBip w w))) (w - 1) ∧
      ChordalBipartite (biCombLift (bipartiteEncode (completeBip w w))) ∧
      MatrixBagWidthLe (biCombLift (bipartiteEncode (completeBip w w))) w ∧
      ¬ MatrixBagWidthLe (biCombLift (bipartiteEncode (completeBip w w))) (w - 1)) ∧
    -- (5) (1,2,3)-SAT equivalence on diameter-2 bi-stars and Δ ≤ 3 bi-combs
    (∀ {n : Nat} (F : List (NPCompleteness.Clause123 n)),
      (NPCompleteness.Sat123 F ↔ MatrixBagWidthLe (sat123StarMatrix F) 1) ∧
      (NPCompleteness.Sat123 F ↔ MatrixBagWidthLe (sat123CombMatrix F) 1)) := by
  refine ⟨?_, ?_, ?_, ⟨fun A h => k13_max_bagWidth_exact_two.1 _ A h, k13_max_bagWidth_exact_two.2.1⟩,
    ?_, ?_, ?_, ?_⟩
  · intro _ _ A w
    exact ⟨matrixBagWidthLe_one_iff A, matrixBagWidthLe_transpose_iff A w⟩
  · intro _ _ _ _ _ _ _ hsub hw
    exact submatrix_matrixBagWidthLe hsub hw
  · intro _ _ _ hcb
    exact matrixChainBags_imp_chordalBipartite hcb
  · intro _ _ E w hp hq hiso
    exact ⟨bipartiteEncode_chordalBipartite E, bipartiteEncode_matrixBagWidthLe_iff hp hq hiso w⟩
  · intro k hk
    exact evenCycleEncode_exact_bagWidth_two hk
  · intro w hw
    obtain ⟨_, _, hcbS, hleS, hnS⟩ := biStar_chordalBipartite_unbounded_bagWidth w hw
    obtain ⟨_, _, hcbC, hleC, hnC⟩ := biComb_chordalBipartite_unbounded_bagWidth w hw
    exact ⟨hcbS, hleS, hnS, hcbC, hleC, hnC⟩
  · intro _ F
    exact ⟨(sat123_iff_biStarLift_chainBags F).2.2.2.2,
           (sat123_iff_biCombLift_chainBags F).2.2.2.2⟩

end ChainBags.AntichainWidth

/-! ## Axiom Verification Transcript -/

#print axioms ChainBags.AntichainWidth.matrixBagWidthLe_one_iff
#print axioms ChainBags.AntichainWidth.matrixBagWidthLe_transpose_iff
#print axioms ChainBags.AntichainWidth.poset_mirsky_bagCard_le_mul
#print axioms ChainBags.AntichainWidth.submatrix_matrixBagWidthLe
#print axioms ChainBags.AntichainWidth.cycleHoleMatrix_exact_bagWidth_two
#print axioms ChainBags.AntichainWidth.matrixChainBags_imp_chordalBipartite
#print axioms ChainBags.AntichainWidth.nestPoint_matrixBagWidthLe_succ
#print axioms ChainBags.AntichainWidth.nestRow_matrixBagWidthLe_succ
#print axioms ChainBags.AntichainWidth.gammaFreeWitness6_exact_bagWidth_two
#print axioms ChainBags.AntichainWidth.k13_max_bagWidth_exact_two
#print axioms ChainBags.AntichainWidth.biStarLift_matrixBagWidthLe_iff
#print axioms ChainBags.AntichainWidth.biCombLift_matrixBagWidthLe_iff
#print axioms ChainBags.AntichainWidth.sat123_iff_biStarLift_chainBags
#print axioms ChainBags.AntichainWidth.sat123_iff_biCombLift_chainBags
#print axioms ChainBags.AntichainWidth.bipartiteEncode_chordalBipartite
#print axioms ChainBags.AntichainWidth.bipartiteEncode_matrixBagWidthLe_iff
#print axioms ChainBags.AntichainWidth.bipartiteEncode_matrixChainBags_iff
#print axioms ChainBags.AntichainWidth.evenCycleEncode_exact_bagWidth_two
#print axioms ChainBags.AntichainWidth.completeBipartite_matrixBagWidthLe_iff
#print axioms ChainBags.AntichainWidth.completeBipartite_exact_bagWidth
#print axioms ChainBags.AntichainWidth.biStar_chordalBipartite_unbounded_bagWidth
#print axioms ChainBags.AntichainWidth.biComb_chordalBipartite_unbounded_bagWidth
#print axioms ChainBags.AntichainWidth.antichainWidth_master_synthesis


