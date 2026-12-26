import AntichainWidth

set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace ChainBags.DoublyLexicalStars

open ChainBags.PlanarIntervals
open ChainBags.TreeConvex
open ChainBags.ThreeLeafTrees
open ChainBags.AntichainWidth

/-!
# Doubly Lexical Orderings, Universal Bitree Convexity, Nest-Point Bounds, and the Star Dichotomy

We formalize in Lean 4.19.0 (`Std` only, `-DwarningAsError=true`, zero `sorry`, zero `native_decide`),
directly atop `ChainBags.AntichainWidth`, `ChainBags.ThreeLeafTrees`,
`ChainBags.TreeConvex`, `ChainBags.PlanarIntervals`, and `ChainBags.NPCompleteness`, the structural
foundations of **doubly lexical orderings, universal bitree convexity, nest-point elimination,
five-column chain-bag universality, and the exact star leaf-count phase transition**:

1. **Doubly Lexical Orderings & Lubiw's Staircase Theorem (`chordalBipartite_iff_exists_gammaFree`)**:
   Every finite binary matrix `A : Fin nR → Fin nC → Bool` admits row and column permutations
   `(π, σ)` placing `A` in doubly lexical order (`exists_doublyLexical_perm`, proved via finite
   ascent on the symmetric binary potential `∑_{A(π i, σ j) = true} 2^{i + j}`). Any `Γ`-submatrix
   inside a doubly lexically ordered matrix triggers Lubiw's rightmost/bottommost staircase
   extension, terminating in an explicit Hamiltonian `BipartiteHole` of order `k ≥ 3`
   (`doublyLexical_chordalBipartite_isGammaFree`). Combining with `gammaFree_implies_chordalBipartite`
   establishes the fundamental **Anstee–Farber / Hoffman–Kolen–Sakarovitch / Lubiw Equivalence**:
   `ChordalBipartite A ↔ ∃ π σ, IsGammaFree (permMatrix A π σ) Fin.val Fin.val`.

2. **Constructive Universal Bitree Convexity & Anstee–Farber Nest-Point Theorem**:
   Every `Γ`-free matrix (`nC ≥ 1`) is row-tree-convex on an explicit parent-increasing tree
   `gammaColTree` (`gammaFree_isRowTreeConvex`), proving that **every nonempty chordal-bipartite
   matrix is simultaneously row-tree-convex and column-tree-convex (`IsBitreeConvex`)** on explicit
   host trees (`chordalBipartite_exists_bitreeConvex`). Furthermore, column `0` of any `Γ`-free
   matrix is constructively a column nest point (`gammaFree_zero_isColNestPoint`), closing the
   paper-only Anstee–Farber / Brault-Baron nest-point existence gap (`chordalBipartite_exists_colNestPoint`,
   `chordalBipartite_exists_rowNestPoint`).

3. **Star Leaf-Core Equivalence (`starRowConvex_bagWidth_iff_leafCore`)**:
   For every `d : Nat`, every `nR × (d + 1)` matrix `A` row-tree-convex on `starTree d` (`K_{1, d}`),
   and every width `w ≥ 1`, restricting the hub-containing rows of `A` to the `d` leaf columns yields
   `starLeafCore A` with **identical** antichain bag-width:
   `MatrixBagWidthLe A w ↔ MatrixBagWidthLe (starLeafCore A) w`.

4. **Unbounded-Row Five-Column Universality, Sharp Small-Side Width Bound, & `K_{1, 5}` vs `K_{1, 6}`**:
   Combining universal bitree convexity with `≤ 4`-vertex leaf counting (`leafCount ≤ 3`),
   `5`-vertex tree classification (`leafCount ≤ 3` or isomorphic to `K_{1, 4}`), and the star
   leaf-core reduction proves—with **zero brute-force enumeration**—that **every** `nR × nC`
   chordal-bipartite matrix with `min nR nC ≤ 5` (for **arbitrary unbounded** `nR, nC : Nat`)
   satisfies `MatrixChainBags A` (`chordalBipartite_le_five_cols_chainBags`,
   `chordalBipartite_le_five_rows_chainBags`), yielding the sharp universal small-side bound
   `ChordalBipartite A → MatrixBagWidthLe A (max 1 (min nR nC - 4))`
   (`chordalBipartite_bagWidth_le_min_sub_four`). On pure stars `K_{1, d}`, **every** chordal-bipartite
   row- or column-`starTree d`-convex matrix satisfies `MatrixChainBags` for all `d ≤ 5` (up to `6`
   columns!), tight at `d = 6` (`starLift gammaFreeWitness6`, `w = 2`) and contrasted with `4`-leaf
   double-stars where `gammaFreeWitness6` already forces `w = 2` at `ℓ = 4`.

-/

/-! ## Section 1: Finite Permutations, Doubly Lexical Orderings, and Lubiw's Staircase Theorem -/

/-- Explicit bijection on `Fin n` (self-contained finite permutation). -/
structure FinPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Identity permutation on `Fin n`. -/
def FinPerm.refl (n : Nat) : FinPerm n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse of a `FinPerm n`. -/
def FinPerm.symm {n : Nat} (p : FinPerm n) : FinPerm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

/-- Composition `(p.trans q) i = q (p i)` of two permutations on `Fin n`. -/
def FinPerm.trans {n : Nat} (p q : FinPerm n) : FinPerm n where
  toFun i := q.toFun (p.toFun i)
  invFun i := p.invFun (q.invFun i)
  left_inv i := by simp [q.left_inv, p.left_inv]
  right_inv i := by simp [p.right_inv, q.right_inv]

/-- Transposition swapping `a` and `b` in `Fin n`. -/
def swapFin {n : Nat} (a b : Fin n) : FinPerm n where
  toFun i := if i = a then b else if i = b then a else i
  invFun i := if i = a then b else if i = b then a else i
  left_inv i := by
    by_cases hia : i = a
    · subst hia; by_cases hab : i = b <;> simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  right_inv i := by
    by_cases hia : i = a
    · subst hia; by_cases hab : i = b <;> simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]

/-- Permuted matrix `(permMatrix A π σ) i j = A (π.toFun i) (σ.toFun j)`. -/
def permMatrix {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (π : FinPerm nR) (σ : FinPerm nC) : Fin nR → Fin nC → Bool :=
  fun i j => A (π.toFun i) (σ.toFun j)

/-- Computable minimum index `i : Fin n` with `p i = true` (`none` if all `false`). -/
def findMinFin : {n : Nat} → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    if p ⟨0, Nat.zero_lt_succ n⟩ then
      some ⟨0, Nat.zero_lt_succ n⟩
    else
      match findMinFin (fun k : Fin n => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) with
      | some k => some ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      | none => none

theorem findMinFin_none : ∀ {n : Nat} {p : Fin n → Bool},
    findMinFin p = none → ∀ i : Fin n, p i = false
  | 0, _, _, i => nomatch i
  | n + 1, p, hnone, i => by
    dsimp only [findMinFin] at hnone
    cases hp0 : p ⟨0, Nat.zero_lt_succ n⟩
    · rw [if_neg (by rw [hp0]; exact Bool.noConfusion)] at hnone
      cases hm : findMinFin (fun k : Fin n => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) with
      | some k => rw [hm] at hnone; exact Option.noConfusion hnone
      | none =>
        have hi_lt := i.isLt
        by_cases hi0 : i.val = 0
        · have hf : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
          rw [hf]; exact hp0
        · have hf : i = ⟨(i.val - 1) + 1, by omega⟩ :=
            Fin.ext (show i.val = (i.val - 1) + 1 by omega)
          rw [hf]
          exact findMinFin_none hm ⟨i.val - 1, by omega⟩
    · rw [if_pos hp0] at hnone
      exact Option.noConfusion hnone

theorem findMinFin_some : ∀ {n : Nat} {p : Fin n → Bool} {i₀ : Fin n},
    findMinFin p = some i₀ → p i₀ = true ∧ ∀ i : Fin n, p i = true → i₀.val ≤ i.val
  | 0, _, i₀, _ => nomatch i₀
  | n + 1, p, i₀, hsome => by
    dsimp only [findMinFin] at hsome
    cases hp0 : p ⟨0, Nat.zero_lt_succ n⟩
    · rw [if_neg (by rw [hp0]; exact Bool.noConfusion)] at hsome
      cases hm : findMinFin (fun k : Fin n => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) with
      | none => rw [hm] at hsome; exact Option.noConfusion hsome
      | some k =>
        rw [hm] at hsome
        injection hsome with hk_eq
        subst hk_eq
        obtain ⟨hpk, hk_min⟩ := findMinFin_some hm
        refine ⟨hpk, fun i hi => ?_⟩
        have hi_lt := i.isLt
        by_cases hi0 : i.val = 0
        · have hf : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
          rw [hf, hp0] at hi; exact Bool.noConfusion hi
        · have hle : k.val ≤ i.val - 1 := hk_min ⟨i.val - 1, by omega⟩ (by
            have hf : (⟨(i.val - 1) + 1, by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (show (i.val - 1) + 1 = i.val by omega)
            rwa [hf])
          change k.val + 1 ≤ i.val
          omega
    · rw [if_pos hp0] at hsome
      injection hsome with h0_eq
      subst h0_eq
      exact ⟨hp0, fun _ _ => Nat.zero_le _⟩

/-- Computable maximum index `j : Fin n` with `p j = true` (`none` if all `false`). -/
def findMaxFin : {n : Nat} → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    if p ⟨n, Nat.lt_succ_self n⟩ then
      some ⟨n, Nat.lt_succ_self n⟩
    else
      match findMaxFin (fun k : Fin n => p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with
      | some k => some ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
      | none => none

theorem findMaxFin_none : ∀ {n : Nat} {p : Fin n → Bool},
    findMaxFin p = none → ∀ j : Fin n, p j = false
  | 0, _, _, j => nomatch j
  | n + 1, p, hnone, j => by
    dsimp only [findMaxFin] at hnone
    cases hpn : p ⟨n, Nat.lt_succ_self n⟩
    · rw [if_neg (by rw [hpn]; exact Bool.noConfusion)] at hnone
      cases hm : findMaxFin (fun k : Fin n => p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with
      | some k => rw [hm] at hnone; exact Option.noConfusion hnone
      | none =>
        have hj_lt := j.isLt
        by_cases hjn : j.val = n
        · have hf : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
          rw [hf]; exact hpn
        · exact findMaxFin_none hm ⟨j.val, by omega⟩
    · rw [if_pos hpn] at hnone
      exact Option.noConfusion hnone

theorem findMaxFin_some : ∀ {n : Nat} {p : Fin n → Bool} {j₀ : Fin n},
    findMaxFin p = some j₀ → p j₀ = true ∧ ∀ j : Fin n, p j = true → j.val ≤ j₀.val
  | 0, _, j₀, _ => nomatch j₀
  | n + 1, p, j₀, hsome => by
    dsimp only [findMaxFin] at hsome
    cases hpn : p ⟨n, Nat.lt_succ_self n⟩
    · rw [if_neg (by rw [hpn]; exact Bool.noConfusion)] at hsome
      cases hm : findMaxFin (fun k : Fin n => p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with
      | none => rw [hm] at hsome; exact Option.noConfusion hsome
      | some k =>
        rw [hm] at hsome
        injection hsome with hk_eq
        subst hk_eq
        obtain ⟨hpk, hk_max⟩ := findMaxFin_some hm
        refine ⟨hpk, fun j hj => ?_⟩
        have hj_lt := j.isLt
        by_cases hjn : j.val = n
        · have hf : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
          rw [hf, hpn] at hj; exact Bool.noConfusion hj
        · exact hk_max ⟨j.val, by omega⟩ hj
    · rw [if_pos hpn] at hsome
      injection hsome with hn_eq
      subst hn_eq
      exact ⟨hpn, fun j _ => by have := j.isLt; dsimp only; omega⟩

/-- Right-to-left binary value `∑_{j = 0}^{n - 1} [v j] · 2^j` of a Boolean vector `v : Fin n → Bool`. -/
def vecBinVal : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, v =>
    vecBinVal (fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
      if v ⟨n, Nat.lt_succ_self n⟩ then 2 ^ n else 0

theorem vecBinVal_lt_two_pow : ∀ {n : Nat} (v : Fin n → Bool), vecBinVal v < 2 ^ n
  | 0, _ => by simp [vecBinVal]
  | n + 1, v => by
    have ih := vecBinVal_lt_two_pow (fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
    dsimp only [vecBinVal]
    split <;> omega

/-- Rightmost-difference lemma for `vecBinVal`:
if `vecBinVal u ≤ vecBinVal v` and `u j₀ = true` while `v j₀ = false`, then at the largest index
`jMax` where `u` and `v` differ we have `j₀ < jMax`, `u jMax = false`, `v jMax = true`, and
`∀ k > jMax, u k = v k`. -/
theorem vecBinVal_rightmost_diff :
    ∀ {n : Nat} {u v : Fin n → Bool}, vecBinVal u ≤ vecBinVal v →
      ∀ (j₀ : Fin n), u j₀ = true → v j₀ = false →
      ∃ jMax : Fin n, j₀.val < jMax.val ∧ u jMax = false ∧ v jMax = true ∧
        ∀ k : Fin n, jMax.val < k.val → u k = v k
  | 0, _, _, _, j₀, _, _ => nomatch j₀
  | n + 1, u, v, hle, j₀, hu₀, hv₀ => by
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let u' : Fin n → Bool := fun j => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let v' : Fin n → Bool := fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hu_lt := vecBinVal_lt_two_pow u'
    have hv_lt := vecBinVal_lt_two_pow v'
    have hj₀_bound := j₀.isLt
    change vecBinVal u' + (if u top then 2 ^ n else 0) ≤
      vecBinVal v' + (if v top then 2 ^ n else 0) at hle
    cases hut : u top <;> cases hvt : v top
    · rw [hut, hvt] at hle
      have hle' : vecBinVal u' ≤ vecBinVal v' := by simp at hle; exact hle
      have hj₀_lt : j₀.val < n := by
        by_cases heq : j₀.val = n
        · have hjtop : j₀ = top := Fin.ext heq
          rw [hjtop, hut] at hu₀; exact Bool.noConfusion hu₀
        · omega
      obtain ⟨j', hj'_gt, huj', hvj', htail⟩ :=
        vecBinVal_rightmost_diff hle' ⟨j₀.val, hj₀_lt⟩ hu₀ hv₀
      refine ⟨⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩, hj'_gt, huj', hvj', ?_⟩
      intro k hk
      have hk_bound := k.isLt
      by_cases hkn : k.val = n
      · have hktop : k = top := Fin.ext hkn
        rw [hktop, hut, hvt]
      · exact htail ⟨k.val, by omega⟩ hk
    · have hj₀_lt : j₀.val < n := by
        by_cases heq : j₀.val = n
        · have hjtop : j₀ = top := Fin.ext heq
          rw [hjtop, hut] at hu₀; exact Bool.noConfusion hu₀
        · omega
      refine ⟨top, hj₀_lt, hut, hvt, ?_⟩
      intro k hk
      have hk_bound := k.isLt
      dsimp only [top] at hk
      omega
    · rw [hut, hvt] at hle
      simp at hle
      omega
    · rw [hut, hvt] at hle
      simp only [↓reduceIte] at hle
      have hle' : vecBinVal u' ≤ vecBinVal v' := by omega
      have hj₀_lt : j₀.val < n := by
        by_cases heq : j₀.val = n
        · have hjtop : j₀ = top := Fin.ext heq
          rw [hjtop, hvt] at hv₀; exact Bool.noConfusion hv₀
        · omega
      obtain ⟨j', hj'_gt, huj', hvj', htail⟩ :=
        vecBinVal_rightmost_diff hle' ⟨j₀.val, hj₀_lt⟩ hu₀ hv₀
      refine ⟨⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩, hj'_gt, huj', hvj', ?_⟩
      intro k hk
      have hk_bound := k.isLt
      by_cases hkn : k.val = n
      · have hktop : k = top := Fin.ext hkn
        rw [hktop, hut, hvt]
      · exact htail ⟨k.val, by omega⟩ hk

/-- A matrix `A : Fin nR → Fin nC → Bool` is **doubly lexically ordered** when its row binary values
are nondecreasing top-to-bottom and its column binary values are nondecreasing left-to-right. -/
def IsDoublyLexical {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Prop :=
  (∀ i₁ i₂ : Fin nR, i₁.val < i₂.val → vecBinVal (A i₁) ≤ vecBinVal (A i₂)) ∧
  (∀ j₁ j₂ : Fin nC, j₁.val < j₂.val →
    vecBinVal (fun i => A i j₁) ≤ vecBinVal (fun i => A i j₂))

/-- Weighted finite sum `∑_{i = 0}^{m - 1} 2^i · f i`. -/
def weightedSum : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f =>
    weightedSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      2 ^ m * f ⟨m, Nat.lt_succ_self m⟩

private theorem weightedSum_zero : ∀ (m : Nat), weightedSum (m := m) (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by
    dsimp only [weightedSum]
    rw [weightedSum_zero m]
    simp

private theorem weightedSum_congr : ∀ {m : Nat} {f g : Fin m → Nat},
    (∀ i : Fin m, f i = g i) → weightedSum f = weightedSum g
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    dsimp only [weightedSum]
    rw [weightedSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨m, Nat.lt_succ_self m⟩]

private theorem weightedSum_add : ∀ {m : Nat} (f g : Fin m → Nat),
    weightedSum (fun i => f i + g i) = weightedSum f + weightedSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    dsimp only [weightedSum]
    rw [weightedSum_add, Nat.mul_add]
    omega

private theorem weightedSum_mul_const : ∀ {m : Nat} (c : Nat) (f : Fin m → Nat),
    weightedSum (fun i => c * f i) = c * weightedSum f
  | 0, _, _ => by simp [weightedSum]
  | m + 1, c, f => by
    dsimp only [weightedSum]
    rw [weightedSum_mul_const, Nat.mul_add]
    have hmul : 2 ^ m * (c * f ⟨m, Nat.lt_succ_self m⟩) =
        c * (2 ^ m * f ⟨m, Nat.lt_succ_self m⟩) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) c, Nat.mul_assoc]
    rw [hmul]

private theorem weightedSum_bound : ∀ {m B : Nat} (f : Fin m → Nat),
    (∀ i : Fin m, f i ≤ B) → weightedSum f ≤ 2 ^ m * B
  | 0, _, _, _ => by simp [weightedSum]
  | m + 1, B, f, hb => by
    have ih := weightedSum_bound (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hb _)
    have hm := Nat.mul_le_mul_left (2 ^ m) (hb ⟨m, Nat.lt_succ_self m⟩)
    have hpow : 2 ^ (m + 1) * B = 2 ^ m * B + 2 ^ m * B := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    dsimp only [weightedSum]
    omega

private theorem weightedSum_point : ∀ {n : Nat} (k : Nat) (_hk : k < n) (v : Nat),
    weightedSum (fun i : Fin n => if i.val = k then v else 0) = 2 ^ k * v
  | 0, _, hk, _ => by omega
  | n + 1, k, hk, v => by
    dsimp only [weightedSum]
    by_cases hkn : k = n
    · rw [hkn]
      have hzero : weightedSum (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val = n then v else 0) = 0 := by
        rw [weightedSum_congr (g := fun _ => 0) (fun i => by
          have := i.isLt; dsimp only; exact if_neg (by omega))]
        exact weightedSum_zero n
      rw [hzero]
      simp
    · rw [weightedSum_point k (by omega) v]
      have hne : n ≠ k := fun h => hkn h.symm
      simp [hne]

private theorem weightedSum_indicator : ∀ {n : Nat} (v : Fin n → Bool),
    weightedSum (fun i : Fin n => if v i then 1 else 0) = vecBinVal v
  | 0, _ => rfl
  | n + 1, v => by
    dsimp only [weightedSum, vecBinVal]
    rw [weightedSum_indicator (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    cases v ⟨n, Nat.lt_succ_self n⟩ <;> simp

private theorem two_pow_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by omega)
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
    by_cases hab : a = b
    · subst hab; omega
    · have := ih (by omega); omega

/-- Swapping two positions `a < b` where `f b < f a` strictly increases `weightedSum`. -/
private theorem weightedSum_swap_lt :
    ∀ {m : Nat} (f : Fin m → Nat) (a b : Fin m),
      a.val < b.val → f b < f a →
      weightedSum f < weightedSum (fun i => f ((swapFin a b).toFun i))
  | 0, _, a, _, _, _ => nomatch a
  | m + 1, f, a, b, hab, hfb => by
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let f' : Fin m → Nat := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hb_bound := b.isLt
    by_cases hbm : b.val = m
    · have hbtop : b = top := Fin.ext hbm
      subst hbtop
      have ha_lt_m : a.val < m := hab
      let base : Fin m → Nat := fun i => if i.val = a.val then 0 else f' i
      have hf'_decomp : ∀ i : Fin m,
          f' i = base i + (if i.val = a.val then f a else 0) := by
        intro i
        dsimp only [base, f']
        by_cases hia : i.val = a.val
        · have hi_eq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a := Fin.ext hia
          simp [hia, hi_eq]
        · simp [hia]
      let g : Fin (m + 1) → Nat := fun i => f ((swapFin a top).toFun i)
      let g' : Fin m → Nat := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hg'_decomp : ∀ i : Fin m,
          g' i = base i + (if i.val = a.val then f top else 0) := by
        intro i
        dsimp only [base, g', g, swapFin, f']
        by_cases hia : i.val = a.val
        · have hi_eq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a := Fin.ext hia
          simp [hia, hi_eq]
        · have hne_a : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
            fun h => hia (congrArg Fin.val h)
          have hne_top : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ top :=
            fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hia, hne_a, hne_top]
      have hwf' : weightedSum f' = weightedSum base + 2 ^ a.val * f a := by
        rw [weightedSum_congr hf'_decomp, weightedSum_add, weightedSum_point a.val ha_lt_m (f a)]
      have hwg' : weightedSum g' = weightedSum base + 2 ^ a.val * f top := by
        rw [weightedSum_congr hg'_decomp, weightedSum_add, weightedSum_point a.val ha_lt_m (f top)]
      have hgtop : g top = f a := by
        dsimp only [g, swapFin]
        have htop_ne_a : top ≠ a := fun h => Nat.ne_of_lt ha_lt_m (congrArg Fin.val h).symm
        simp [htop_ne_a]
      change weightedSum f' + 2 ^ m * f top < weightedSum g' + 2 ^ m * g top
      rw [hwf', hwg', hgtop]
      have hpow_lt : 2 ^ a.val < 2 ^ m := two_pow_strict_mono ha_lt_m
      have hdiff_pos : 0 < (2 ^ m - 2 ^ a.val) * (f a - f top) :=
        Nat.mul_pos (by omega) (by omega)
      have hsub1 : (2 ^ m - 2 ^ a.val) * (f a - f top) =
          (2 ^ m - 2 ^ a.val) * f a - (2 ^ m - 2 ^ a.val) * f top :=
        Nat.mul_sub_left_distrib _ _ _
      have hsub2 : (2 ^ m - 2 ^ a.val) * f a = 2 ^ m * f a - 2 ^ a.val * f a :=
        Nat.sub_mul _ _ _
      have hsub3 : (2 ^ m - 2 ^ a.val) * f top = 2 ^ m * f top - 2 ^ a.val * f top :=
        Nat.sub_mul _ _ _
      have hle1 : 2 ^ a.val * f a ≤ 2 ^ m * f a := Nat.mul_le_mul_right _ (Nat.le_of_lt hpow_lt)
      have hle2 : 2 ^ a.val * f top ≤ 2 ^ m * f top := Nat.mul_le_mul_right _ (Nat.le_of_lt hpow_lt)
      omega
    · have hb_lt : b.val < m := by omega
      have ha_lt : a.val < m := by omega
      let a' : Fin m := ⟨a.val, ha_lt⟩
      let b' : Fin m := ⟨b.val, hb_lt⟩
      have ih := weightedSum_swap_lt f' a' b' hab hfb
      have hcongr : weightedSum (fun i : Fin m => f' ((swapFin a' b').toFun i)) =
          weightedSum (fun i : Fin m => f ((swapFin a b).toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
        apply weightedSum_congr
        intro i
        dsimp only [f', swapFin]
        by_cases hia : i.val = a.val
        · have hi1 : i = a' := Fin.ext hia
          have hi2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a := Fin.ext hia
          rw [if_pos hi1, if_pos hi2]
        · have hi1 : i ≠ a' := fun h => hia (congrArg Fin.val h)
          have hi2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
            fun h => hia (congrArg Fin.val h)
          rw [if_neg hi1, if_neg hi2]
          by_cases hib : i.val = b.val
          · have hj1 : i = b' := Fin.ext hib
            have hj2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = b := Fin.ext hib
            rw [if_pos hj1, if_pos hj2]
          · have hj1 : i ≠ b' := fun h => hib (congrArg Fin.val h)
            have hj2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ b :=
              fun h => hib (congrArg Fin.val h)
            rw [if_neg hj1, if_neg hj2]
      have htop_eq : f ((swapFin a b).toFun top) = f top := by
        dsimp only [swapFin]
        have hta : top ≠ a := fun h => Nat.ne_of_lt ha_lt (congrArg Fin.val h).symm
        have htb : top ≠ b := fun h => Nat.ne_of_lt hb_lt (congrArg Fin.val h).symm
        simp [hta, htb]
      change weightedSum f' + 2 ^ m * f top <
        weightedSum (fun i : Fin m => f ((swapFin a b).toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) +
          2 ^ m * f ((swapFin a b).toFun top)
      rw [← hcongr, htop_eq]
      omega

/-- Computable search for an inversion `(i₁, i₂)` with `i₁.val < i₂.val` and `f i₂ < f i₁`. -/
def findInversion {m : Nat} (f : Fin m → Nat) : Option (Fin m × Fin m) :=
  let rowHasInv : Fin m → Bool := fun i₁ =>
    (findMinFin (fun i₂ : Fin m => decide (i₁.val < i₂.val ∧ f i₂ < f i₁))).isSome
  match findMinFin rowHasInv with
  | none => none
  | some i₁ =>
    match findMinFin (fun i₂ : Fin m => decide (i₁.val < i₂.val ∧ f i₂ < f i₁)) with
    | none => none
    | some i₂ => some (i₁, i₂)

private theorem findInversion_none {m : Nat} {f : Fin m → Nat}
    (hnone : findInversion f = none) :
    ∀ i₁ i₂ : Fin m, i₁.val < i₂.val → f i₁ ≤ f i₂ := by
  intro i₁ i₂ hij
  by_cases hle : f i₁ ≤ f i₂
  · exact hle
  · exfalso
    have hgt : f i₂ < f i₁ := by omega
    dsimp only [findInversion] at hnone
    cases hm1 : findMinFin (fun a : Fin m =>
        (findMinFin (fun b : Fin m => decide (a.val < b.val ∧ f b < f a))).isSome) with
    | none =>
      have ha := findMinFin_none hm1 i₁
      cases hm2 : findMinFin (fun b : Fin m => decide (i₁.val < b.val ∧ f b < f i₁)) with
      | some _ => rw [hm2] at ha; exact Bool.noConfusion ha
      | none =>
        have hb := findMinFin_none hm2 i₂
        simp [hij, hgt] at hb
    | some a₀ =>
      rw [hm1] at hnone
      obtain ⟨ha₀_some, _⟩ := findMinFin_some hm1
      cases hm2 : findMinFin (fun b : Fin m => decide (a₀.val < b.val ∧ f b < f a₀)) with
      | none => rw [hm2] at ha₀_some; exact Bool.noConfusion ha₀_some
      | some b₀ => dsimp only at hnone; rw [hm2] at hnone; exact Option.noConfusion hnone

private theorem findInversion_some {m : Nat} {f : Fin m → Nat} {p : Fin m × Fin m}
    (hsome : findInversion f = some p) :
    p.1.val < p.2.val ∧ f p.2 < f p.1 := by
  dsimp only [findInversion] at hsome
  cases hm1 : findMinFin (fun a : Fin m =>
      (findMinFin (fun b : Fin m => decide (a.val < b.val ∧ f b < f a))).isSome) with
  | none => rw [hm1] at hsome; exact Option.noConfusion hsome
  | some a₀ =>
    rw [hm1] at hsome
    dsimp only at hsome
    cases hm2 : findMinFin (fun b : Fin m => decide (a₀.val < b.val ∧ f b < f a₀)) with
    | none => rw [hm2] at hsome; exact Option.noConfusion hsome
    | some b₀ =>
      rw [hm2] at hsome
      injection hsome with hp
      subst hp
      obtain ⟨hb_ok, _⟩ := findMinFin_some hm2
      exact of_decide_eq_true hb_ok

/-- Doubly lexical matrix potential `Φ(A) = ∑_{i = 0}^{nR - 1} 2^i · vecBinVal (A i)`. -/
def dloPotential {nR nC : Nat} (A : Fin nR → Fin nC → Bool) : Nat :=
  weightedSum (fun i : Fin nR => vecBinVal (A i))

/-- Symmetry of `dloPotential`: `Φ(A) = Φ(Aᵀ)` because both equal `∑_{i, j} [A i j] · 2^{i + j}`. -/
theorem dloPotential_transpose :
    ∀ {nR nC : Nat} (A : Fin nR → Fin nC → Bool),
      dloPotential A = dloPotential (transposeMatrix A)
  | nR, 0, A => by
    dsimp only [dloPotential]
    have h1 : (fun i : Fin nR => vecBinVal (A i)) = (fun _ => 0) := rfl
    rw [h1, weightedSum_zero]
    rfl
  | nR, nC + 1, A => by
    let A' : Fin nR → Fin nC → Bool :=
      fun i j => A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let lastCol : Fin nR → Bool := fun i => A i ⟨nC, Nat.lt_succ_self nC⟩
    have hrow : ∀ i : Fin nR, vecBinVal (A i) =
        vecBinVal (A' i) + (if lastCol i then 2 ^ nC else 0) := fun _ => rfl
    have hcol_val : weightedSum (fun i : Fin nR => if lastCol i then 2 ^ nC else 0) =
        2 ^ nC * vecBinVal lastCol := by
      have hc : (fun i : Fin nR => if lastCol i then 2 ^ nC else 0) =
          (fun i : Fin nR => 2 ^ nC * (if lastCol i then 1 else 0)) := by
        funext i; cases lastCol i <;> simp
      rw [hc, weightedSum_mul_const, weightedSum_indicator]
    dsimp only [dloPotential]
    rw [weightedSum_congr hrow, weightedSum_add, hcol_val]
    have ih := dloPotential_transpose A'
    dsimp only [dloPotential] at ih
    rw [ih]
    rfl

theorem dloPotential_le {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    dloPotential A ≤ 2 ^ nR * 2 ^ nC :=
  weightedSum_bound _ (fun i => Nat.le_of_lt (vecBinVal_lt_two_pow (A i)))

/-- **Existence of Doubly Lexical Orderings (`exists_doublyLexical_perm`, Lubiw 1987)**:
Every finite binary matrix `A : Fin nR → Fin nC → Bool` admits row and column permutations
`π : FinPerm nR` and `σ : FinPerm nC` such that `permMatrix A π σ` is doubly lexically ordered. -/
theorem exists_doublyLexical_perm {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    ∃ (π : FinPerm nR) (σ : FinPerm nC), IsDoublyLexical (permMatrix A π σ) := by
  suffices hstep : ∀ (rem : Nat) (π : FinPerm nR) (σ : FinPerm nC),
      2 ^ nR * 2 ^ nC - dloPotential (permMatrix A π σ) ≤ rem →
      ∃ (π' : FinPerm nR) (σ' : FinPerm nC), IsDoublyLexical (permMatrix A π' σ') by
    exact hstep (2 ^ nR * 2 ^ nC - dloPotential (permMatrix A (FinPerm.refl nR) (FinPerm.refl nC)))
      (FinPerm.refl nR) (FinPerm.refl nC) (Nat.le_refl _)
  intro rem
  induction rem with
  | zero =>
    intro π σ hrem
    have hle := dloPotential_le (permMatrix A π σ)
    cases hrinv : findInversion (fun i : Fin nR => vecBinVal (permMatrix A π σ i)) with
    | some p =>
      obtain ⟨hi, hgt⟩ := findInversion_some hrinv
      let π' := (swapFin p.1 p.2).trans π
      have hlt : dloPotential (permMatrix A π σ) < dloPotential (permMatrix A π' σ) :=
        weightedSum_swap_lt (fun i : Fin nR => vecBinVal (permMatrix A π σ i)) p.1 p.2 hi hgt
      have hle' := dloPotential_le (permMatrix A π' σ)
      omega
    | none =>
      cases hcinv : findInversion (fun j : Fin nC => vecBinVal (fun i => permMatrix A π σ i j)) with
      | some q =>
        obtain ⟨hj, hgt⟩ := findInversion_some hcinv
        let σ' := (swapFin q.1 q.2).trans σ
        have hlt : dloPotential (transposeMatrix (permMatrix A π σ)) <
            dloPotential (transposeMatrix (permMatrix A π σ')) :=
          weightedSum_swap_lt
            (fun j : Fin nC => vecBinVal (fun i => permMatrix A π σ i j)) q.1 q.2 hj hgt
        rw [(dloPotential_transpose (permMatrix A π σ)).symm,
            (dloPotential_transpose (permMatrix A π σ')).symm] at hlt
        have hle' := dloPotential_le (permMatrix A π σ')
        omega
      | none =>
        exact ⟨π, σ, findInversion_none hrinv, findInversion_none hcinv⟩
  | succ rem ih =>
    intro π σ hrem
    cases hrinv : findInversion (fun i : Fin nR => vecBinVal (permMatrix A π σ i)) with
    | some p =>
      obtain ⟨hi, hgt⟩ := findInversion_some hrinv
      let π' := (swapFin p.1 p.2).trans π
      have hlt : dloPotential (permMatrix A π σ) < dloPotential (permMatrix A π' σ) :=
        weightedSum_swap_lt (fun i : Fin nR => vecBinVal (permMatrix A π σ i)) p.1 p.2 hi hgt
      have hle' := dloPotential_le (permMatrix A π' σ)
      exact ih π' σ (by omega)
    | none =>
      cases hcinv : findInversion (fun j : Fin nC => vecBinVal (fun i => permMatrix A π σ i j)) with
      | some q =>
        obtain ⟨hj, hgt⟩ := findInversion_some hcinv
        let σ' := (swapFin q.1 q.2).trans σ
        have hlt : dloPotential (transposeMatrix (permMatrix A π σ)) <
            dloPotential (transposeMatrix (permMatrix A π σ')) :=
          weightedSum_swap_lt
            (fun j : Fin nC => vecBinVal (fun i => permMatrix A π σ i j)) q.1 q.2 hj hgt
        rw [(dloPotential_transpose (permMatrix A π σ)).symm,
            (dloPotential_transpose (permMatrix A π σ')).symm] at hlt
        have hle' := dloPotential_le (permMatrix A π σ')
        exact ih π σ' (by omega)
      | none =>
        exact ⟨π, σ, findInversion_none hrinv, findInversion_none hcinv⟩

/-- Zigzag row permutation turning a closed Lubiw staircase of order `k ≥ 3` into a standard
    Hamiltonian `BipartiteHole` cycle. -/
def lubiwIdxR (k i : Nat) : Nat :=
  if i = 0 then 0 else if 2 * i - 1 < k then 2 * i - 1 else 2 * (k - i)

/-- Zigzag column permutation turning a closed Lubiw staircase of order `k ≥ 3` into a standard
    Hamiltonian `BipartiteHole` cycle. -/
def lubiwIdxC (k j : Nat) : Nat :=
  if 2 * j < k then 2 * j else 2 * (k - j) - 1

private theorem lubiwIdxR_lt {k i : Nat} (_hk : 3 ≤ k) (hi : i < k) : lubiwIdxR k i < k := by
  dsimp only [lubiwIdxR]
  repeat' (first | omega | split)

private theorem lubiwIdxC_lt {k j : Nat} (_hk : 3 ≤ k) (hj : j < k) : lubiwIdxC k j < k := by
  dsimp only [lubiwIdxC]
  repeat' (first | omega | split)

private theorem lubiwIdxR_inj {k i₁ i₂ : Nat} (_hk : 3 ≤ k) (h1 : i₁ < k) (h2 : i₂ < k)
    (heq : lubiwIdxR k i₁ = lubiwIdxR k i₂) : i₁ = i₂ := by
  dsimp only [lubiwIdxR] at heq
  repeat' (first | omega | split at heq)

private theorem lubiwIdxC_inj {k j₁ j₂ : Nat} (_hk : 3 ≤ k) (h1 : j₁ < k) (h2 : j₂ < k)
    (heq : lubiwIdxC k j₁ = lubiwIdxC k j₂) : j₁ = j₂ := by
  dsimp only [lubiwIdxC] at heq
  repeat' (first | omega | split at heq)

private theorem lubiwStaircase_cycle_iff {k i j : Nat} (hk : 3 ≤ k) (hi : i < k) (hj : j < k) :
    ((lubiwIdxR k i = 0 ∧ lubiwIdxC k j = 0) ∨
     (lubiwIdxR k i = k - 1 ∧ lubiwIdxC k j = k - 1) ∨
     lubiwIdxR k i + 1 = lubiwIdxC k j ∨
     lubiwIdxC k j + 1 = lubiwIdxR k i) ↔
    (i = j ∨ i = cycNext k j) := by
  dsimp only [lubiwIdxR, lubiwIdxC, cycNext]
  repeat' (first | omega | split)

/-- Partial Lubiw staircase of order `L ≥ 2` in a doubly lexically ordered matrix `B`:
strictly increasing row/column indices `r : Fin L → Fin nR` and `c : Fin L → Fin nC` matching
the staircase pattern at all pairs `(a, b) ≠ (L - 1, L - 1)` together with rightmost/bottommost
tail-equality invariants. -/
private structure LubiwStaircase {nR nC : Nat} (B : Fin nR → Fin nC → Bool) (L : Nat) where
  hL : 2 ≤ L
  r : Fin L → Fin nR
  c : Fin L → Fin nC
  r_mono : ∀ a₁ a₂ : Fin L, a₁.val < a₂.val → (r a₁).val < (r a₂).val
  c_mono : ∀ b₁ b₂ : Fin L, b₁.val < b₂.val → (c b₁).val < (c b₂).val
  entry : ∀ a b : Fin L, ¬(a.val = L - 1 ∧ b.val = L - 1) →
    (B (r a) (c b) = true ↔ (a.val = 0 ∧ b.val = 0) ∨ a.val + 1 = b.val ∨ b.val + 1 = a.val)
  row_tail : ∀ (a : Nat) (ha : a + 2 < L) (j : Fin nC),
    (c ⟨a + 2, ha⟩).val < j.val →
    B (r ⟨a, by omega⟩) j = B (r ⟨a + 1, by omega⟩) j
  col_tail : ∀ (b : Nat) (hb : b + 2 < L) (i : Fin nR),
    (r ⟨b + 2, hb⟩).val < i.val →
    B i (c ⟨b, by omega⟩) = B i (c ⟨b + 1, by omega⟩)

private theorem lubiwStaircase_row_index_ge {nR nC L : Nat} {B : Fin nR → Fin nC → Bool}
    (S : LubiwStaircase B L) : ∀ a : Fin L, a.val ≤ (S.r a).val := by
  intro ⟨av, hal⟩
  induction av with
  | zero => dsimp only; omega
  | succ av ih =>
    have hprev := ih (by omega)
    have hlt := S.r_mono ⟨av, by omega⟩ ⟨av + 1, hal⟩ (by dsimp only; omega)
    dsimp only at hprev ⊢
    omega

/-- If the bottom-right corner `B (r_{L-1}) (c_{L-1})` of a `LubiwStaircase` is `false`,
doubly lexical monotonicity extends the staircase from order `L` to order `L + 1`. -/
private theorem lubiwStaircase_step {nR nC L : Nat} {B : Fin nR → Fin nC → Bool}
    (hdlo : IsDoublyLexical B) (S : LubiwStaircase B L)
    (hcorner : B (S.r ⟨L - 1, by have := S.hL; omega⟩)
                 (S.c ⟨L - 1, by have := S.hL; omega⟩) = false) :
    Nonempty (LubiwStaircase B (L + 1)) := by
  have hL := S.hL
  let iPrev : Fin L := ⟨L - 2, by omega⟩
  let iLast : Fin L := ⟨L - 1, by omega⟩
  have hrow_prev_true : B (S.r iPrev) (S.c iLast) = true := by
    refine (S.entry iPrev iLast (by dsimp only [iPrev, iLast]; omega)).mpr ?_
    right; left; dsimp only [iPrev, iLast]; omega
  have hcol_prev_true : B (S.r iLast) (S.c iPrev) = true := by
    refine (S.entry iLast iPrev (by dsimp only [iPrev, iLast]; omega)).mpr ?_
    right; right; dsimp only [iPrev, iLast]; omega
  have hr_lt : (S.r iPrev).val < (S.r iLast).val :=
    S.r_mono iPrev iLast (by dsimp only [iPrev, iLast]; omega)
  obtain ⟨cNext, hcNext_gt, hprev_cNext, hlast_cNext, hrow_tail_new⟩ :=
    vecBinVal_rightmost_diff (hdlo.1 _ _ hr_lt) (S.c iLast) hrow_prev_true hcorner
  have hc_lt : (S.c iPrev).val < (S.c iLast).val :=
    S.c_mono iPrev iLast (by dsimp only [iPrev, iLast]; omega)
  obtain ⟨rNext, hrNext_gt, hrNext_prev, hrNext_last, hcol_tail_new⟩ :=
    vecBinVal_rightmost_diff (hdlo.2 _ _ hc_lt) (S.r iLast) hcol_prev_true hcorner
  have hzero_above : ∀ (d : Nat) (hd : d ≤ L - 2),
      B (S.r ⟨(L - 2) - d, by omega⟩) cNext = false := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨(L - 2) - 0, by omega⟩ : Fin L) = iPrev := Fin.ext (by dsimp only [iPrev]; omega)
      rw [heq]; exact hprev_cNext
    | succ d ih =>
      intro hd
      let idx := (L - 2) - (d + 1)
      have hidx_succ : idx + 1 = (L - 2) - d := by dsimp only [idx]; omega
      have hidx2 : idx + 2 < L := by dsimp only [idx]; omega
      have hc_le : (S.c ⟨idx + 2, hidx2⟩).val ≤ (S.c iLast).val := by
        by_cases heq : idx + 2 = L - 1
        · have hf : (⟨idx + 2, hidx2⟩ : Fin L) = iLast := Fin.ext heq
          rw [hf]; exact Nat.le_refl _
        · exact Nat.le_of_lt (S.c_mono ⟨idx + 2, hidx2⟩ iLast (by dsimp only [iLast]; omega))
      have htail_eq := S.row_tail idx hidx2 cNext (by omega)
      have hprev_d := ih (by omega)
      have hf : (⟨idx + 1, by omega⟩ : Fin L) = ⟨(L - 2) - d, by omega⟩ := Fin.ext hidx_succ
      rw [hf] at htail_eq
      rw [htail_eq]
      exact hprev_d
  have hzero_left : ∀ (d : Nat) (hd : d ≤ L - 2),
      B rNext (S.c ⟨(L - 2) - d, by omega⟩) = false := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨(L - 2) - 0, by omega⟩ : Fin L) = iPrev := Fin.ext (by dsimp only [iPrev]; omega)
      rw [heq]; exact hrNext_prev
    | succ d ih =>
      intro hd
      let idx := (L - 2) - (d + 1)
      have hidx_succ : idx + 1 = (L - 2) - d := by dsimp only [idx]; omega
      have hidx2 : idx + 2 < L := by dsimp only [idx]; omega
      have hr_le : (S.r ⟨idx + 2, hidx2⟩).val ≤ (S.r iLast).val := by
        by_cases heq : idx + 2 = L - 1
        · have hf : (⟨idx + 2, hidx2⟩ : Fin L) = iLast := Fin.ext heq
          rw [hf]; exact Nat.le_refl _
        · exact Nat.le_of_lt (S.r_mono ⟨idx + 2, hidx2⟩ iLast (by dsimp only [iLast]; omega))
      have htail_eq := S.col_tail idx hidx2 rNext (by omega)
      have hprev_d := ih (by omega)
      have hf : (⟨idx + 1, by omega⟩ : Fin L) = ⟨(L - 2) - d, by omega⟩ := Fin.ext hidx_succ
      rw [hf] at htail_eq
      rw [htail_eq]
      exact hprev_d
  let r' : Fin (L + 1) → Fin nR := fun a =>
    if ha : a.val < L then S.r ⟨a.val, ha⟩ else rNext
  let c' : Fin (L + 1) → Fin nC := fun b =>
    if hb : b.val < L then S.c ⟨b.val, hb⟩ else cNext
  refine ⟨{
    hL := by omega
    r := r'
    c := c'
    r_mono := ?_
    c_mono := ?_
    entry := ?_
    row_tail := ?_
    col_tail := ?_
  }⟩
  · intro a₁ a₂ hlt
    have ha₂_bound := a₂.isLt
    dsimp only [r']
    by_cases h2 : a₂.val < L
    · rw [dif_pos (by omega), dif_pos h2]
      exact S.r_mono ⟨a₁.val, by omega⟩ ⟨a₂.val, h2⟩ hlt
    · rw [dif_pos (by omega), dif_neg h2]
      by_cases h1last : a₁.val = L - 1
      · have hf : (⟨a₁.val, by omega⟩ : Fin L) = iLast := Fin.ext h1last
        rw [hf]; exact hrNext_gt
      · exact Nat.lt_trans (S.r_mono ⟨a₁.val, by omega⟩ iLast (by dsimp only [iLast]; omega)) hrNext_gt
  · intro b₁ b₂ hlt
    have hb₂_bound := b₂.isLt
    dsimp only [c']
    by_cases h2 : b₂.val < L
    · rw [dif_pos (by omega), dif_pos h2]
      exact S.c_mono ⟨b₁.val, by omega⟩ ⟨b₂.val, h2⟩ hlt
    · rw [dif_pos (by omega), dif_neg h2]
      by_cases h1last : b₁.val = L - 1
      · have hf : (⟨b₁.val, by omega⟩ : Fin L) = iLast := Fin.ext h1last
        rw [hf]; exact hcNext_gt
      · exact Nat.lt_trans (S.c_mono ⟨b₁.val, by omega⟩ iLast (by dsimp only [iLast]; omega)) hcNext_gt
  · intro a b hnot_corner
    have ha_bound := a.isLt
    have hb_bound := b.isLt
    dsimp only [r', c']
    by_cases ha : a.val < L
    · by_cases hb : b.val < L
      · rw [dif_pos ha, dif_pos hb]
        by_cases hprev_corner : a.val = L - 1 ∧ b.val = L - 1
        · have hfa : (⟨a.val, ha⟩ : Fin L) = iLast := Fin.ext hprev_corner.1
          have hfb : (⟨b.val, hb⟩ : Fin L) = iLast := Fin.ext hprev_corner.2
          rw [hfa, hfb, hcorner]
          constructor
          · intro h; exact Bool.noConfusion h
          · intro hor; omega
        · exact S.entry ⟨a.val, ha⟩ ⟨b.val, hb⟩ hprev_corner
      · have hbL : b.val = L := by omega
        rw [dif_pos ha, dif_neg hb]
        by_cases ha_last : a.val = L - 1
        · have hfa : (⟨a.val, ha⟩ : Fin L) = iLast := Fin.ext ha_last
          rw [hfa, hlast_cNext]
          exact ⟨fun _ => Or.inr (Or.inl (by omega)), fun _ => rfl⟩
        · have ha_le : a.val ≤ L - 2 := by omega
          have hz := hzero_above ((L - 2) - a.val) (by omega)
          have hfa : (⟨(L - 2) - ((L - 2) - a.val), by omega⟩ : Fin L) = ⟨a.val, ha⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfa] at hz
          rw [hz]
          exact ⟨fun h => Bool.noConfusion h, fun hor => by omega⟩
    · have haL : a.val = L := by omega
      have hb : b.val < L := by omega
      rw [dif_neg ha, dif_pos hb]
      by_cases hb_last : b.val = L - 1
      · have hfb : (⟨b.val, hb⟩ : Fin L) = iLast := Fin.ext hb_last
        rw [hfb, hrNext_last]
        exact ⟨fun _ => Or.inr (Or.inr (by omega)), fun _ => rfl⟩
      · have hb_le : b.val ≤ L - 2 := by omega
        have hz := hzero_left ((L - 2) - b.val) (by omega)
        have hfb : (⟨(L - 2) - ((L - 2) - b.val), by omega⟩ : Fin L) = ⟨b.val, hb⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfb] at hz
        rw [hz]
        exact ⟨fun h => Bool.noConfusion h, fun hor => by omega⟩
  · intro a ha j hj
    dsimp only [r', c'] at hj ⊢
    by_cases ha2 : a + 2 < L
    · rw [dif_pos ha2] at hj
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact S.row_tail a ha2 j hj
    · have ha_eq : a = L - 2 := by omega
      rw [dif_neg ha2] at hj
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hfa : (⟨a, by omega⟩ : Fin L) = iPrev := Fin.ext ha_eq
      have hfa1 : (⟨a + 1, by omega⟩ : Fin L) = iLast := Fin.ext (by dsimp only [iLast]; omega)
      rw [hfa, hfa1]
      exact hrow_tail_new j hj
  · intro b hb i hi
    dsimp only [r', c'] at hi ⊢
    by_cases hb2 : b + 2 < L
    · rw [dif_pos hb2] at hi
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact S.col_tail b hb2 i hi
    · have hb_eq : b = L - 2 := by omega
      rw [dif_neg hb2] at hi
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hfb : (⟨b, by omega⟩ : Fin L) = iPrev := Fin.ext hb_eq
      have hfb1 : (⟨b + 1, by omega⟩ : Fin L) = iLast := Fin.ext (by dsimp only [iLast]; omega)
      rw [hfb, hfb1]
      exact hcol_tail_new i hi

private theorem lubiwClosedStaircase_bipartiteHole {nR nC L : Nat} {B : Fin nR → Fin nC → Bool}
    (hL3 : 3 ≤ L) (S : LubiwStaircase B L)
    (hcorner : B (S.r ⟨L - 1, by omega⟩) (S.c ⟨L - 1, by omega⟩) = true) :
    ∃ (rHole : Nat → Fin nR) (cHole : Nat → Fin nC), BipartiteHole B L rHole cHole := by
  let rHole : Nat → Fin nR := fun i =>
    if hi : i < L then S.r ⟨lubiwIdxR L i, lubiwIdxR_lt hL3 hi⟩ else S.r ⟨0, by omega⟩
  let cHole : Nat → Fin nC := fun j =>
    if hj : j < L then S.c ⟨lubiwIdxC L j, lubiwIdxC_lt hL3 hj⟩ else S.c ⟨0, by omega⟩
  refine ⟨rHole, cHole, ?_, ?_⟩
  · intro i j hij hjL
    have hiL : i < L := Nat.lt_trans hij hjL
    dsimp only [rHole, cHole]
    rw [dif_pos hiL, dif_pos hjL, dif_pos hiL, dif_pos hjL]
    refine ⟨fun hr_eq => ?_, fun hc_eq => ?_⟩
    · have hidx_ne : lubiwIdxR L i ≠ lubiwIdxR L j :=
        fun h => Nat.ne_of_lt hij (lubiwIdxR_inj hL3 hiL hjL h)
      rcases Nat.lt_or_gt_of_ne hidx_ne with hlt_r | hgt_r
      · exact Nat.ne_of_lt (S.r_mono _ _ hlt_r) (congrArg Fin.val hr_eq)
      · exact Nat.ne_of_gt (S.r_mono _ _ hgt_r) (congrArg Fin.val hr_eq)
    · have hidx_ne : lubiwIdxC L i ≠ lubiwIdxC L j :=
        fun h => Nat.ne_of_lt hij (lubiwIdxC_inj hL3 hiL hjL h)
      rcases Nat.lt_or_gt_of_ne hidx_ne with hlt_c | hgt_c
      · exact Nat.ne_of_lt (S.c_mono _ _ hlt_c) (congrArg Fin.val hc_eq)
      · exact Nat.ne_of_gt (S.c_mono _ _ hgt_c) (congrArg Fin.val hc_eq)
  · intro i j hiL hjL
    dsimp only [rHole, cHole]
    rw [dif_pos hiL, dif_pos hjL]
    let ai : Fin L := ⟨lubiwIdxR L i, lubiwIdxR_lt hL3 hiL⟩
    let bj : Fin L := ⟨lubiwIdxC L j, lubiwIdxC_lt hL3 hjL⟩
    have hentry_full : B (S.r ai) (S.c bj) = true ↔
        ((ai.val = 0 ∧ bj.val = 0) ∨ (ai.val = L - 1 ∧ bj.val = L - 1) ∨
         ai.val + 1 = bj.val ∨ bj.val + 1 = ai.val) := by
      by_cases hbot : ai.val = L - 1 ∧ bj.val = L - 1
      · have hfa : ai = ⟨L - 1, by omega⟩ := Fin.ext hbot.1
        have hfb : bj = ⟨L - 1, by omega⟩ := Fin.ext hbot.2
        rw [hfa, hfb, hcorner]
        exact ⟨fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ => rfl⟩
      · rw [S.entry ai bj hbot]
        exact ⟨fun h => by
            rcases h with h0 | h1 | h2
            · exact .inl h0
            · exact .inr (.inr (.inl h1))
            · exact .inr (.inr (.inr h2)),
          fun h => by
            rcases h with h0 | hbot' | h1 | h2
            · exact .inl h0
            · exact absurd hbot' hbot
            · exact .inr (.inl h1)
            · exact .inr (.inr h2)⟩
    rw [hentry_full]
    exact lubiwStaircase_cycle_iff hL3 hiL hjL

/-- **Lubiw's Doubly Lexical Theorem (`doublyLexical_chordalBipartite_isGammaFree`, 1987)**:
Every doubly lexically ordered chordal-bipartite matrix `B : Fin nR → Fin nC → Bool` is `Γ`-free
under the standard index order `(Fin.val, Fin.val)`. -/
theorem doublyLexical_chordalBipartite_isGammaFree {nR nC : Nat}
    {B : Fin nR → Fin nC → Bool} (hdlo : IsDoublyLexical B) (hcb : ChordalBipartite B) :
    IsGammaFree B Fin.val Fin.val := by
  refine ⟨fun _ _ h => Fin.ext h, fun _ _ h => Fin.ext h, ?_⟩
  intro r₀ r₁ c₀ c₁ hr hc h00 h01 h10
  cases h11 : B r₁ c₁ with
  | true => rfl
  | false =>
    exfalso
    let S₂ : LubiwStaircase B 2 := {
      hL := Nat.le_refl 2
      r := fun a => if a.val = 0 then r₀ else r₁
      c := fun b => if b.val = 0 then c₀ else c₁
      r_mono := fun a₁ a₂ hlt => by
        have := a₁.isLt; have := a₂.isLt
        have ha₁ : a₁.val = 0 := by omega
        have ha₂ : a₂.val = 1 := by omega
        simp [ha₁, ha₂, hr]
      c_mono := fun b₁ b₂ hlt => by
        have := b₁.isLt; have := b₂.isLt
        have hb₁ : b₁.val = 0 := by omega
        have hb₂ : b₂.val = 1 := by omega
        simp [hb₁, hb₂, hc]
      entry := fun a b _ => by
        have := a.isLt; have := b.isLt
        rcases (by omega : (a.val = 0 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 1) ∨
            (a.val = 1 ∧ b.val = 0)) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp [ha, hb, h00]
        · simp [ha, hb, h01]
        · simp [ha, hb, h10]
      row_tail := fun _ ha _ _ => by omega
      col_tail := fun _ hb _ _ => by omega
    }
    obtain ⟨S₃⟩ := lubiwStaircase_step hdlo S₂ (by simp [S₂, h11])
    suffices hreach : ∀ (fuel L : Nat) (hL3 : 3 ≤ L) (S : LubiwStaircase B L),
        nR - L ≤ fuel → False by
      exact hreach (nR - 3) 3 (Nat.le_refl 3) S₃ (Nat.le_refl _)
    intro fuel
    induction fuel with
    | zero =>
      intro L hL3 S hfuel
      cases hcorner : B (S.r ⟨L - 1, by omega⟩) (S.c ⟨L - 1, by omega⟩) with
      | false =>
        obtain ⟨S'⟩ := lubiwStaircase_step hdlo S hcorner
        have hge' := lubiwStaircase_row_index_ge S' ⟨L, by omega⟩
        have hlt' := (S'.r ⟨L, by omega⟩).isLt
        dsimp only at hge'
        omega
      | true =>
        obtain ⟨rHole, cHole, hhole⟩ := lubiwClosedStaircase_bipartiteHole hL3 S hcorner
        exact hcb L rHole cHole hL3 hhole
    | succ fuel ih =>
      intro L hL3 S hfuel
      cases hcorner : B (S.r ⟨L - 1, by omega⟩) (S.c ⟨L - 1, by omega⟩) with
      | false =>
        obtain ⟨S'⟩ := lubiwStaircase_step hdlo S hcorner
        have hge' := lubiwStaircase_row_index_ge S' ⟨L, by omega⟩
        have hlt' := (S'.r ⟨L, by omega⟩).isLt
        dsimp only at hge'
        exact ih (L + 1) (by omega) S' (by omega)
      | true =>
        obtain ⟨rHole, cHole, hhole⟩ := lubiwClosedStaircase_bipartiteHole hL3 S hcorner
        exact hcb L rHole cHole hL3 hhole

/-- Chordal bipartiteness is invariant under arbitrary row and column permutations. -/
theorem chordalBipartite_permMatrix_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (π : FinPerm nR) (σ : FinPerm nC) :
    ChordalBipartite (permMatrix A π σ) ↔ ChordalBipartite A := by
  constructor
  · intro hperm k r c hk hhole
    refine hperm k (fun i => π.invFun (r i)) (fun j => σ.invFun (c j)) hk ⟨?_, ?_⟩
    · intro i j hij hjk
      obtain ⟨hr_ne, hc_ne⟩ := hhole.1 i j hij hjk
      refine ⟨fun heq => hr_ne ?_, fun heq => hc_ne ?_⟩
      · dsimp only at heq
        rw [← π.right_inv (r i), ← π.right_inv (r j), heq]
      · dsimp only at heq
        rw [← σ.right_inv (c i), ← σ.right_inv (c j), heq]
    · intro i j hik hjk
      dsimp only [permMatrix]
      rw [π.right_inv, σ.right_inv]
      exact hhole.2 i j hik hjk
  · intro hcb k r c hk hhole
    refine hcb k (fun i => π.toFun (r i)) (fun j => σ.toFun (c j)) hk ⟨?_, ?_⟩
    · intro i j hij hjk
      obtain ⟨hr_ne, hc_ne⟩ := hhole.1 i j hij hjk
      refine ⟨fun heq => hr_ne ?_, fun heq => hc_ne ?_⟩
      · dsimp only at heq
        rw [← π.left_inv (r i), ← π.left_inv (r j), heq]
      · dsimp only at heq
        rw [← σ.left_inv (c i), ← σ.left_inv (c j), heq]
    · intro i j hik hjk
      exact hhole.2 i j hik hjk

/-- **Fundamental Totally-Balanced / Chordal-Bipartite Equivalence
(`chordalBipartite_iff_exists_gammaFree`, Anstee–Farber 1984 / Hoffman–Kolen–Sakarovitch 1985 /
Lubiw 1987)**:
A finite binary matrix `A : Fin nR → Fin nC → Bool` is chordal bipartite (`β`-acyclic) if and only
if it admits row and column permutations `(π, σ)` making `permMatrix A π σ` `Γ`-free. -/
theorem chordalBipartite_iff_exists_gammaFree {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    ChordalBipartite A ↔
      ∃ (π : FinPerm nR) (σ : FinPerm nC),
        IsGammaFree (permMatrix A π σ) Fin.val Fin.val := by
  constructor
  · intro hcb
    obtain ⟨π, σ, hdlo⟩ := exists_doublyLexical_perm A
    have hcb_perm : ChordalBipartite (permMatrix A π σ) :=
      (chordalBipartite_permMatrix_iff A π σ).mpr hcb
    exact ⟨π, σ, doublyLexical_chordalBipartite_isGammaFree hdlo hcb_perm⟩
  · rintro ⟨π, σ, hgf⟩
    exact (chordalBipartite_permMatrix_iff A π σ).mp (chordalBipartite_of_gammaFree hgf)

/-! ## Section 2: Constructive Universal Bitree Convexity and Anstee–Farber Nest-Point Existence -/

private def ascDepthAux {n : Nat} (par : Fin n → Fin n) : Nat → Fin n → Nat
  | 0, _ => 0
  | fuel + 1, x => if x.val = n - 1 then 0 else ascDepthAux par fuel (par x) + 1

private theorem ascDepthAux_eq_of_ge {n : Nat} (hn : 1 ≤ n) (par : Fin n → Fin n)
    (hinc : ∀ x : Fin n, x.val < n - 1 → x.val < (par x).val) :
    ∀ (f₁ f₂ : Nat) (x : Fin n),
      (n - 1) - x.val ≤ f₁ → (n - 1) - x.val ≤ f₂ →
      ascDepthAux par f₁ x = ascDepthAux par f₂ x
  | 0, 0, _, _, _ => rfl
  | 0, f₂ + 1, x, hf1, _ => by
    have hx : x.val = n - 1 := by have := x.isLt; omega
    simp [ascDepthAux, hx]
  | f₁ + 1, 0, x, _, hf2 => by
    have hx : x.val = n - 1 := by have := x.isLt; omega
    simp [ascDepthAux, hx]
  | f₁ + 1, f₂ + 1, x, hf1, hf2 => by
    dsimp only [ascDepthAux]
    by_cases hx : x.val = n - 1
    · simp [hx]
    · have hlt : x.val < n - 1 := by have := x.isLt; omega
      have hp := hinc x hlt
      simp only [hx, ↓reduceIte]
      rw [ascDepthAux_eq_of_ge hn par hinc f₁ f₂ (par x) (by omega) (by omega)]

/-- Any strictly increasing parent map `j < par j` toward `n - 1` forms a `FinRootedTree n`. -/
def mkAscendingTree {n : Nat} (hn : 1 ≤ n) (par : Fin n → Fin n)
    (hroot_fix : par ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩)
    (hinc : ∀ x : Fin n, x.val < n - 1 → x.val < (par x).val) :
    NPCompleteness.FinRootedTree n where
  root := ⟨n - 1, by omega⟩
  parent := par
  depth x := ascDepthAux par n x
  depth_root := by
    cases n with
    | zero => omega
    | succ m => simp [ascDepthAux]
  parent_root := hroot_fix
  depth_parent x hx := by
    have hx_ne : x.val ≠ n - 1 := fun h => hx (Fin.ext h)
    have hlt : x.val < n - 1 := by have := x.isLt; omega
    have hp := hinc x hlt
    cases n with
    | zero => omega
    | succ m =>
      have hxm : x.val ≠ m := by omega
      have hstep_x : ascDepthAux par (m + 1) x = ascDepthAux par m (par x) + 1 := by
        dsimp only [ascDepthAux]
        simp [hxm]
      rw [hstep_x, ascDepthAux_eq_of_ge hn par hinc (m + 1) m (par x) (by omega) (by omega)]

/-- Transport a `FinRootedTree n` along a bijection `σ : FinPerm n` (`v` in original coords maps to
    `σ.invFun v` in tree coords). -/
def permRootedTree {n : Nat} (t : NPCompleteness.FinRootedTree n) (σ : FinPerm n) :
    NPCompleteness.FinRootedTree n where
  root := σ.toFun t.root
  parent x := σ.toFun (t.parent (σ.invFun x))
  depth x := t.depth (σ.invFun x)
  depth_root := by simp [σ.left_inv, t.depth_root]
  parent_root := by simp [σ.left_inv, t.parent_root]
  depth_parent x hx := by
    have hne : σ.invFun x ≠ t.root := fun h => hx (by rw [← σ.right_inv x, h])
    have hd := t.depth_parent (σ.invFun x) hne
    simp [σ.left_inv, hd]

private theorem iterParent_permRootedTree {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (σ : FinPerm n) :
    ∀ (k : Nat) (x : Fin n),
      NPCompleteness.iterParent (permRootedTree t σ) k x =
        σ.toFun (NPCompleteness.iterParent t k (σ.invFun x))
  | 0, x => (σ.right_inv x).symm
  | k + 1, x => by
    change NPCompleteness.iterParent (permRootedTree t σ) k (σ.toFun (t.parent (σ.invFun x))) =
      σ.toFun (NPCompleteness.iterParent t k (t.parent (σ.invFun x)))
    rw [iterParent_permRootedTree t σ k]
    simp [σ.left_inv]

theorem isTreeConvexSet_permRootedTree {n : Nat} (t : NPCompleteness.FinRootedTree n)
    (σ : FinPerm n) (S : Fin n → Bool) :
    IsTreeConvexSet t (fun j => S (σ.toFun j)) →
      IsTreeConvexSet (permRootedTree t σ) S := by
  rintro (hempty | ⟨a, ha_mem, ha_anc, ha_conv⟩)
  · left
    intro v
    have h := hempty (σ.invFun v)
    dsimp only at h
    rwa [σ.right_inv] at h
  · right
    refine ⟨σ.toFun a, ha_mem, ?_, ?_⟩
    · intro x hx
      have hanc : NPCompleteness.anc t a (σ.invFun x) :=
        ha_anc (by dsimp only; rwa [σ.right_inv])
      refine ⟨?_, ?_⟩
      · change t.depth (σ.invFun (σ.toFun a)) ≤ t.depth (σ.invFun x)
        rw [σ.left_inv]; exact hanc.1
      · change NPCompleteness.iterParent (permRootedTree t σ)
            (t.depth (σ.invFun x) - t.depth (σ.invFun (σ.toFun a))) x = σ.toFun a
        rw [σ.left_inv, iterParent_permRootedTree, hanc.2]
    · intro x y hx _hy hyx
      have hanc_yx : NPCompleteness.anc t (σ.invFun y) (σ.invFun x) := by
        refine ⟨hyx.1, ?_⟩
        have hit : NPCompleteness.iterParent (permRootedTree t σ)
            (t.depth (σ.invFun x) - t.depth (σ.invFun y)) x = y := hyx.2
        rw [iterParent_permRootedTree] at hit
        have hinj := congrArg σ.invFun hit
        rwa [σ.left_inv] at hinj
      have hanc_ay : NPCompleteness.anc t a (σ.invFun y) := by
        refine ⟨by
          have h1 : t.depth (σ.invFun (σ.toFun a)) ≤ t.depth (σ.invFun y) := _hy.1
          rwa [σ.left_inv] at h1, ?_⟩
        have hit : NPCompleteness.iterParent (permRootedTree t σ)
            (t.depth (σ.invFun y) - t.depth (σ.invFun (σ.toFun a))) y = σ.toFun a := _hy.2
        rw [σ.left_inv, iterParent_permRootedTree] at hit
        have hinj := congrArg σ.invFun hit
        rwa [σ.left_inv, σ.left_inv] at hinj
      have hmem := ha_conv (by dsimp only; rwa [σ.right_inv]) hanc_ay hanc_yx
      dsimp only at hmem
      rwa [σ.right_inv] at hmem

/-- In any ascending rooted tree (`x < parent x` below `n - 1`), any nonempty subset `S` having a
maximum element `jMax` and closed under `t.parent` for `v < jMax` is a rooted subtree (`IsTreeConvexSet`). -/
private theorem isTreeConvexSet_of_max_parentClosed {n : Nat} (hn : 1 ≤ n)
    (par : Fin n → Fin n)
    (hroot_fix : par ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩)
    (hinc : ∀ x : Fin n, x.val < n - 1 → x.val < (par x).val)
    (S : Fin n → Bool) (jMax : Fin n)
    (hjMax : S jMax = true)
    (hub : ∀ v : Fin n, S v = true → v.val ≤ jMax.val)
    (hpar : ∀ v : Fin n, S v = true → v.val < jMax.val → S (par v) = true) :
    IsTreeConvexSet (mkAscendingTree hn par hroot_fix hinc) S := by
  let t := mkAscendingTree hn par hroot_fix hinc
  change IsTreeConvexSet t S
  have hreach : ∀ (rem : Nat) (v : Fin n), jMax.val - v.val ≤ rem → S v = true →
      NPCompleteness.anc t jMax v ∧
      ∀ k : Nat, k ≤ t.depth v - t.depth jMax → S (NPCompleteness.iterParent t k v) = true := by
    intro rem
    induction rem with
    | zero =>
      intro v hrem hv
      have hv_le := hub v hv
      have hv_eq : v = jMax := Fin.ext (by omega)
      subst hv_eq
      refine ⟨NPCompleteness.anc_refl t v, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; exact hv
    | succ rem ih =>
      intro v hrem hv
      have hv_le := hub v hv
      by_cases hv_eq : v.val = jMax.val
      · have hvf : v = jMax := Fin.ext hv_eq
        subst hvf
        refine ⟨NPCompleteness.anc_refl t v, ?_⟩
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; exact hv
      · have hv_lt : v.val < jMax.val := by omega
        have hv_lt_n : v.val < n - 1 := by have := jMax.isLt; omega
        have hp_mem : S (par v) = true := hpar v hv hv_lt
        have hp_gt : v.val < (par v).val := hinc v hv_lt_n
        obtain ⟨hanc_p, hpath_p⟩ := ih (par v) (by omega) hp_mem
        have hv_ne_root : v ≠ t.root := fun h => by
          have := congrArg Fin.val h; dsimp [t, mkAscendingTree] at this; omega
        have hdep_v : t.depth (par v) + 1 = t.depth v := t.depth_parent v hv_ne_root
        have hanc_p_le : t.depth jMax ≤ t.depth (par v) := hanc_p.1
        refine ⟨?_, ?_⟩
        · refine ⟨by omega, ?_⟩
          have hd_eq : t.depth v - t.depth jMax = (t.depth (par v) - t.depth jMax) + 1 := by omega
          rw [hd_eq]
          exact hanc_p.2
        · intro k hk
          cases k with
          | zero => exact hv
          | succ k' =>
            exact hpath_p k' (by omega)
  right
  refine ⟨jMax, hjMax, fun {v} hv => (hreach (jMax.val - v.val) v (Nat.le_refl _) hv).1, ?_⟩
  intro x y hx hy hyx
  obtain ⟨_, hpath_x⟩ := hreach (jMax.val - x.val) x (Nat.le_refl _) hx
  have hy1 : t.depth jMax ≤ t.depth y := hy.1
  rw [← hyx.2]
  exact hpath_x (t.depth x - t.depth y) (by omega)

/-- Constructive parent map on `Fin nC` (`nC ≥ 1`) for any `Γ`-free matrix `A`:
for `j < nC - 1`, pick the smallest row `i` containing `j` and some `k > j`, and let `parent j`
be the smallest such `k > j` in row `i` (defaulting to `nC - 1` if no such row exists). -/
def gammaColParent {nR nC : Nat} (hn : 1 ≤ nC) (A : Fin nR → Fin nC → Bool) (j : Fin nC) :
    Fin nC :=
  if j.val = nC - 1 then
    ⟨nC - 1, by omega⟩
  else
    let rowPred : Fin nR → Bool := fun i =>
      A i j && (findMinFin (fun k : Fin nC => decide (j.val < k.val) && A i k)).isSome
    match findMinFin rowPred with
    | none => ⟨nC - 1, by omega⟩
    | some iMin =>
      match findMinFin (fun k : Fin nC => decide (j.val < k.val) && A iMin k) with
      | none => ⟨nC - 1, by omega⟩
      | some kMin => kMin

private theorem gammaColParent_root {nR nC : Nat} (hn : 1 ≤ nC) (A : Fin nR → Fin nC → Bool) :
    gammaColParent hn A ⟨nC - 1, by omega⟩ = ⟨nC - 1, by omega⟩ := by
  simp [gammaColParent]

private theorem gammaColParent_inc {nR nC : Nat} (hn : 1 ≤ nC) (A : Fin nR → Fin nC → Bool)
    (j : Fin nC) (hj : j.val < nC - 1) : j.val < (gammaColParent hn A j).val := by
  have hj_ne : j.val ≠ nC - 1 := by omega
  dsimp only [gammaColParent]
  simp only [hj_ne, ↓reduceIte]
  cases hm1 : findMinFin (fun i : Fin nR =>
      A i j && (findMinFin (fun k : Fin nC => decide (j.val < k.val) && A i k)).isSome) with
  | none => dsimp only; omega
  | some iMin =>
    dsimp only
    cases hm2 : findMinFin (fun k : Fin nC => decide (j.val < k.val) && A iMin k) with
    | none => dsimp only; omega
    | some kMin =>
      dsimp only
      obtain ⟨hk_ok, _⟩ := findMinFin_some hm2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_ok
      exact hk_ok.1

/-- Canonical ascending column tree `gammaColTree hn A` witnessing row-tree-convexity of any
    `Γ`-free matrix `A` (`1 ≤ nC`). -/
def gammaColTree {nR nC : Nat} (hn : 1 ≤ nC) (A : Fin nR → Fin nC → Bool) :
    NPCompleteness.FinRootedTree nC :=
  mkAscendingTree hn (gammaColParent hn A) (gammaColParent_root hn A) (gammaColParent_inc hn A)

/-- **Constructive Row-Tree-Convexity of `Γ`-Free Matrices (`gammaFree_isRowTreeConvex`)**:
Every `Γ`-free matrix `A : Fin nR → Fin nC → Bool` (`1 ≤ nC`) is row-tree-convex on the explicit
ascending tree `gammaColTree hn A`. -/
theorem gammaFree_isRowTreeConvex {nR nC : Nat} (hn : 1 ≤ nC)
    {A : Fin nR → Fin nC → Bool} (hgf : IsGammaFree A Fin.val Fin.val) :
    IsRowTreeConvex A (gammaColTree hn A) := by
  intro r
  cases hmax : findMaxFin (A r) with
  | none =>
    left
    exact findMaxFin_none hmax
  | some jMax =>
    obtain ⟨hr_jMax, hjMax_ub⟩ := findMaxFin_some hmax
    refine isTreeConvexSet_of_max_parentClosed hn (gammaColParent hn A)
      (gammaColParent_root hn A) (gammaColParent_inc hn A) (A r) jMax hr_jMax hjMax_ub ?_
    intro j hr_j hj_lt
    have hj_ne : j.val ≠ nC - 1 := by have := jMax.isLt; omega
    -- Row `r` contains `j` and `jMax > j`, so `rowPred r = true`:
    let colPred (i : Fin nR) : Fin nC → Bool := fun k => decide (j.val < k.val) && A i k
    let rowPred : Fin nR → Bool := fun i => A i j && (findMinFin (colPred i)).isSome
    have hcol_r_some : (findMinFin (colPred r)).isSome = true := by
      cases hcr : findMinFin (colPred r) with
      | some _ => rfl
      | none =>
        have hfalse := findMinFin_none hcr jMax
        dsimp only [colPred] at hfalse
        simp [hj_lt, hr_jMax] at hfalse
    have hrow_r : rowPred r = true := by
      dsimp only [rowPred]
      rw [hr_j, hcol_r_some]; rfl
    dsimp only [gammaColParent]
    simp only [hj_ne, ↓reduceIte]
    cases hm1 : findMinFin rowPred with
    | none =>
      have := findMinFin_none hm1 r
      rw [hrow_r] at this; exact Bool.noConfusion this
    | some iMin =>
      dsimp only
      obtain ⟨hiMin_ok, hiMin_le⟩ := findMinFin_some hm1
      have hiMin_le_r : iMin.val ≤ r.val := hiMin_le r hrow_r
      have h_iMin_j : A iMin j = true := by
        dsimp only [rowPred] at hiMin_ok
        simp only [Bool.and_eq_true] at hiMin_ok
        exact hiMin_ok.1
      have h_iMin_some : (findMinFin (colPred iMin)).isSome = true := by
        dsimp only [rowPred] at hiMin_ok
        simp only [Bool.and_eq_true] at hiMin_ok
        exact hiMin_ok.2
      cases hm2 : findMinFin (colPred iMin) with
      | none =>
        change (findMinFin (colPred iMin)).isSome = true at h_iMin_some
        rw [hm2] at h_iMin_some; exact Bool.noConfusion h_iMin_some
      | some kMin =>
        dsimp only
        obtain ⟨hkMin_ok, _⟩ := findMinFin_some hm2
        dsimp only [colPred] at hkMin_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkMin_ok
        by_cases hir_eq : iMin.val = r.val
        · have hf : iMin = r := Fin.ext hir_eq
          rw [← hf]; exact hkMin_ok.2
        · -- `iMin < r` and `j < kMin`, with `A iMin j = 1`, `A iMin kMin = 1`, `A r j = 1`:
          -- `Γ`-freeness forces `A r kMin = true`!
          exact hgf.2.2 iMin r j kMin (by omega) hkMin_ok.1 h_iMin_j hkMin_ok.2 hr_j

/-- **Universal Bitree Convexity of Chordal-Bipartite Matrices (`chordalBipartite_exists_bitreeConvex`)**:
Every nonempty chordal-bipartite matrix `A : Fin nR → Fin nC → Bool` (`1 ≤ nR`, `1 ≤ nC`) is
simultaneously row-tree-convex on some column tree `tCol` and column-tree-convex on some row tree
`tRow` (`IsBitreeConvex A tCol tRow`)! -/
theorem chordalBipartite_exists_bitreeConvex {nR nC : Nat} (hm : 1 ≤ nR) (hn : 1 ≤ nC)
    {A : Fin nR → Fin nC → Bool} (hcb : ChordalBipartite A) :
    ∃ (tCol : NPCompleteness.FinRootedTree nC) (tRow : NPCompleteness.FinRootedTree nR),
      IsBitreeConvex A tCol tRow := by
  -- Column tree via `chordalBipartite_iff_exists_gammaFree` on `A`:
  obtain ⟨π₁, σ₁, hgf₁⟩ := (chordalBipartite_iff_exists_gammaFree A).mp hcb
  let tCol₀ := gammaColTree hn (permMatrix A π₁ σ₁)
  have hrow₀ : IsRowTreeConvex (permMatrix A π₁ σ₁) tCol₀ := gammaFree_isRowTreeConvex hn hgf₁
  let tCol := permRootedTree tCol₀ σ₁
  have hrow : IsRowTreeConvex A tCol := by
    intro r
    have h0 := hrow₀ (π₁.invFun r)
    have hcongr : (permMatrix A π₁ σ₁ (π₁.invFun r)) = (fun j => A r (σ₁.toFun j)) := by
      funext j; dsimp [permMatrix]; rw [π₁.right_inv]
    rw [hcongr] at h0
    exact isTreeConvexSet_permRootedTree tCol₀ σ₁ (A r) h0
  -- Row tree via `chordalBipartite_iff_exists_gammaFree` on `transposeMatrix A`:
  have hcbT : ChordalBipartite (PlanarIntervals.transposeMatrix A) :=
    (ThreeLeafTrees.chordalBipartite_transpose_iff A).mpr hcb
  obtain ⟨π₂, σ₂, hgf₂⟩ :=
    (chordalBipartite_iff_exists_gammaFree (PlanarIntervals.transposeMatrix A)).mp hcbT
  let tRow₀ := gammaColTree hm (permMatrix (PlanarIntervals.transposeMatrix A) π₂ σ₂)
  have hcol₀ : IsRowTreeConvex (permMatrix (PlanarIntervals.transposeMatrix A) π₂ σ₂) tRow₀ :=
    gammaFree_isRowTreeConvex hm hgf₂
  let tRow := permRootedTree tRow₀ σ₂
  have hcol : IsColTreeConvex A tRow := by
    intro c
    have h0 := hcol₀ (π₂.invFun c)
    have hcongr : (permMatrix (PlanarIntervals.transposeMatrix A) π₂ σ₂ (π₂.invFun c)) =
        (fun i => A (σ₂.toFun i) c) := by
      funext i; dsimp [permMatrix, PlanarIntervals.transposeMatrix]; rw [π₂.right_inv]
    rw [hcongr] at h0
    exact isTreeConvexSet_permRootedTree tRow₀ σ₂ (fun i => A i c) h0
  exact ⟨tCol, tRow, hrow, hcol⟩

/-- **First Column of Any `Γ`-Free Matrix Is a Nest Point (`gammaFree_zero_isColNestPoint`)**:
In any `Γ`-free matrix `B : Fin nR → Fin nC → Bool` (`1 ≤ nC`), the rows containing column `0`
have pairwise comparable supports (`BoolSub (B r₁) (B r₂) ∨ BoolSub (B r₂) (B r₁)`). -/
theorem gammaFree_zero_isColNestPoint {nR nC : Nat} (hn : 1 ≤ nC)
    {B : Fin nR → Fin nC → Bool} (hgf : IsGammaFree B Fin.val Fin.val) :
    IsColNestPoint B ⟨0, hn⟩ := by
  intro r₁ r₂ h10 h20
  cases hm : findMinFin (fun k : Fin nC => B r₁ k && !B r₂ k) with
  | none =>
    left
    intro k hk1
    have hfalse := findMinFin_none hm k
    rw [hk1] at hfalse
    cases hk2 : B r₂ k with
    | true => rfl
    | false => rw [hk2] at hfalse; exact Bool.noConfusion hfalse
  | some k =>
    obtain ⟨hk_ok, _⟩ := findMinFin_some hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk_ok
    obtain ⟨hk1, hk2⟩ := hk_ok
    right
    intro j hj2
    by_cases hj0 : j.val = 0
    · have hf : j = ⟨0, hn⟩ := Fin.ext hj0
      rw [hf]; exact h10
    · have hk_pos : 0 < k.val := by
        by_cases hk0 : k.val = 0
        · have hf : k = ⟨0, hn⟩ := Fin.ext hk0
          rw [hf, h20] at hk2; exact Bool.noConfusion hk2
        · omega
      have hr_ge : r₂.val ≤ r₁.val := by
        by_cases hlt : r₁.val < r₂.val
        · have := hgf.2.2 r₁ r₂ ⟨0, hn⟩ k hlt hk_pos h10 hk1 h20
          rw [this] at hk2; exact Bool.noConfusion hk2
        · omega
      by_cases hreq : r₂.val = r₁.val
      · have hf : r₁ = r₂ := Fin.ext hreq.symm
        rw [hf]; exact hj2
      · exact hgf.2.2 r₂ r₁ ⟨0, hn⟩ j (by omega)
          (show (⟨0, hn⟩ : Fin nC).val < j.val by dsimp; omega) h20 hj2 h10

/-- **Anstee–Farber Column Nest-Point Theorem (`chordalBipartite_exists_colNestPoint`)**:
Every chordal-bipartite matrix `A : Fin nR → Fin nC → Bool` with `1 ≤ nC` possesses a column
nest point `c₀ : Fin nC`. -/
theorem chordalBipartite_exists_colNestPoint {nR nC : Nat} (hn : 1 ≤ nC)
    {A : Fin nR → Fin nC → Bool} (hcb : ChordalBipartite A) :
    ∃ c₀ : Fin nC, IsColNestPoint A c₀ := by
  obtain ⟨π, σ, hgf⟩ := (chordalBipartite_iff_exists_gammaFree A).mp hcb
  have hnestB := gammaFree_zero_isColNestPoint hn hgf
  refine ⟨σ.toFun ⟨0, hn⟩, ?_⟩
  intro r₁ r₂ h1 h2
  have hcomp := hnestB (π.invFun r₁) (π.invFun r₂)
    (by dsimp [permMatrix]; rwa [π.right_inv])
    (by dsimp [permMatrix]; rwa [π.right_inv])
  rcases hcomp with hsub12 | hsub21
  · left
    intro j hj
    have h := hsub12 (σ.invFun j) (by dsimp [permMatrix]; rwa [π.right_inv, σ.right_inv])
    change A (π.toFun (π.invFun r₂)) (σ.toFun (σ.invFun j)) = true at h
    rwa [π.right_inv, σ.right_inv] at h
  · right
    intro j hj
    have h := hsub21 (σ.invFun j) (by dsimp [permMatrix]; rwa [π.right_inv, σ.right_inv])
    change A (π.toFun (π.invFun r₁)) (σ.toFun (σ.invFun j)) = true at h
    rwa [π.right_inv, σ.right_inv] at h

/-- Row nest point predicate: dual of `IsColNestPoint` on `transposeMatrix A`. -/
def IsRowNestPoint {nR nC : Nat} (A : Fin nR → Fin nC → Bool) (r₀ : Fin nR) : Prop :=
  IsColNestPoint (PlanarIntervals.transposeMatrix A) r₀

/-- **Anstee–Farber Row Nest-Point Theorem (`chordalBipartite_exists_rowNestPoint`)**:
Every chordal-bipartite matrix `A : Fin nR → Fin nC → Bool` with `1 ≤ nR` possesses a row
nest point `r₀ : Fin nR`. -/
theorem chordalBipartite_exists_rowNestPoint {nR nC : Nat} (hm : 1 ≤ nR)
    {A : Fin nR → Fin nC → Bool} (hcb : ChordalBipartite A) :
    ∃ r₀ : Fin nR, IsRowNestPoint A r₀ :=
  chordalBipartite_exists_colNestPoint hm
    ((ThreeLeafTrees.chordalBipartite_transpose_iff A).mpr hcb)

/-! ## Section 3: All-Width Star Leaf-Core Equivalence (`starRowConvex_bagWidth_iff_leafCore`) -/

/-- Permutation invariance of `MatrixBagWidthLe` at every width `w : Nat`. -/
theorem permMatrix_matrixBagWidthLe_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (π : FinPerm nR) (σ : FinPerm nC) (w : Nat) :
    MatrixBagWidthLe (permMatrix A π σ) w ↔ MatrixBagWidthLe A w := by
  constructor
  · intro hperm
    refine matrixProjection_matrixBagWidthLe π.invFun σ.invFun ?_ hperm
    intro i j
    dsimp only [permMatrix]
    rw [π.right_inv, σ.right_inv]
  · intro hA
    exact matrixProjection_matrixBagWidthLe π.toFun σ.toFun (fun _ _ => rfl) hA

/-- Permutation invariance of `MatrixChainBags`. -/
theorem permMatrix_matrixChainBags_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (π : FinPerm nR) (σ : FinPerm nC) :
    MatrixChainBags (permMatrix A π σ) ↔ MatrixChainBags A := by
  rw [← matrixBagWidthLe_one_iff, ← matrixBagWidthLe_one_iff]
  exact permMatrix_matrixBagWidthLe_iff A π σ 1

/-- Hub column index `0 : Fin (d + 1)` of `starTree d`. -/
def hubZero (d : Nat) : Fin (d + 1) :=
  ⟨0, Nat.zero_lt_succ d⟩

/-- All-`false` bottom vector on `Fin n`. -/
def botVec (n : Nat) : Fin n → Bool :=
  fun _ => false

/-- Singleton indicator vector of column `j : Fin n`. -/
def unitVec {n : Nat} (j : Fin n) : Fin n → Bool :=
  fun c => decide (c = j)

/-- Computable Boolean vector equality on `Fin n → Bool`. -/
def vecEqBool {n : Nat} (x y : Fin n → Bool) : Bool :=
  boolSubBool x y && boolSubBool y x

theorem vecEqBool_iff {n : Nat} (x y : Fin n → Bool) :
    vecEqBool x y = true ↔ x = y := by
  dsimp only [vecEqBool]
  rw [Bool.and_eq_true, boolSubBool_iff, boolSubBool_iff]
  exact ⟨fun ⟨h1, h2⟩ => boolSub_antisymm h1 h2,
    fun h => h ▸ ⟨boolSub_refl x, boolSub_refl x⟩⟩

/-- **Star Leaf-Core Matrix (`starLeafCore`)**:
Given `A : Fin nR → Fin (d + 1) → Bool` on `starTree d` (hub `0`, leaves `1 .. d`), restrict
every hub-containing row (`A i 0 = true`) to the `d` leaf columns `starEmb k`, replacing any
hub-avoiding row (`A i 0 = false`) by the neutral all-`true` row. -/
def starLeafCore {nR d : Nat} (A : Fin nR → Fin (d + 1) → Bool) : Fin nR → Fin d → Bool :=
  fun i k => if A i (hubZero d) then A i (starEmb k) else true

/-- Lifting `starLeafCore A` back by `starLift` agrees with `A` on all hub-containing rows and is
all-`true` on all hub-avoiding rows. -/
theorem starLift_starLeafCore_eq {nR d : Nat} (A : Fin nR → Fin (d + 1) → Bool)
    (i : Fin nR) (j : Fin (d + 1)) :
    starLift (starLeafCore A) i j = if A i (hubZero d) then A i j else true := by
  by_cases hj : isStarTooth j = true
  · have hval : starLift (starLeafCore A) i j = starLeafCore A i (unStarTooth j hj) := by
      dsimp only [starLift, spineLiftMatrix, spineLiftVec]
      exact dif_pos hj
    rw [hval]
    dsimp only [starLeafCore]
    have hj_ne : j.val ≠ 0 := of_decide_eq_true hj
    have hemb : starEmb (unStarTooth j hj) = j := by
      apply Fin.ext
      dsimp only [starEmb, unStarTooth]
      omega
    rw [hemb]
  · have hval : starLift (starLeafCore A) i j = true := by
      dsimp only [starLift, spineLiftMatrix, spineLiftVec]
      exact dif_neg hj
    rw [hval]
    have hj0 : j.val = 0 := by
      by_cases h0 : j.val = 0
      · exact h0
      · exact absurd (decide_eq_true h0) hj
    have hfj : j = hubZero d := Fin.ext hj0
    rw [hfj]
    cases hA0 : A i (hubZero d) <;> rfl

/-- Appending one neutral all-`true` row preserves `MatrixBagWidthLe` at every width `w : Nat`. -/
private def addTopRow {nR nC : Nat} (A : Fin nR → Fin nC → Bool) :
    Fin (nR + 1) → Fin nC → Bool :=
  fun i j => if h : i.val < nR then A ⟨i.val, h⟩ j else true

private theorem isIntentOf_addTopRow_iff {nR nC : Nat} (A : Fin nR → Fin nC → Bool)
    (x : Fin nC → Bool) :
    IsIntentOf (addTopRow A) x ↔ IsIntentOf A x := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    let idxList : List (Fin nR) :=
      (finList nR).filter (fun i => decide (A i ∈ S))
    refine ⟨idxList.map A, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
    · funext c
      apply Bool.eq_iff_iff.mpr
      rw [foldRowAnd_eq_true_iff, foldRowAnd_eq_true_iff]
      constructor
      · intro ⟨_, hall⟩
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hS r hr)
        by_cases hlt : i.val < nR
        · have hAi : addTopRow A i = A ⟨i.val, hlt⟩ := by
            funext j; dsimp only [addTopRow]; exact dif_pos hlt
          rw [hAi] at hr ⊢
          exact hall (A ⟨i.val, hlt⟩)
            (List.mem_map.mpr ⟨⟨i.val, hlt⟩,
              List.mem_filter.mpr ⟨mem_finList _, decide_eq_true hr⟩, rfl⟩)
        · dsimp only [addTopRow]
          exact dif_neg hlt
      · intro ⟨_, hall⟩
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        exact hall (A i) (of_decide_eq_true (List.mem_filter.mp hi).2)
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S, fun r hr => ?_, rfl⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS r hr)
    refine List.mem_map.mpr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, mem_finList _, ?_⟩
    funext j
    dsimp only [addTopRow]
    exact dif_pos i.isLt

private theorem matrixBagWidthLe_addTopRow {nR nC w : Nat} {A : Fin nR → Fin nC → Bool}
    (hA : MatrixBagWidthLe A w) :
    MatrixBagWidthLe (addTopRow A) w := by
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩ := hA
  refine ⟨m, t, bag, rootOf, ?_, ?_, ?_⟩
  · intro x hx
    exact hroot x ((isIntentOf_addTopRow_iff A x).mp hx)
  · intro x y ⟨hx, hy, hxy, hmin⟩
    refine hcov x y ⟨(isIntentOf_addTopRow_iff A x).mp hx,
      (isIntentOf_addTopRow_iff A y).mp hy, hxy, fun z hz =>
      hmin z ((isIntentOf_addTopRow_iff A z).mpr hz)⟩
  · intro b f hf
    exact hanti b f (fun i => ⟨(isIntentOf_addTopRow_iff A (f i)).mp (hf i).1, (hf i).2⟩)

/-- Forward star leaf-core reduction (unconditional in `A` and `w`):
`MatrixBagWidthLe A w → MatrixBagWidthLe (starLeafCore A) w`. -/
theorem starLeafCore_matrixBagWidthLe_of_matrix {nR d w : Nat}
    {A : Fin nR → Fin (d + 1) → Bool} (hA : MatrixBagWidthLe A w) :
    MatrixBagWidthLe (starLeafCore A) w := by
  apply (starLift_matrixBagWidthLe_iff (starLeafCore A) w).mp
  refine rowSubfamily_matrixBagWidthLe ?_ (matrixBagWidthLe_addTopRow hA)
  intro i
  by_cases h0 : A i (hubZero d) = true
  · refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
    funext j
    rw [starLift_starLeafCore_eq, if_pos h0]
    dsimp only [addTopRow]
    rw [dif_pos i.isLt]
  · refine ⟨⟨nR, Nat.lt_succ_self nR⟩, ?_⟩
    funext j
    rw [starLift_starLeafCore_eq, if_neg h0]
    dsimp only [addTopRow]
    rw [dif_neg (Nat.lt_irrefl nR)]

/-- Every row of a `starTree d`-row-convex matrix either contains the hub `0`, is all-`false`, or
is a singleton leaf indicator `unitVec (starEmb k)`. -/
theorem starRowConvex_row_cases {nR d : Nat} {A : Fin nR → Fin (d + 1) → Bool}
    (hconv : IsRowTreeConvex A (starTree d)) (i : Fin nR) :
    A i (hubZero d) = true ∨ A i = botVec (d + 1) ∨
      ∃ k : Fin d, A i = unitVec (starEmb k) := by
  by_cases h0 : A i (hubZero d) = true
  · exact .inl h0
  · right
    rcases hconv i with hemp | ⟨r, hroot⟩
    · left
      funext j
      exact hemp j
    · right
      have hr_ne0 : r.val ≠ 0 := by
        intro hr0
        have hfr : r = hubZero d := Fin.ext hr0
        rw [hfr] at hroot
        exact h0 hroot.mem
      have hd_pos : 0 < d := by have := r.isLt; omega
      let k : Fin d := ⟨r.val - 1, by have := r.isLt; omega⟩
      have hr_eq : starEmb k = r := by
        apply Fin.ext
        dsimp only [starEmb, k]
        omega
      refine ⟨k, ?_⟩
      funext j
      dsimp only [unitVec]
      by_cases hjk : j = starEmb k
      · rw [decide_eq_true hjk, hjk, hr_eq]
        exact hroot.mem
      · rw [decide_eq_false hjk]
        cases hAj : A i j with
        | false => rfl
        | true =>
          have hanc := hroot.above hAj
          have hdr : (starTree d).depth r = 1 := by simp [starTree, hr_ne0]
          have hdj : (starTree d).depth j ≤ 1 := by dsimp [starTree]; split <;> omega
          rcases hanc with ⟨_, hit⟩
          have hdiff : (starTree d).depth j - (starTree d).depth r = 0 := by omega
          rw [hdiff] at hit
          dsimp only [NPCompleteness.iterParent] at hit
          exact absurd (hit.trans hr_eq.symm) hjk

/-- Exact correspondence between hub-containing intents of `A` and intents of
`starLift (starLeafCore A)`. -/
private theorem isIntentOf_starLift_leafCore_iff {nR d : Nat}
    {A : Fin nR → Fin (d + 1) → Bool} (x : Fin (d + 1) → Bool) :
    IsIntentOf (starLift (starLeafCore A)) x ↔
      x (hubZero d) = true ∧
      ∃ S : List (Fin (d + 1) → Bool),
        (∀ r ∈ S, r ∈ (finList nR).map A ∧ r (hubZero d) = true) ∧
        foldRowAnd (fun _ => true) S = x := by
  let A_hub := starLift (starLeafCore A)
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hx0 : foldRowAnd (fun _ => true) S (hubZero d) = true := by
      apply (foldRowAnd_eq_true_iff S (fun _ => true) (hubZero d)).mpr
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS r hr)
      change starLift (starLeafCore A) i (hubZero d) = true
      rw [starLift_starLeafCore_eq]
      split <;> simp [*]
    let idxList : List (Fin nR) :=
      (finList nR).filter (fun i => A i (hubZero d) && decide (A_hub i ∈ S))
    refine ⟨hx0, idxList.map A, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hfilt := (List.mem_filter.mp hi).2
      rw [Bool.and_eq_true] at hfilt
      exact ⟨List.mem_map.mpr ⟨i, mem_finList i, rfl⟩, hfilt.1⟩
    · funext c
      apply Bool.eq_iff_iff.mpr
      rw [foldRowAnd_eq_true_iff, foldRowAnd_eq_true_iff]
      constructor
      · intro ⟨_, hall⟩
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hS r hr)
        by_cases h0 : A i (hubZero d) = true
        · have hmem : i ∈ idxList :=
            List.mem_filter.mpr ⟨mem_finList i,
              Bool.and_eq_true_iff.mpr ⟨h0, decide_eq_true hr⟩⟩
          have hAic : A i c = true := hall (A i) (List.mem_map.mpr ⟨i, hmem, rfl⟩)
          change starLift (starLeafCore A) i c = true
          rw [starLift_starLeafCore_eq, if_pos h0]
          exact hAic
        · change starLift (starLeafCore A) i c = true
          rw [starLift_starLeafCore_eq, if_neg h0]
      · intro ⟨_, hall⟩
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        have hfilt := (List.mem_filter.mp hi).2
        rw [Bool.and_eq_true] at hfilt
        have hhub_eq : A_hub i c = A i c := by
          change starLift (starLeafCore A) i c = A i c
          rw [starLift_starLeafCore_eq, if_pos hfilt.1]
        rw [← hhub_eq]
        exact hall (A_hub i) (of_decide_eq_true hfilt.2)
  · rintro ⟨_, S, hS, rfl⟩
    refine ⟨S, fun r hr => ?_, rfl⟩
    obtain ⟨hmemA, hr0⟩ := hS r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmemA
    refine List.mem_map.mpr ⟨i, hi, ?_⟩
    funext c
    dsimp only [A_hub]
    rw [starLift_starLeafCore_eq, if_pos hr0]

private theorem isIntentOf_hub_imp_A {nR d : Nat} {A : Fin nR → Fin (d + 1) → Bool}
    {x : Fin (d + 1) → Bool} (hx : IsIntentOf (starLift (starLeafCore A)) x) :
    x (hubZero d) = true ∧ IsIntentOf A x := by
  obtain ⟨hx0, S, hS, rfl⟩ := (isIntentOf_starLift_leafCore_iff x).mp hx
  exact ⟨hx0, S, fun r hr => (hS r hr).1, rfl⟩

/-- Complete classification of intents of a `starTree d`-row-convex matrix `A`:
every intent `x` either lies in `IsIntentOf (starLift (starLeafCore A))` (`x 0 = true`), equals
`botVec (d + 1)`, or equals `unitVec (starEmb k)` for some leaf `k : Fin d`. -/
theorem starRowConvex_intent_cases {nR d : Nat} {A : Fin nR → Fin (d + 1) → Bool}
    (hconv : IsRowTreeConvex A (starTree d)) {x : Fin (d + 1) → Bool}
    (hx : IsIntentOf A x) :
    (x (hubZero d) = true ∧ IsIntentOf (starLift (starLeafCore A)) x) ∨
    x = botVec (d + 1) ∨
    ∃ k : Fin d, x = unitVec (starEmb k) := by
  obtain ⟨S, hS, rfl⟩ := hx
  by_cases hx0 : foldRowAnd (fun _ => true) S (hubZero d) = true
  · left
    refine ⟨hx0, (isIntentOf_starLift_leafCore_iff _).mpr ⟨hx0, S, ?_, rfl⟩⟩
    intro r hr
    exact ⟨hS r hr, ((foldRowAnd_eq_true_iff S (fun _ => true) (hubZero d)).mp hx0).2 r hr⟩
  · right
    by_cases hall_false : ∀ j : Fin (d + 1), foldRowAnd (fun _ => true) S j = false
    · left
      funext j
      exact hall_false j
    · right
      -- Extract a column `j₀` where `x j₀ = true` and a row `r₀ ∈ S` where `r₀ 0 = false`
      have hex_j : ∃ j₀ : Fin (d + 1), foldRowAnd (fun _ => true) S j₀ = true := by
        exact Classical.byContradiction fun hno => hall_false fun j => by
          cases h : foldRowAnd (fun _ => true) S j with
          | false => rfl
          | true => exact False.elim (hno ⟨j, h⟩)
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hex_r : ∃ r₀ ∈ S, r₀ (hubZero d) = false := by
        exact Classical.byContradiction fun hno => hx0 <|
          (foldRowAnd_eq_true_iff S (fun _ => true) (hubZero d)).mpr ⟨rfl, fun r hr => by
            cases h : r (hubZero d) with
            | true => rfl
            | false => exact False.elim (hno ⟨r, hr, h⟩)⟩
      obtain ⟨r₀, hr₀_mem, hr₀_0⟩ := hex_r
      obtain ⟨i₀, _, rfl⟩ := List.mem_map.mp (hS r₀ hr₀_mem)
      have hi₀_j₀ : A i₀ j₀ = true :=
        ((foldRowAnd_eq_true_iff S (fun _ => true) j₀).mp hj₀).2 (A i₀) hr₀_mem
      rcases starRowConvex_row_cases hconv i₀ with h0_true | hbot | ⟨k, hk⟩
      · rw [h0_true] at hr₀_0; exact Bool.noConfusion hr₀_0
      · rw [hbot] at hi₀_j₀; exact Bool.noConfusion hi₀_j₀
      · refine ⟨k, ?_⟩
        have hj₀_eq : j₀ = starEmb k := by
          rw [hk] at hi₀_j₀
          exact of_decide_eq_true hi₀_j₀
        funext c
        dsimp only [unitVec]
        by_cases hck : c = starEmb k
        · rw [decide_eq_true hck, hck, ← hj₀_eq]
          exact hj₀
        · rw [decide_eq_false hck]
          cases hc_val : foldRowAnd (fun _ => true) S c with
          | false => rfl
          | true =>
            have hAic := ((foldRowAnd_eq_true_iff S (fun _ => true) c).mp hc_val).2 (A i₀) hr₀_mem
            rw [hk] at hAic
            exact absurd (of_decide_eq_true hAic) hck

/-! ### Attaching Leaf Bags to a `PlanarIntervals.FinRootedTree` -/

private def embOldBag {m d : Nat} (b : Fin m) : Fin (m + d) :=
  ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_add_right m d)⟩

private def embLeafBag {m d : Nat} (k : Fin d) : Fin (m + d) :=
  ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩

private def attachLeafTree {m d : Nat} (t : FinRootedTree m) (parLeaf : Fin d → Fin m) :
    FinRootedTree (m + d) where
  root := embOldBag t.root
  parent := fun v =>
    if hv : v.val < m then embOldBag (t.parent ⟨v.val, hv⟩)
    else embOldBag (parLeaf ⟨v.val - m, by omega⟩)
  depth := fun v =>
    if hv : v.val < m then t.depth ⟨v.val, hv⟩
    else t.depth (parLeaf ⟨v.val - m, by omega⟩) + 1
  depth_root := by
    dsimp only [embOldBag]
    rw [dif_pos t.root.isLt]
    exact t.depth_root
  parent_root := by
    dsimp only [embOldBag]
    rw [dif_pos t.root.isLt]
    exact congrArg embOldBag t.parent_root
  depth_parent := by
    intro v hne
    by_cases hv : v.val < m
    · have hv_ne : (⟨v.val, hv⟩ : Fin m) ≠ t.root := by
        intro heq
        apply hne
        have hv_eq : v.val = t.root.val := congrArg Fin.val heq
        exact Fin.ext hv_eq
      simp only [dif_pos hv, embOldBag]
      rw [dif_pos (t.parent ⟨v.val, hv⟩).isLt]
      exact t.depth_parent ⟨v.val, hv⟩ hv_ne
    · simp only [dif_neg hv, embOldBag]
      rw [dif_pos (parLeaf ⟨v.val - m, by omega⟩).isLt]

private theorem iterParent_attachLeafTree_old {m d : Nat} (t : FinRootedTree m)
    (parLeaf : Fin d → Fin m) :
    ∀ (s : Nat) (b : Fin m),
      iterParent (attachLeafTree t parLeaf) s (embOldBag b) = embOldBag (iterParent t s b)
  | 0, _ => rfl
  | s + 1, b => by
    dsimp only [iterParent]
    have hpar : (attachLeafTree t parLeaf).parent (embOldBag b) = embOldBag (t.parent b) := by
      dsimp only [attachLeafTree, embOldBag]
      rw [dif_pos b.isLt]
    rw [hpar]
    exact iterParent_attachLeafTree_old t parLeaf s (t.parent b)

private theorem anc_attachLeafTree_old_old {m d : Nat} (t : FinRootedTree m)
    (parLeaf : Fin d → Fin m) (a b : Fin m) :
    anc (attachLeafTree t parLeaf) (embOldBag a) (embOldBag b) ↔ anc t a b := by
  dsimp only [anc]
  have hda : (attachLeafTree t parLeaf).depth (embOldBag a) = t.depth a := by
    dsimp only [attachLeafTree, embOldBag]; exact dif_pos a.isLt
  have hdb : (attachLeafTree t parLeaf).depth (embOldBag b) = t.depth b := by
    dsimp only [attachLeafTree, embOldBag]; exact dif_pos b.isLt
  rw [hda, hdb, iterParent_attachLeafTree_old]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by
      have hv := congrArg Fin.val h2
      exact Fin.ext hv⟩,
    fun ⟨h1, h2⟩ => ⟨h1, congrArg embOldBag h2⟩⟩

private theorem anc_attachLeafTree_old_leaf {m d : Nat} (t : FinRootedTree m)
    (parLeaf : Fin d → Fin m) (a : Fin m) (k : Fin d) :
    anc (attachLeafTree t parLeaf) (embOldBag a) (embLeafBag k) ↔ anc t a (parLeaf k) := by
  dsimp only [anc]
  have hda : (attachLeafTree t parLeaf).depth (embOldBag a) = t.depth a := by
    dsimp only [attachLeafTree, embOldBag]; exact dif_pos a.isLt
  have hdk_lt : ¬ (embLeafBag (m := m) k).val < m := by dsimp [embLeafBag]; omega
  have hdk : (attachLeafTree t parLeaf).depth (embLeafBag k) = t.depth (parLeaf k) + 1 := by
    dsimp only [attachLeafTree]
    rw [dif_neg hdk_lt]
    have hidx : (⟨(embLeafBag (m := m) k).val - m, by omega⟩ : Fin d) = k := by
      apply Fin.ext; dsimp [embLeafBag]; omega
    rw [hidx]
  have hpar_k : (attachLeafTree t parLeaf).parent (embLeafBag k) = embOldBag (parLeaf k) := by
    dsimp only [attachLeafTree]
    rw [dif_neg hdk_lt]
    have hidx : (⟨(embLeafBag (m := m) k).val - m, by omega⟩ : Fin d) = k := by
      apply Fin.ext; dsimp [embLeafBag]; omega
    rw [hidx]
  rw [hda, hdk]
  constructor
  · rintro ⟨hle, hit⟩
    by_cases heq : t.depth (parLeaf k) + 1 = t.depth a
    · have h0 : (t.depth (parLeaf k) + 1) - t.depth a = 0 := by omega
      rw [h0] at hit
      dsimp only [iterParent] at hit
      have hv := congrArg Fin.val hit
      dsimp only [embLeafBag, embOldBag] at hv
      have := a.isLt
      omega
    · have hle' : t.depth a ≤ t.depth (parLeaf k) := by omega
      have hsub : (t.depth (parLeaf k) + 1) - t.depth a =
          (t.depth (parLeaf k) - t.depth a) + 1 := by omega
      rw [hsub] at hit
      dsimp only [iterParent] at hit
      rw [hpar_k, iterParent_attachLeafTree_old] at hit
      refine ⟨hle', ?_⟩
      have hv := congrArg Fin.val hit
      exact Fin.ext hv
  · rintro ⟨hle, hit⟩
    refine ⟨by omega, ?_⟩
    have hsub : (t.depth (parLeaf k) + 1) - t.depth a =
        (t.depth (parLeaf k) - t.depth a) + 1 := by omega
    rw [hsub]
    dsimp only [iterParent]
    rw [hpar_k, iterParent_attachLeafTree_old]
    exact congrArg embOldBag hit

private theorem anc_attachLeafTree_leaf_iff {m d : Nat} (t : FinRootedTree m)
    (parLeaf : Fin d → Fin m) (k : Fin d) (v : Fin (m + d)) :
    anc (attachLeafTree t parLeaf) (embLeafBag k) v ↔ v = embLeafBag k := by
  constructor
  · rintro ⟨hle, hit⟩
    by_cases hdiff : (attachLeafTree t parLeaf).depth v =
        (attachLeafTree t parLeaf).depth (embLeafBag k)
    · have h0 : (attachLeafTree t parLeaf).depth v -
          (attachLeafTree t parLeaf).depth (embLeafBag k) = 0 := by omega
      rw [h0] at hit
      exact hit
    · have hpos : ∃ s : Nat, (attachLeafTree t parLeaf).depth v -
          (attachLeafTree t parLeaf).depth (embLeafBag k) = s + 1 :=
        ⟨(attachLeafTree t parLeaf).depth v -
          (attachLeafTree t parLeaf).depth (embLeafBag k) - 1, by omega⟩
      obtain ⟨s, hs⟩ := hpos
      rw [hs] at hit
      dsimp only [iterParent] at hit
      have hpar_old : ∃ b : Fin m, (attachLeafTree t parLeaf).parent v = embOldBag b := by
        dsimp only [attachLeafTree]
        by_cases hv : v.val < m
        · exact ⟨t.parent ⟨v.val, hv⟩, dif_pos hv⟩
        · exact ⟨parLeaf ⟨v.val - m, by omega⟩, dif_neg hv⟩
      obtain ⟨b, hb⟩ := hpar_old
      rw [hb, iterParent_attachLeafTree_old] at hit
      have hv := congrArg Fin.val hit
      dsimp only [embOldBag, embLeafBag] at hv
      have := (iterParent t s b).isLt
      omega
  · rintro rfl
    exact anc_refl _ _

/-- **Backward Star Leaf-Core Lifting (`starRowConvex_bagWidth_of_leafCore`)**:
For every `w ≥ 1` and every `starTree d`-row-convex matrix `A : Fin nR → Fin (d + 1) → Bool`,
`MatrixBagWidthLe (starLeafCore A) w → MatrixBagWidthLe A w`. -/
theorem starRowConvex_bagWidth_of_leafCore {nR d w : Nat} (hw : 1 ≤ w)
    {A : Fin nR → Fin (d + 1) → Bool} (hconv : IsRowTreeConvex A (starTree d))
    (hcore : MatrixBagWidthLe (starLeafCore A) w) :
    MatrixBagWidthLe A w := by
  let A_hub := starLift (starLeafCore A)
  have hHub : MatrixBagWidthLe A_hub w :=
    (starLift_matrixBagWidthLe_iff (starLeafCore A) w).mpr hcore
  obtain ⟨m, t, bag, rootOf, hroot, hcov, hanti⟩ := hHub
  let μ : Fin d → (Fin (d + 1) → Bool) :=
    fun k => intentClosure A_hub (unitVec (starEmb k))
  have hμ_hub : ∀ k : Fin d, IsIntentOf A_hub (μ k) :=
    fun k => isIntentOf_intentOfExtent A_hub (extentOf A_hub (unitVec (starEmb k)))
  have hμ_0 : ∀ k : Fin d, (μ k) (hubZero d) = true :=
    fun k => (isIntentOf_hub_imp_A (hμ_hub k)).1
  have hμ_A : ∀ k : Fin d, IsIntentOf A (μ k) :=
    fun k => (isIntentOf_hub_imp_A (hμ_hub k)).2
  have hμ_sub : ∀ k : Fin d, BoolSub (unitVec (starEmb k)) (μ k) :=
    fun k => boolSub_intentClosure A_hub (unitVec (starEmb k))
  have hunit_0 : ∀ k : Fin d, unitVec (starEmb k) (hubZero d) = false := by
    intro k
    dsimp only [unitVec]
    exact decide_eq_false (fun h => by
      have hv := congrArg Fin.val h
      dsimp [hubZero, starEmb] at hv
      omega)
  have hμ_strict : ∀ k : Fin d, BoolStrictSub (unitVec (starEmb k)) (μ k) := by
    intro k
    refine ⟨hμ_sub k, fun heq => ?_⟩
    have hval := congrFun heq (hubZero d)
    rw [hunit_0 k, hμ_0 k] at hval
    exact Bool.noConfusion hval
  let parLeaf : Fin d → Fin m := fun k => rootOf (μ k)
  let t' : FinRootedTree (m + d) := attachLeafTree t parLeaf
  let bag' : Fin (m + d) → (Fin (d + 1) → Bool) → Bool := fun v x =>
    if hv : v.val < m then
      vecEqBool x (botVec (d + 1)) || (x (hubZero d) && bag ⟨v.val, hv⟩ x)
    else
      let k : Fin d := ⟨v.val - m, by omega⟩
      vecEqBool x (botVec (d + 1)) ||
        vecEqBool x (unitVec (starEmb k)) ||
        vecEqBool x (μ k)
  let rootOf' : (Fin (d + 1) → Bool) → Fin (m + d) := fun x =>
    if vecEqBool x (botVec (d + 1)) then
      t'.root
    else if x (hubZero d) then
      embOldBag (rootOf x)
    else
      match findMinFin (fun k : Fin d => vecEqBool x (unitVec (starEmb k))) with
      | some k => embLeafBag k
      | none => t'.root
  have hbag'_bot : ∀ v : Fin (m + d), bag' v (botVec (d + 1)) = true := by
    intro v
    have heq : vecEqBool (botVec (d + 1)) (botVec (d + 1)) = true :=
      (vecEqBool_iff _ _).mpr rfl
    dsimp only [bag']
    split <;> simp [heq]
  have hunit_ne_bot : ∀ k : Fin d, unitVec (starEmb k) ≠ botVec (d + 1) := by
    intro k heq
    have hval := congrFun heq (starEmb k)
    simp [unitVec, botVec] at hval
  have hbag'_unit : ∀ (k : Fin d) (v : Fin (m + d)),
      bag' v (unitVec (starEmb k)) = true ↔ v = embLeafBag k := by
    intro k v
    have hnb : vecEqBool (unitVec (starEmb k)) (botVec (d + 1)) = false := by
      cases h : vecEqBool (unitVec (starEmb k)) (botVec (d + 1)) with
      | false => rfl
      | true => exact False.elim (hunit_ne_bot k ((vecEqBool_iff _ _).mp h))
    by_cases hv : v.val < m
    · dsimp only [bag']
      rw [dif_pos hv, hnb, hunit_0 k]
      simp only [Bool.false_and, Bool.false_or]
      exact ⟨fun h => Bool.noConfusion h, fun h => by
        have hv_eq := congrArg Fin.val h
        dsimp [embLeafBag] at hv_eq; omega⟩
    · dsimp only [bag']
      rw [dif_neg hv, hnb, Bool.false_or]
      let kv : Fin d := ⟨v.val - m, by omega⟩
      have hnμ : vecEqBool (unitVec (starEmb k)) (μ kv) = false := by
        cases h : vecEqBool (unitVec (starEmb k)) (μ kv) with
        | false => rfl
        | true =>
          have heq := (vecEqBool_iff _ _).mp h
          have h0 := congrFun heq (hubZero d)
          rw [hunit_0 k, hμ_0 kv] at h0
          exact Bool.noConfusion h0
      rw [hnμ, Bool.or_false, vecEqBool_iff]
      constructor
      · intro heq
        have hval := congrFun heq (starEmb k)
        dsimp only [unitVec] at hval
        rw [decide_eq_true rfl] at hval
        have hkv_eq : starEmb k = starEmb kv := of_decide_eq_true hval.symm
        have hk_val : k.val = kv.val := by
          have := congrArg Fin.val hkv_eq
          dsimp [starEmb] at this; omega
        apply Fin.ext
        dsimp only [embLeafBag]
        dsimp only [kv] at hk_val
        omega
      · intro hv_eq
        have hk_eq : kv = k := by
          apply Fin.ext
          have := congrArg Fin.val hv_eq
          dsimp [embLeafBag, kv] at this ⊢
          omega
        change unitVec (starEmb k) = unitVec (starEmb kv)
        rw [hk_eq]
  have hbag'_hub : ∀ {x : Fin (d + 1) → Bool}, x (hubZero d) = true →
      ∀ v : Fin (m + d),
        bag' v x = true ↔
          (∃ b : Fin m, v = embOldBag b ∧ bag b x = true) ∨
          (∃ k : Fin d, v = embLeafBag k ∧ x = μ k) := by
    intro x hx0 v
    have hnb : vecEqBool x (botVec (d + 1)) = false := by
      cases h : vecEqBool x (botVec (d + 1)) with
      | false => rfl
      | true =>
        have heq := (vecEqBool_iff _ _).mp h
        have h0 := congrFun heq (hubZero d)
        rw [hx0] at h0; exact Bool.noConfusion h0
    by_cases hv : v.val < m
    · dsimp only [bag']
      rw [dif_pos hv, hnb, hx0, Bool.false_or, Bool.true_and]
      constructor
      · intro hb
        exact .inl ⟨⟨v.val, hv⟩, rfl, hb⟩
      · rintro (⟨b, hb_eq, hb⟩ | ⟨k, hk_eq, _⟩)
        · have hb' : (⟨v.val, hv⟩ : Fin m) = b :=
            Fin.ext (show v.val = b.val from congrArg Fin.val hb_eq)
          rwa [hb']
        · have hv_eq := congrArg Fin.val hk_eq
          dsimp [embLeafBag] at hv_eq; omega
    · dsimp only [bag']
      rw [dif_neg hv, hnb, Bool.false_or]
      let kv : Fin d := ⟨v.val - m, by omega⟩
      have hnu : vecEqBool x (unitVec (starEmb kv)) = false := by
        cases h : vecEqBool x (unitVec (starEmb kv)) with
        | false => rfl
        | true =>
          have heq := (vecEqBool_iff _ _).mp h
          have h0 := congrFun heq (hubZero d)
          rw [hx0, hunit_0 kv] at h0; exact Bool.noConfusion h0
      rw [hnu, Bool.false_or, vecEqBool_iff]
      constructor
      · intro hxμ
        refine .inr ⟨kv, ?_, hxμ⟩
        apply Fin.ext; dsimp [embLeafBag, kv]; omega
      · rintro (⟨b, hb_eq, _⟩ | ⟨k, hk_eq, hxμ⟩)
        · have hv_eq := congrArg Fin.val hb_eq
          dsimp [embOldBag] at hv_eq; have := b.isLt; omega
        · have hkv : kv = k := by
            apply Fin.ext
            have := congrArg Fin.val hk_eq
            dsimp [embLeafBag, kv] at this ⊢; omega
          change x = μ kv
          rwa [hkv]
  have hsub' : ∀ x : Fin (d + 1) → Bool, IsIntentOf A x →
      Root t' (fun v => bag' v x = true) (rootOf' x) := by
    intro x hxA
    rcases starRowConvex_intent_cases hconv hxA with ⟨hx0, hx_hub⟩ | rfl | ⟨k, rfl⟩
    · have hnb : vecEqBool x (botVec (d + 1)) = false := by
        cases h : vecEqBool x (botVec (d + 1)) with
        | false => rfl
        | true =>
          have h0 := congrFun ((vecEqBool_iff _ _).mp h) (hubZero d)
          rw [hx0] at h0; exact Bool.noConfusion h0
      have hr_eq : rootOf' x = embOldBag (rootOf x) := by
        dsimp only [rootOf']
        rw [hnb, hx0]; rfl
      rw [hr_eq]
      have hrx := hroot x hx_hub
      refine ⟨?_, ?_, ?_⟩
      · exact (hbag'_hub hx0 _).mpr (.inl ⟨rootOf x, rfl, hrx.mem⟩)
      · intro v hv
        rcases (hbag'_hub hx0 v).mp hv with ⟨b, rfl, hb⟩ | ⟨k, rfl, rfl⟩
        · exact (anc_attachLeafTree_old_old t parLeaf _ _).mpr (hrx.above hb)
        · exact (anc_attachLeafTree_old_leaf t parLeaf _ _).mpr (anc_refl t _)
      · intro u y hu hay hyu
        by_cases hy : y.val < m
        · have hy_eq : y = embOldBag ⟨y.val, hy⟩ := rfl
          rw [hy_eq] at hay hyu ⊢
          have hay_old := (anc_attachLeafTree_old_old t parLeaf _ _).mp hay
          rcases (hbag'_hub hx0 u).mp hu with ⟨b, rfl, hb⟩ | ⟨k, rfl, rfl⟩
          · have hyb := (anc_attachLeafTree_old_old t parLeaf _ _).mp hyu
            exact (hbag'_hub hx0 _).mpr (.inl ⟨⟨y.val, hy⟩, rfl, hrx.path hb hay_old hyb⟩)
          · have hyp := (anc_attachLeafTree_old_leaf t parLeaf _ _).mp hyu
            exact (hbag'_hub (hμ_0 k) _).mpr
              (.inl ⟨⟨y.val, hy⟩, rfl, hrx.path hrx.mem hay_old hyp⟩)
        · let ky : Fin d := ⟨y.val - m, by omega⟩
          have hy_leaf : y = embLeafBag ky := by
            apply Fin.ext; dsimp [embLeafBag, ky]; omega
          rw [hy_leaf] at hyu
          have hu_eq : u = y := by
            rw [hy_leaf]
            exact (anc_attachLeafTree_leaf_iff t parLeaf ky u).mp hyu
          rwa [← hu_eq]
    · have heq : vecEqBool (botVec (d + 1)) (botVec (d + 1)) = true :=
        (vecEqBool_iff _ _).mpr rfl
      have hr_eq : rootOf' (botVec (d + 1)) = t'.root := by
        dsimp only [rootOf']; rw [heq]; rfl
      rw [hr_eq]
      exact ⟨hbag'_bot t'.root,
        fun {_} _ => (root_all_at_tree_root t').above trivial,
        fun _ _ _ => hbag'_bot _⟩
    · have hnb : vecEqBool (unitVec (starEmb k)) (botVec (d + 1)) = false := by
        cases h : vecEqBool (unitVec (starEmb k)) (botVec (d + 1)) with
        | false => rfl
        | true => exact False.elim (hunit_ne_bot k ((vecEqBool_iff _ _).mp h))
      have hfind_some :
          findMinFin (fun j : Fin d => vecEqBool (unitVec (starEmb k)) (unitVec (starEmb j))) =
            some k := by
        cases hm : findMinFin (fun j : Fin d =>
            vecEqBool (unitVec (starEmb k)) (unitVec (starEmb j))) with
        | none =>
          have hfalse := findMinFin_none hm k
          rw [(vecEqBool_iff _ _).mpr rfl] at hfalse
          exact Bool.noConfusion hfalse
        | some j =>
          obtain ⟨hj_ok, _⟩ := findMinFin_some hm
          have heq := (vecEqBool_iff _ _).mp hj_ok
          have hval := congrFun heq (starEmb k)
          dsimp only [unitVec] at hval
          rw [decide_eq_true rfl] at hval
          have hkj := of_decide_eq_true hval.symm
          have hj_eq : j = k := by
            apply Fin.ext
            have := congrArg Fin.val hkj
            dsimp [starEmb] at this; omega
          rw [hj_eq]
      have hr_eq : rootOf' (unitVec (starEmb k)) = embLeafBag k := by
        dsimp only [rootOf']
        rw [hnb, hunit_0 k, hfind_some]
        rfl
      rw [hr_eq]
      refine ⟨(hbag'_unit k (embLeafBag k)).mpr rfl, ?_, ?_⟩
      · intro v hv
        rw [(hbag'_unit k v).mp hv]
        exact anc_refl _ _
      · intro u y hu hay _
        have hy_eq := (anc_attachLeafTree_leaf_iff t parLeaf k y).mp hay
        rw [hy_eq]
        exact (hbag'_unit k (embLeafBag k)).mpr rfl
  refine ⟨m + d, t', bag', rootOf', hsub', ?_, ?_⟩
  · -- Cover edges of `IsIntentCover A`
    intro x y ⟨hxA, hyA, hxy_strict, hminA⟩
    rcases starRowConvex_intent_cases hconv hxA with ⟨hx0, hx_hub⟩ | rfl | ⟨k, rfl⟩
    · have hy0 : y (hubZero d) = true := hxy_strict.1 (hubZero d) hx0
      rcases starRowConvex_intent_cases hconv hyA with ⟨_, hy_hub⟩ | hy_bot | ⟨ky, hky⟩
      · have hcov_hub : IsIntentCover A_hub x y :=
          ⟨hx_hub, hy_hub, hxy_strict, fun z hz => hminA z (isIntentOf_hub_imp_A hz).2⟩
        obtain ⟨b, hbx, hby⟩ := hcov x y hcov_hub
        exact ⟨embOldBag b,
          (hbag'_hub hx0 _).mpr (.inl ⟨b, rfl, hbx⟩),
          (hbag'_hub hy0 _).mpr (.inl ⟨b, rfl, hby⟩)⟩
      · rw [hy_bot] at hy0; exact Bool.noConfusion hy0
      · rw [hky, hunit_0 ky] at hy0; exact Bool.noConfusion hy0
    · exact ⟨rootOf' y, hbag'_bot (rootOf' y), (hsub' y hyA).mem⟩
    · -- `x = unitVec (starEmb k)`: cover minimality forces `y = μ k`!
      have hy_sk : y (starEmb k) = true :=
        hxy_strict.1 (starEmb k) (by simp [unitVec])
      rcases starRowConvex_intent_cases hconv hyA with ⟨hy0, hy_hub⟩ | hy_bot | ⟨ky, hky⟩
      · have hsub_μy : BoolSub (μ k) y := by
          have hy_cl := (isIntentOf_iff_intentClosure_eq A_hub y).mp hy_hub
          rw [← hy_cl]
          exact intentClosure_mono A_hub hxy_strict.1
        have hy_eq_μ : y = μ k := by
          exact Classical.byContradiction fun hne =>
            hminA (μ k) (hμ_A k) ⟨hμ_strict k, ⟨hsub_μy, fun h => hne h.symm⟩⟩
        rw [hy_eq_μ]
        exact ⟨embLeafBag k,
          (hbag'_unit k _).mpr rfl,
          (hbag'_hub (hμ_0 k) _).mpr (.inr ⟨k, rfl, rfl⟩)⟩
      · rw [hy_bot] at hy_sk; exact Bool.noConfusion hy_sk
      · exfalso
        apply hxy_strict.2
        rw [hky] at hy_sk ⊢
        dsimp only [unitVec] at hy_sk
        have hk_eq : starEmb k = starEmb ky := of_decide_eq_true hy_sk
        rw [hk_eq]
  · -- Antichain width `≤ w` on every bag `v : Fin (m + d)`
    intro v
    by_cases hv : v.val < m
    · intro f hf
      by_cases hex_bot : ∃ i₀ : Fin (w + 1), f i₀ = botVec (d + 1)
      · obtain ⟨i₀, hi₀⟩ := hex_bot
        let j₀ : Fin (w + 1) := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hij : i₀ ≠ j₀ := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only [j₀] at hval
          by_cases hi0 : i₀.val = 0 <;>
            simp only [if_pos, if_neg, hi0, not_false_eq_true] at hval <;> omega
        refine ⟨i₀, j₀, hij, ?_⟩
        rw [hi₀]
        intro c hc
        exact Bool.noConfusion hc
      · refine hanti ⟨v.val, hv⟩ f (fun i => ?_)
        obtain ⟨hfi_A, hfi_bag'⟩ := hf i
        have hnb : vecEqBool (f i) (botVec (d + 1)) = false := by
          cases h : vecEqBool (f i) (botVec (d + 1)) with
          | false => rfl
          | true => exact False.elim (hex_bot ⟨i, (vecEqBool_iff _ _).mp h⟩)
        dsimp only [bag'] at hfi_bag'
        rw [dif_pos hv, hnb, Bool.false_or, Bool.and_eq_true] at hfi_bag'
        rcases starRowConvex_intent_cases hconv hfi_A with ⟨_, hhub⟩ | hbot | ⟨k, hk⟩
        · exact ⟨hhub, hfi_bag'.2⟩
        · exact False.elim (hex_bot ⟨i, hbot⟩)
        · have h0 := hfi_bag'.1
          rw [hk, hunit_0 k] at h0
          exact Bool.noConfusion h0
    · have hone : BagAntichainLe (IsIntentOf A) BoolSub (bag' v) 1 := by
        apply (bagAntichainLe_one_iff (IsIntentOf A) BoolSub (bag' v)).mpr
        intro x y _ _ hbx hby
        let kv : Fin d := ⟨v.val - m, by omega⟩
        have mem_cases : ∀ z : Fin (d + 1) → Bool, bag' v z = true →
            z = botVec (d + 1) ∨ z = unitVec (starEmb kv) ∨ z = μ kv := by
          intro z hbz
          dsimp only [bag'] at hbz
          rw [dif_neg hv] at hbz
          simp only [Bool.or_eq_true, vecEqBool_iff] at hbz
          rcases hbz with (h1 | h2) | h3
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr h3)
        have hbot_le : ∀ z : Fin (d + 1) → Bool, BoolSub (botVec (d + 1)) z :=
          fun _ _ hc => Bool.noConfusion hc
        rcases mem_cases x hbx with rfl | rfl | rfl <;>
          rcases mem_cases y hby with rfl | rfl | rfl
        · exact .inl (boolSub_refl _)
        · exact .inl (hbot_le _)
        · exact .inl (hbot_le _)
        · exact .inr (hbot_le _)
        · exact .inl (boolSub_refl _)
        · exact .inl (hμ_sub kv)
        · exact .inr (hbot_le _)
        · exact .inr (hμ_sub kv)
        · exact .inl (boolSub_refl _)
      intro f hf
      obtain ⟨i2, j2, hij2, hle2⟩ := hone (fun i : Fin 2 => f ⟨i.val, by omega⟩)
        (fun i => hf ⟨i.val, by omega⟩)
      refine ⟨⟨i2.val, by omega⟩, ⟨j2.val, by omega⟩, ?_, hle2⟩
      intro heq
      have hv := congrArg Fin.val heq
      exact hij2 (Fin.ext hv)

/-- **All-Width Star Leaf-Core Equivalence (`starRowConvex_bagWidth_iff_leafCore`)**:
For every `d : Nat`, every width `w ≥ 1`, and every `nR × (d + 1)` matrix `A` that is
row-tree-convex on `starTree d`,
`MatrixBagWidthLe A w ↔ MatrixBagWidthLe (starLeafCore A) w`. -/
theorem starRowConvex_bagWidth_iff_leafCore {nR d w : Nat} (hw : 1 ≤ w)
    {A : Fin nR → Fin (d + 1) → Bool} (hconv : IsRowTreeConvex A (starTree d)) :
    MatrixBagWidthLe A w ↔ MatrixBagWidthLe (starLeafCore A) w :=
  ⟨starLeafCore_matrixBagWidthLe_of_matrix, starRowConvex_bagWidth_of_leafCore hw hconv⟩

/-- **Chordal-Bipartite Star Leaf-Core Equivalence (`starRowConvex_chordalBipartite_iff_leafCore`)**:
For every `starTree d`-row-convex matrix `A : Fin nR → Fin (d + 1) → Bool`,
`ChordalBipartite A ↔ ChordalBipartite (starLeafCore A)`. -/
theorem starRowConvex_chordalBipartite_iff_leafCore {nR d : Nat}
    {A : Fin nR → Fin (d + 1) → Bool} (hconv : IsRowTreeConvex A (starTree d)) :
    ChordalBipartite A ↔ ChordalBipartite (starLeafCore A) := by
  constructor
  · intro hcb k r c hk hhole
    -- Every row `r i` (`i < k`) must contain `hubZero d` because row `r i` has a `false` entry
    have hr0 : ∀ i : Nat, i < k → A (r i) (hubZero d) = true := by
      intro i hi
      let j₂ := cycNext k i
      have hj2_lt : j₂ < k := cycNext_lt hi
      have hi_ne_j2 : i ≠ j₂ := by
        dsimp only [j₂, cycNext]
        split <;> omega
      have hi_ne_nj2 : i ≠ cycNext k j₂ := by
        dsimp only [j₂, cycNext]
        split <;> split <;> omega
      have hfalse : starLeafCore A (r i) (c j₂) = false := by
        cases h : starLeafCore A (r i) (c j₂) with
        | false => rfl
        | true =>
          rcases (hhole.2 i j₂ hi hj2_lt).mp h with h1 | h2
          · exact False.elim (hi_ne_j2 h1)
          · exact False.elim (hi_ne_nj2 h2)
      dsimp only [starLeafCore] at hfalse
      cases h0 : A (r i) (hubZero d) with
      | true => rfl
      | false => rw [h0] at hfalse; exact Bool.noConfusion hfalse
    refine hcb k r (fun j => starEmb (c j)) hk ⟨?_, ?_⟩
    · intro i j hij hjk
      obtain ⟨hri, hci⟩ := hhole.1 i j hij hjk
      refine ⟨hri, fun heq => hci ?_⟩
      apply Fin.ext
      have := congrArg Fin.val heq
      dsimp [starEmb] at this; omega
    · intro i j hik hjk
      have hcore_eq : starLeafCore A (r i) (c j) = A (r i) (starEmb (c j)) := by
        dsimp only [starLeafCore]
        exact if_pos (hr0 i hik)
      rw [← hcore_eq]
      exact hhole.2 i j hik hjk
  · intro hcore k r c hk hhole
    -- Every row `r i` (`i < k`) has two distinct `true` columns, so `A (r i) 0 = true`
    have hr0 : ∀ i : Nat, i < k → A (r i) (hubZero d) = true := by
      intro i hi
      let j₁ := cycPrev k i
      have hj1_lt : j₁ < k := cycPrev_lt hi
      have hij1_ne : i ≠ j₁ := by dsimp [j₁, cycPrev]; split <;> omega
      have hc_ne : c i ≠ c j₁ := by
        rcases Nat.lt_or_gt_of_ne hij1_ne with hlt | hgt
        · exact (hhole.1 i j₁ hlt hj1_lt).2
        · exact fun h => (hhole.1 j₁ i hgt hi).2 h.symm
      have ht0 : A (r i) (c i) = true := (hhole.2 i i hi hi).mpr (.inl rfl)
      have ht1 : A (r i) (c j₁) = true := (hhole.2 i j₁ hi hj1_lt).mpr (.inr (cycNext_prev hi).symm)
      rcases starRowConvex_row_cases hconv (r i) with h0 | hbot | ⟨kv, hkv⟩
      · exact h0
      · rw [hbot] at ht0; exact Bool.noConfusion ht0
      · rw [hkv] at ht0 ht1
        have hc0 : c i = starEmb kv := of_decide_eq_true ht0
        have hc1 : c j₁ = starEmb kv := of_decide_eq_true ht1
        exact False.elim (hc_ne (hc0.trans hc1.symm))
    -- Every column `c j` (`j < k`) has a `false` entry among `r 0 .. r (k - 1)`, so `c j ≠ 0`
    have hc_ne0 : ∀ j : Nat, j < k → (c j).val ≠ 0 := by
      intro j hj hc0
      have hfc : c j = hubZero d := Fin.ext hc0
      let i₀ := cycNext k (cycNext k j)
      have hj1_lt : cycNext k j < k := cycNext_lt hj
      have hi0_lt : i₀ < k := cycNext_lt hj1_lt
      have hi0_ne_j : i₀ ≠ j := by
        dsimp only [i₀, cycNext]
        by_cases h1 : j + 1 = k
        · simp only [if_pos h1]
          by_cases h2 : 0 + 1 = k <;>
            simp only [if_pos, if_neg, h2, not_false_eq_true] <;> omega
        · simp only [if_neg h1]
          by_cases h2 : j + 1 + 1 = k <;>
            simp only [if_pos, if_neg, h2, not_false_eq_true] <;> omega
      have hi0_ne_nj : i₀ ≠ cycNext k j := by
        dsimp only [i₀]
        generalize hm : cycNext k j = m
        rw [hm] at hj1_lt
        dsimp only [cycNext]
        split <;> omega
      have htrue : A (r i₀) (c j) = true := by rw [hfc]; exact hr0 i₀ hi0_lt
      rcases (hhole.2 i₀ j hi0_lt hj).mp htrue with h1 | h2
      · exact hi0_ne_j h1
      · exact hi0_ne_nj h2
    have hd_pos : 0 < d := by
      have h0 := hc_ne0 0 (by omega)
      have := (c 0).isLt
      omega
    let c' : Nat → Fin d := fun j =>
      if hj : j < k then
        ⟨(c j).val - 1, by have := hc_ne0 j hj; have := (c j).isLt; omega⟩
      else
        ⟨0, hd_pos⟩
    have hemb : ∀ j : Nat, j < k → starEmb (c' j) = c j := by
      intro j hj
      apply Fin.ext
      dsimp only [starEmb, c']
      simp only [dif_pos hj]
      have := hc_ne0 j hj
      omega
    refine hcore k r c' hk ⟨?_, ?_⟩
    · intro i j hij hjk
      obtain ⟨hri, hci⟩ := hhole.1 i j hij hjk
      refine ⟨hri, fun heq => hci ?_⟩
      rw [← hemb i (Nat.lt_trans hij hjk), ← hemb j hjk, heq]
    · intro i j hik hjk
      dsimp only [starLeafCore]
      rw [if_pos (hr0 i hik), hemb j hjk]
      exact hhole.2 i j hik hjk

/-! ## Section 4: Small-Tree Leaf Bounds, `≤ 5`-Column Universality, `max 1 (min m n - 4)` Width,
and the Exact `K_{1, 5}` vs `K_{1, 6}` Star Dichotomy -/

private theorem nodup_finList_local : ∀ n : Nat, (finList n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    simp only [finList, List.nodup_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, _, hx⟩
      exact Fin.succ_ne_zero x hx
    · have hinj : ∀ a b : Fin n, a.succ = b.succ → a = b :=
        fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      have aux : ∀ {l : List (Fin n)}, l.Nodup → (l.map Fin.succ).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.Pairwise.nil
        | cons a as ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          exact ⟨fun ⟨b, hb, hfb⟩ => hnd.1 (hinj b a hfb ▸ hb), ih hnd.2⟩
      exact aux (nodup_finList_local n)

private theorem two_le_length_filter_of_two {α : Type} {p : α → Bool} {u w : α}
    (hne : u ≠ w) (hpu : p u = true) (hpw : p w = true) :
    ∀ {l : List α}, l.Nodup → u ∈ l → w ∈ l → 2 ≤ (l.filter p).length
  | [], _, hu, _ => nomatch hu
  | a :: as, hnd, hu, hw => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hu with rfl | hu_as
    · rcases List.mem_cons.mp hw with rfl | hw_as
      · exact absurd rfl hne
      · have hw_f : w ∈ as.filter p := List.mem_filter.mpr ⟨hw_as, hpw⟩
        have hpos : 1 ≤ (as.filter p).length := List.length_pos_of_mem hw_f
        simp only [List.filter_cons_of_pos hpu, List.length_cons]
        omega
    · rcases List.mem_cons.mp hw with rfl | hw_as
      · have hu_f : u ∈ as.filter p := List.mem_filter.mpr ⟨hu_as, hpu⟩
        have hpos : 1 ≤ (as.filter p).length := List.length_pos_of_mem hu_f
        simp only [List.filter_cons_of_pos hpw, List.length_cons]
        omega
      · have ih := two_le_length_filter_of_two hne hpu hpw hnd.2 hu_as hw_as
        by_cases hpa : p a = true
        · simp only [List.filter_cons_of_pos hpa, List.length_cons]; omega
        · simp only [List.filter_cons_of_neg hpa]; exact ih

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: as => by
    have ih := length_filter_add_not p as
    cases hpa : p a with
    | true =>
      simp only [List.filter, hpa, Bool.not_true, List.length_cons]
      omega
    | false =>
      simp only [List.filter, hpa, Bool.not_false, List.length_cons]
      omega

private theorem two_le_treeDeg_of_two_adj {n : Nat} (t : NPCompleteness.FinRootedTree n)
    {v u w : Fin n} (hne : u ≠ w)
    (hau : treeAdj t v u = true) (haw : treeAdj t v w = true) :
    2 ≤ treeDeg t v :=
  two_le_length_filter_of_two hne hau haw (nodup_finList_local n) (mem_finList u) (mem_finList w)

/-- Every rooted tree on `n ≥ 3` vertices possesses at least one non-leaf (`treeDeg ≠ 1`). -/
theorem exists_nonLeaf_of_three_le {n : Nat} (hn : 3 ≤ n)
    (t : NPCompleteness.FinRootedTree n) :
    ∃ h : Fin n, ¬ isTreeLeaf t h := by
  by_cases hex : ∃ x : Fin n, x ≠ t.root ∧ t.parent x ≠ t.root
  · obtain ⟨x, hx_ne, hu_ne⟩ := hex
    let u := t.parent x
    refine ⟨u, ?_⟩
    have hdx := t.depth_parent x hx_ne
    have hdu := t.depth_parent u hu_ne
    have hxu : x ≠ u := fun h => by
      have hd_eq := congrArg t.depth h; dsimp [u] at hd_eq; omega
    have hpu : t.parent u ≠ u := fun h => by
      have hd_eq := congrArg t.depth h; omega
    have hxp : x ≠ t.parent u := fun h => by
      have hd_eq := congrArg t.depth h
      dsimp [u] at hdu hd_eq
      omega
    have hau : treeAdj t u x = true :=
      decide_eq_true ⟨hxu.symm, .inr rfl⟩
    have hap : treeAdj t u (t.parent u) = true :=
      decide_eq_true ⟨hpu.symm, .inl rfl⟩
    have hdeg := two_le_treeDeg_of_two_adj t hxp hau hap
    dsimp only [isTreeLeaf]
    omega
  · -- Every `x ≠ t.root` has `t.parent x = t.root`; pick two distinct non-root vertices
    refine ⟨t.root, ?_⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let x : Fin n := if t.root.val = 0 then v1 else v0
    let y : Fin n := if t.root.val = 2 then v1 else v2
    have hx_ne : x ≠ t.root := by
      intro h; have hv := congrArg Fin.val h
      dsimp only [x, v0, v1] at hv
      by_cases h0 : t.root.val = 0 <;>
        simp only [if_pos, if_neg, h0, not_false_eq_true] at hv <;> omega
    have hy_ne : y ≠ t.root := by
      intro h; have hv := congrArg Fin.val h
      dsimp only [y, v1, v2] at hv
      by_cases h2 : t.root.val = 2 <;>
        simp only [if_pos, if_neg, h2, not_false_eq_true] at hv <;> omega
    have hxy : x ≠ y := by
      intro h; have hv := congrArg Fin.val h
      dsimp only [x, y, v0, v1, v2] at hv
      by_cases h0 : t.root.val = 0
      · have h2 : t.root.val ≠ 2 := by omega
        simp only [if_pos h0, if_neg h2] at hv; omega
      · by_cases h2 : t.root.val = 2
        · simp only [if_neg h0, if_pos h2] at hv; omega
        · simp only [if_neg h0, if_neg h2] at hv; omega
    have hpx : t.parent x = t.root :=
      Classical.byContradiction fun h => hex ⟨x, hx_ne, h⟩
    have hpy : t.parent y = t.root :=
      Classical.byContradiction fun h => hex ⟨y, hy_ne, h⟩
    have hax : treeAdj t t.root x = true := decide_eq_true ⟨hx_ne.symm, .inr hpx⟩
    have hay : treeAdj t t.root y = true := decide_eq_true ⟨hy_ne.symm, .inr hpy⟩
    have hdeg := two_le_treeDeg_of_two_adj t hxy hax hay
    dsimp only [isTreeLeaf]
    omega

/-- Every rooted tree on `n ≤ 4` vertices has at most `3` leaves (`leafCount t ≤ 3`). -/
theorem tree_le_four_leafCount_le_three {n : Nat} (hn : n ≤ 4)
    (t : NPCompleteness.FinRootedTree n) :
    leafCount t ≤ 3 := by
  have hsum := length_filter_add_not (fun v : Fin n => decide (isTreeLeaf t v)) (finList n)
  rw [length_finList] at hsum
  dsimp only [leafCount]
  by_cases h3 : 3 ≤ n
  · obtain ⟨h, hh⟩ := exists_nonLeaf_of_three_le h3 t
    have hh_mem : h ∈ (finList n).filter (fun v => !decide (isTreeLeaf t v)) := by
      refine List.mem_filter.mpr ⟨mem_finList h, ?_⟩
      simp [hh]
    have hpos : 1 ≤ ((finList n).filter (fun v => !decide (isTreeLeaf t v))).length :=
      List.length_pos_of_mem hh_mem
    omega
  · omega

/-- Every binary matrix with `0` columns satisfies `MatrixChainBags`. -/
private theorem zeroCols_matrixChainBags {nR : Nat} (A : Fin nR → Fin 0 → Bool) :
    MatrixChainBags A := by
  apply (matrixBagWidthLe_one_iff A).mp
  let t1 : FinRootedTree 1 := {
    root := ⟨0, Nat.zero_lt_one⟩
    parent := fun _ => ⟨0, Nat.zero_lt_one⟩
    depth := fun _ => 0
    depth_root := rfl
    parent_root := rfl
    depth_parent := fun x hx => False.elim (hx (Fin.ext (by omega)))
  }
  refine ⟨1, t1, (fun _ _ => true), (fun _ => ⟨0, Nat.zero_lt_one⟩), ?_, ?_, ?_⟩
  · intro _ _
    exact ⟨rfl, fun {_} _ => (root_all_at_tree_root t1).above trivial, fun _ _ _ => rfl⟩
  · intro _ _ _
    exact ⟨⟨0, Nat.zero_lt_one⟩, rfl, rfl⟩
  · intro _
    apply (bagAntichainLe_one_iff (IsIntentOf A) BoolSub (fun _ => true)).mpr
    intro x _ _ _ _ _
    exact .inl (fun c => Fin.elim0 c)

/-- Every chordal-bipartite matrix with `nC ≤ 4` columns (and arbitrary row count `nR`) satisfies
`MatrixChainBags A`. -/
theorem chordalBipartite_le_four_cols_chainBags {nR nC : Nat} (hn : nC ≤ 4)
    {A : Fin nR → Fin nC → Bool} (hcb : ChordalBipartite A) :
    MatrixChainBags A := by
  by_cases hn0 : nC = 0
  · subst hn0
    exact zeroCols_matrixChainBags A
  · have hn1 : 1 ≤ nC := by omega
    obtain ⟨π, σ, hgf⟩ := (chordalBipartite_iff_exists_gammaFree A).mp hcb
    let B := permMatrix A π σ
    let t := gammaColTree hn1 B
    have hconv : IsRowTreeConvex B t := gammaFree_isRowTreeConvex hn1 hgf
    have hleaves : leafCount t ≤ 3 := tree_le_four_leafCount_le_three hn t
    have hcbB : ChordalBipartite B := (chordalBipartite_permMatrix_iff A π σ).mpr hcb
    have hdich := leThreeLeaf_rowTreeConvex_dichotomy B t hconv hleaves
    have hnpMCB : NPCompleteness.MatrixChainBags B :=
      hdich.1.mpr (hdich.2.1.mpr ((npChordalBipartite_iff_piChordalBipartite B).mpr hcbB))
    exact (permMatrix_matrixChainBags_iff A π σ).mp
      ((npMatrixChainBags_iff_piMatrixChainBags B).mp hnpMCB)

/-- Every chordal-bipartite matrix row-tree-convex on `starTree 4` (`K_{1, 4}`, `5` columns)
satisfies `MatrixChainBags` (bootstrapped directly from `chordalBipartite_le_four_cols_chainBags`
via `starLeafCore`). -/
theorem starFour_rowTreeConvex_chordalBipartite_chainBags {nR : Nat}
    {A : Fin nR → Fin 5 → Bool} (hconv : IsRowTreeConvex A (starTree 4))
    (hcb : ChordalBipartite A) :
    MatrixChainBags A := by
  have hcb_core : ChordalBipartite (starLeafCore A) :=
    (starRowConvex_chordalBipartite_iff_leafCore hconv).mp hcb
  have hmcb_core : MatrixChainBags (starLeafCore A) :=
    chordalBipartite_le_four_cols_chainBags (Nat.le_refl 4) hcb_core
  have hw_core : MatrixBagWidthLe (starLeafCore A) 1 :=
    (matrixBagWidthLe_one_iff (starLeafCore A)).mpr hmcb_core
  exact (matrixBagWidthLe_one_iff A).mp
    ((starRowConvex_bagWidth_iff_leafCore (Nat.le_refl 1) hconv).mpr hw_core)

/-- Any subset `U : Fin (d + 1) → Bool` that either contains `hubZero d` or has at most one `true`
coordinate is tree-convex on `starTree d`. -/
theorem isTreeConvexSet_starTree_of_hub_or_subsingleton {d : Nat} {U : Fin (d + 1) → Bool}
    (h : U (hubZero d) = true ∨ ∀ x y : Fin (d + 1), U x = true → U y = true → x = y) :
    IsTreeConvexSet (starTree d) U := by
  rcases h with h0 | hsub
  · right
    refine ⟨(starTree d).root, ⟨h0, fun _ => NPCompleteness.anc_root (starTree d) _, ?_⟩⟩
    intro x y hx _ hyx
    by_cases hy0 : y.val = 0
    · have hfy : y = hubZero d := Fin.ext hy0
      rwa [hfy]
    · have hdy : (starTree d).depth y = 1 := by simp [starTree, hy0]
      have hdx : (starTree d).depth x ≤ 1 := by dsimp [starTree]; split <;> omega
      rcases hyx with ⟨_, hit⟩
      have hdiff : (starTree d).depth x - (starTree d).depth y = 0 := by omega
      rw [hdiff] at hit
      dsimp only [NPCompleteness.iterParent] at hit
      rwa [← hit]
  · by_cases hemp : ∀ v : Fin (d + 1), U v = false
    · exact .inl hemp
    · right
      have hex : ∃ v₀ : Fin (d + 1), U v₀ = true :=
        Classical.byContradiction fun hno => hemp fun v => by
          cases hv : U v with
          | false => rfl
          | true => exact False.elim (hno ⟨v, hv⟩)
      obtain ⟨v₀, hv₀⟩ := hex
      refine ⟨v₀, ⟨hv₀, ?_, ?_⟩⟩
      · intro x hx
        rw [hsub x v₀ hx hv₀]
        exact NPCompleteness.anc_refl (starTree d) v₀
      · intro x y hx hvy hyx
        rw [hsub x v₀ hx hv₀] at hyx
        have hdv : (starTree d).depth v₀ = (starTree d).depth y :=
          Nat.le_antisymm hvy.1 hyx.1
        have hdiff : (starTree d).depth y - (starTree d).depth v₀ = 0 := by omega
        have hit := hvy.2
        rw [hdiff] at hit
        dsimp only [NPCompleteness.iterParent] at hit
        rwa [hit]

private theorem iterParent_parent_comm {n : Nat} (t : NPCompleteness.FinRootedTree n) :
    ∀ (s : Nat) (x : Fin n),
      t.parent (NPCompleteness.iterParent t s x) =
        NPCompleteness.iterParent t s (t.parent x)
  | 0, _ => rfl
  | s + 1, x => iterParent_parent_comm t s (t.parent x)

/-- In any rooted tree `t : FinRootedTree n` (`n ≥ 3`) with a unique non-leaf `h` (`∀ v ≠ h,
isTreeLeaf t v`), no edge `{z, p}` with `t.parent z = p` and `z ≠ t.root` can avoid `h`: at least
one of `z, p` has degree `≥ 2`. -/
private theorem no_leaf_leaf_edge_of_three_le {n : Nat} (hn : 3 ≤ n)
    (t : NPCompleteness.FinRootedTree n) {z : Fin n} (hz_ne : z ≠ t.root) :
    ¬ isTreeLeaf t z ∨ ¬ isTreeLeaf t (t.parent z) := by
  let p := t.parent z
  have hdz := t.depth_parent z hz_ne
  have hzp : z ≠ p := fun h => by
    have hd_eq := congrArg t.depth h; dsimp [p] at hd_eq; omega
  by_cases hp_ne : p ≠ t.root
  · right
    have hdp := t.depth_parent p hp_ne
    have hpp : t.parent p ≠ p := fun h => by
      have hd_eq := congrArg t.depth h; omega
    have hz_ne_pp : z ≠ t.parent p := fun h => by
      have hd_eq := congrArg t.depth h
      dsimp [p] at hdp hdz hd_eq
      omega
    have haz : treeAdj t p z = true := decide_eq_true ⟨hzp.symm, .inr rfl⟩
    have hap : treeAdj t p (t.parent p) = true := decide_eq_true ⟨hpp.symm, .inl rfl⟩
    have hdeg := two_le_treeDeg_of_two_adj t hz_ne_pp haz hap
    dsimp only [isTreeLeaf, p] at hdeg ⊢
    omega
  · have hp_eq : p = t.root := Classical.not_not.mp hp_ne
    -- Pick a third vertex `w` distinct from `t.root` and `z`
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let w : Fin n :=
      if t.root.val ≠ 0 ∧ z.val ≠ 0 then v0
      else if t.root.val ≠ 1 ∧ z.val ≠ 1 then v1
      else v2
    have hzr : z.val ≠ t.root.val := fun hr => hzp (hp_eq ▸ Fin.ext hr)
    have hw_ne_root : w ≠ t.root := by
      intro h; have hv := congrArg Fin.val h
      dsimp only [w, v0, v1, v2] at hv
      by_cases h0 : t.root.val ≠ 0 ∧ z.val ≠ 0
      · simp only [if_pos h0] at hv; omega
      · by_cases h1 : t.root.val ≠ 1 ∧ z.val ≠ 1
        · simp only [if_neg h0, if_pos h1] at hv; omega
        · simp only [if_neg h0, if_neg h1] at hv; omega
    have hw_ne_z : w ≠ z := by
      intro h; have hv := congrArg Fin.val h
      dsimp only [w, v0, v1, v2] at hv
      by_cases h0 : t.root.val ≠ 0 ∧ z.val ≠ 0
      · simp only [if_pos h0] at hv; omega
      · by_cases h1 : t.root.val ≠ 1 ∧ z.val ≠ 1
        · simp only [if_neg h0, if_pos h1] at hv; omega
        · simp only [if_neg h0, if_neg h1] at hv; omega
    have hdw_pos : 1 ≤ t.depth w := by
      have := t.depth_parent w hw_ne_root; omega
    -- Walk up from `w` to depth `1` (`c` is a child of `t.root` on the path to `w`)
    let c := NPCompleteness.iterParent t (t.depth w - 1) w
    have hdc : t.depth c = 1 := by
      dsimp only [c]
      rw [NPCompleteness.depth_iterParent]
      omega
    have hc_ne_root : c ≠ t.root := fun h => by
      rw [h, t.depth_root] at hdc; omega
    have hpc_depth : t.depth (t.parent c) = 0 := by
      have := t.depth_parent c hc_ne_root; omega
    have hpc_eq : t.parent c = t.root :=
      NPCompleteness.eq_root_of_depth_zero t hpc_depth
    by_cases hcz : c = z
    · -- Then `w` is a proper descendant of `z` (`depth w ≥ 2`), giving a child `w'` of `z`
      left
      have hdw_ge2 : 2 ≤ t.depth w := by
        by_cases h1 : t.depth w = 1
        · have h0 : t.depth w - 1 = 0 := by omega
          have hcw : c = w := by dsimp [c]; rw [h0]; rfl
          exact False.elim (hw_ne_z (hcw.symm.trans hcz))
        · omega
      let w' := NPCompleteness.iterParent t (t.depth w - 2) w
      have hdw' : t.depth w' = 2 := by
        dsimp only [w']
        rw [NPCompleteness.depth_iterParent]; omega
      have hw'_ne_root : w' ≠ t.root := fun h => by
        rw [h, t.depth_root] at hdw'; omega
      have hpw' : t.parent w' = z := by
        rw [← hcz]
        dsimp only [c, w']
        have hstep : t.depth w - 1 = (t.depth w - 2) + 1 := by omega
        rw [hstep]
        dsimp only [NPCompleteness.iterParent]
        exact iterParent_parent_comm t (t.depth w - 2) w
      have hw'_ne_z : w' ≠ z := fun h => by
        rw [← hcz] at h
        have hd_eq := congrArg t.depth h; omega
      have hw'_ne_p : w' ≠ p := fun h => by
        rw [hp_eq] at h; exact hw'_ne_root h
      have haz_p : treeAdj t z p = true := decide_eq_true ⟨hzp, .inl rfl⟩
      have haz_w' : treeAdj t z w' = true := decide_eq_true ⟨hw'_ne_z.symm, .inr hpw'⟩
      have hdeg := two_le_treeDeg_of_two_adj t hw'_ne_p.symm haz_p haz_w'
      dsimp only [isTreeLeaf]
      omega
    · -- `c ≠ z` are two distinct children of `p = t.root`
      right
      change ¬ isTreeLeaf t p
      rw [hp_eq]
      have haz : treeAdj t t.root z = true :=
        decide_eq_true ⟨hz_ne.symm, .inr hp_eq⟩
      have hac : treeAdj t t.root c = true :=
        decide_eq_true ⟨hc_ne_root.symm, .inr hpc_eq⟩
      have hdeg := two_le_treeDeg_of_two_adj t (Ne.symm hcz) haz hac
      dsimp only [isTreeLeaf]
      omega

/-- In any rooted tree `t : FinRootedTree n` (`n ≥ 3`) where `h` is the unique non-leaf, every
`t`-convex subset avoiding `h` has at most one `true` element. -/
theorem unique_nonLeaf_subtree_avoiding_subsingleton {n : Nat} (hn : 3 ≤ n)
    (t : NPCompleteness.FinRootedTree n) {h : Fin n}
    (huniq : ∀ v : Fin n, v ≠ h → isTreeLeaf t v)
    {S : Fin n → Bool} (hconv : IsTreeConvexSet t S) (hSh : S h = false) :
    ∀ x y : Fin n, S x = true → S y = true → x = y := by
  intro x y hx hy
  rcases hconv with hemp | ⟨r, hroot⟩
  · rw [hemp x] at hx; exact Bool.noConfusion hx
  · -- Show every `z` with `S z = true` equals `r`
    have heq_r : ∀ z : Fin n, S z = true → z = r := by
      intro z hz
      by_cases hzr : z = r
      · exact hzr
      · exfalso
        have hanc_rz := hroot.above hz
        have hdz_gt : t.depth r < t.depth z := by
          by_cases hle : t.depth z ≤ t.depth r
          · have h0 : t.depth z - t.depth r = 0 := by omega
            have hit := hanc_rz.2
            rw [h0] at hit
            exact absurd hit hzr
          · omega
        have hz_ne_root : z ≠ t.root := fun h0 => by
          rw [h0, t.depth_root] at hdz_gt; omega
        have hdz_par := t.depth_parent z hz_ne_root
        have hanc_rp : NPCompleteness.anc t r (t.parent z) :=
          NPCompleteness.anc_along t hanc_rz (NPCompleteness.anc_parent t z) (by omega)
        have hSp : S (t.parent z) = true :=
          hroot.path hz hanc_rp (NPCompleteness.anc_parent t z)
        have hz_ne_h : z ≠ h := fun hh => by rw [hh, hSh] at hz; exact Bool.noConfusion hz
        have hp_ne_h : t.parent z ≠ h := fun hh => by rw [hh, hSh] at hSp; exact Bool.noConfusion hSp
        rcases no_leaf_leaf_edge_of_three_le hn t hz_ne_root with hnl_z | hnl_p
        · exact hnl_z (huniq z hz_ne_h)
        · exact hnl_p (huniq (t.parent z) hp_ne_h)
    exact (heq_r x hx).trans (heq_r y hy).symm

/-- **5-Vertex Rooted-Tree Dichotomy (`tree_five_leafCount_le_three_or_uniqueNonLeaf`)**:
Every 5-vertex rooted tree `t : FinRootedTree 5` either has `leafCount t ≤ 3` or has a unique
non-leaf `h : Fin 5` (`∀ v ≠ h, isTreeLeaf t v`, i.e., `t` is undirected-isomorphic to `K_{1, 4}`). -/
theorem tree_five_leafCount_le_three_or_uniqueNonLeaf
    (t : NPCompleteness.FinRootedTree 5) :
    leafCount t ≤ 3 ∨ ∃ h : Fin 5, ∀ v : Fin 5, v ≠ h → isTreeLeaf t v := by
  let nonLeaves := (finList 5).filter (fun v : Fin 5 => !decide (isTreeLeaf t v))
  have hsum := length_filter_add_not (fun v : Fin 5 => decide (isTreeLeaf t v)) (finList 5)
  rw [length_finList] at hsum
  by_cases hge2 : 2 ≤ nonLeaves.length
  · left
    dsimp only [leafCount]
    dsimp only [nonLeaves] at hge2
    omega
  · right
    obtain ⟨h, hh⟩ := exists_nonLeaf_of_three_le (by omega) t
    refine ⟨h, fun v hv => ?_⟩
    exact Classical.byContradiction fun hnv => by
      have hh_ok : (!decide (isTreeLeaf t h)) = true := by simp [hh]
      have hv_ok : (!decide (isTreeLeaf t v)) = true := by simp [hnv]
      have h2 := two_le_length_filter_of_two (p := fun x => !decide (isTreeLeaf t x))
        hv.symm hh_ok hv_ok (nodup_finList_local 5) (mem_finList h) (mem_finList v)
      exact hge2 h2

/-- **Unbounded-Row Five-Column Universality (`chordalBipartite_le_five_cols_chainBags`)**:
Every chordal-bipartite matrix `A : Fin nR → Fin nC → Bool` with `nC ≤ 5` columns (and **arbitrary
unbounded** row count `nR : Nat`) satisfies `MatrixChainBags A` (`w(A) = 1`). -/
theorem chordalBipartite_le_five_cols_chainBags {nR nC : Nat} (hn : nC ≤ 5)
    {A : Fin nR → Fin nC → Bool} (hcb : ChordalBipartite A) :
    MatrixChainBags A := by
  by_cases hn4 : nC ≤ 4
  · exact chordalBipartite_le_four_cols_chainBags hn4 hcb
  · have hn5 : nC = 5 := by omega
    subst hn5
    obtain ⟨π, σ, hgf⟩ := (chordalBipartite_iff_exists_gammaFree A).mp hcb
    let B := permMatrix A π σ
    let t := gammaColTree (by omega) B
    have hconvB : IsRowTreeConvex B t := gammaFree_isRowTreeConvex (by omega) hgf
    have hcbB : ChordalBipartite B := (chordalBipartite_permMatrix_iff A π σ).mpr hcb
    rcases tree_five_leafCount_le_three_or_uniqueNonLeaf t with hle3 | ⟨h, huniq⟩
    · have hdich := leThreeLeaf_rowTreeConvex_dichotomy B t hconvB hle3
      have hnpMCB : NPCompleteness.MatrixChainBags B :=
        hdich.1.mpr (hdich.2.1.mpr ((npChordalBipartite_iff_piChordalBipartite B).mpr hcbB))
      exact (permMatrix_matrixChainBags_iff A π σ).mp
        ((npMatrixChainBags_iff_piMatrixChainBags B).mp hnpMCB)
    · -- Swap `0` and `h` so `B'` is row-tree-convex on `starTree 4`!
      let τ := swapFin (hubZero 4) h
      let B' := permMatrix B (FinPerm.refl nR) τ
      have hconvB' : IsRowTreeConvex B' (starTree 4) := by
        intro i
        apply isTreeConvexSet_starTree_of_hub_or_subsingleton
        by_cases hB0 : B' i (hubZero 4) = true
        · exact .inl hB0
        · right
          have hBh : B i h = false := by
            have heq : B' i (hubZero 4) = B i h := by
              dsimp only [B', permMatrix, FinPerm.refl, id, τ, swapFin]
              rw [if_pos rfl]
            rw [heq] at hB0
            cases hval : B i h with
            | false => rfl
            | true => exact False.elim (hB0 hval)
          have hsub := unique_nonLeaf_subtree_avoiding_subsingleton (by omega) t huniq
            (hconvB i) hBh
          intro x y hx hy
          have hsub_xy : τ.toFun x = τ.toFun y := hsub (τ.toFun x) (τ.toFun y) hx hy
          rw [← τ.left_inv x, ← τ.left_inv y, hsub_xy]
      have hcbB' : ChordalBipartite B' :=
        (chordalBipartite_permMatrix_iff B (FinPerm.refl nR) τ).mpr hcbB
      have hmcbB' : MatrixChainBags B' :=
        starFour_rowTreeConvex_chordalBipartite_chainBags hconvB' hcbB'
      have hmcbB : MatrixChainBags B :=
        (permMatrix_matrixChainBags_iff B (FinPerm.refl nR) τ).mp hmcbB'
      exact (permMatrix_matrixChainBags_iff A π σ).mp hmcbB

/-- **Unbounded-Column Five-Row Universality (`chordalBipartite_le_five_rows_chainBags`)**:
Every chordal-bipartite matrix `A : Fin nR → Fin nC → Bool` with `nR ≤ 5` rows (and **arbitrary
unbounded** column count `nC : Nat`) satisfies `MatrixChainBags A` (`w(A) = 1`). -/
theorem chordalBipartite_le_five_rows_chainBags {nR nC : Nat} (hm : nR ≤ 5)
    {A : Fin nR → Fin nC → Bool} (hcb : ChordalBipartite A) :
    MatrixChainBags A := by
  apply (matrixChainBags_transpose_iff A).mp
  refine chordalBipartite_le_five_cols_chainBags hm ?_
  rw [← npChordalBipartite_iff_piChordalBipartite] at hcb ⊢
  exact (chordalBipartite_transpose_iff A).mpr hcb

/-! ### Sharp Universal Small-Side Bag-Width Bound `max 1 (min nR nC - 4)` -/

private def skipColIdx {k : Nat} (v₀ : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.val < v₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private theorem skipColIdx_ne {k : Nat} (v₀ : Fin (k + 1)) (j : Fin k) :
    skipColIdx v₀ j ≠ v₀ := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [skipColIdx] at hv
  by_cases hlt : j.val < v₀.val <;>
    simp only [if_pos, if_neg, hlt, not_false_eq_true] at hv <;> omega

private theorem skipColIdx_inj {k : Nat} (v₀ : Fin (k + 1)) {j₁ j₂ : Fin k}
    (heq : skipColIdx v₀ j₁ = skipColIdx v₀ j₂) : j₁ = j₂ := by
  have hv := congrArg Fin.val heq
  dsimp only [skipColIdx] at hv
  by_cases h1 : j₁.val < v₀.val <;> by_cases h2 : j₂.val < v₀.val <;>
    simp only [if_pos, if_neg, h1, h2, not_false_eq_true] at hv <;>
    exact Fin.ext (by omega)

private theorem skipColIdx_surj {k : Nat} (v₀ : Fin (k + 1)) (c : Fin (k + 1)) :
    c = v₀ ∨ ∃ j : Fin k, skipColIdx v₀ j = c := by
  by_cases hc : c.val = v₀.val
  · exact .inl (Fin.ext hc)
  · right
    by_cases hlt : c.val < v₀.val
    · refine ⟨⟨c.val, by have := v₀.isLt; omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [skipColIdx]
      simp only [if_pos hlt]
    · refine ⟨⟨c.val - 1, by have := c.isLt; omega⟩, ?_⟩
      apply Fin.ext
      have hnlt : ¬ (c.val - 1) < v₀.val := by omega
      dsimp only [skipColIdx]
      simp only [if_neg hnlt]
      omega

private theorem deleteCol_chordalBipartite {nR k : Nat} {A : Fin nR → Fin (k + 1) → Bool}
    (hcb : ChordalBipartite A) (v₀ : Fin (k + 1)) :
    ChordalBipartite (fun i j => A i (skipColIdx v₀ j)) := by
  intro m r c hm hhole
  refine hcb m r (fun j => skipColIdx v₀ (c j)) hm ⟨?_, ?_⟩
  · intro i j hij hjm
    obtain ⟨hri, hci⟩ := hhole.1 i j hij hjm
    exact ⟨hri, fun heq => hci (skipColIdx_inj v₀ heq)⟩
  · intro i j him hjm
    exact hhole.2 i j him hjm

/-- Column-side nest-point elimination bound: every chordal-bipartite `nR × nC` matrix satisfies
`MatrixBagWidthLe A (max 1 (nC - 4))`. -/
theorem chordalBipartite_bagWidth_le_cols_sub_four :
    ∀ {nC nR : Nat} {A : Fin nR → Fin nC → Bool},
      ChordalBipartite A → MatrixBagWidthLe A (max 1 (nC - 4))
  | 0, _, A, hcb => by
    have hmax : max 1 (0 - 4) = 1 := rfl
    rw [hmax]
    exact (matrixBagWidthLe_one_iff A).mpr (chordalBipartite_le_five_cols_chainBags (by omega) hcb)
  | k + 1, nR, A, hcb => by
    by_cases hk4 : k ≤ 4
    · have hmax : max 1 ((k + 1) - 4) = 1 := by omega
      rw [hmax]
      exact (matrixBagWidthLe_one_iff A).mpr
        (chordalBipartite_le_five_cols_chainBags (by omega) hcb)
    · obtain ⟨v₀, hnest⟩ := chordalBipartite_exists_colNestPoint (Nat.succ_pos k) hcb
      have hcb' := deleteCol_chordalBipartite hcb v₀
      have ih := @chordalBipartite_bagWidth_le_cols_sub_four k nR
        (fun i j => A i (skipColIdx v₀ j)) hcb'
      have hstep := nestPoint_matrixBagWidthLe_succ hnest (skipColIdx v₀)
        (skipColIdx_ne v₀) (skipColIdx_surj v₀) ih
      have heq_w : max 1 (k - 4) + 1 = max 1 ((k + 1) - 4) := by omega
      rwa [heq_w] at hstep

/-- **Sharp Universal Small-Side Bag-Width Bound (`chordalBipartite_bagWidth_le_min_sub_four`)**:
Every chordal-bipartite matrix `A : Fin nR → Fin nC → Bool` satisfies
`MatrixBagWidthLe A (max 1 (min nR nC - 4))` (sharp at `6 × 6` where `gammaFreeWitness6` achieves
`w = 2 = max 1 (6 - 4)`). -/
theorem chordalBipartite_bagWidth_le_min_sub_four {nR nC : Nat}
    {A : Fin nR → Fin nC → Bool} (hcb : ChordalBipartite A) :
    MatrixBagWidthLe A (max 1 (min nR nC - 4)) := by
  by_cases hle : nR ≤ nC
  · have hmin : min nR nC = nR := Nat.min_eq_left hle
    rw [hmin]
    apply (matrixBagWidthLe_transpose_iff A _).mpr
    apply chordalBipartite_bagWidth_le_cols_sub_four
    rw [← npChordalBipartite_iff_piChordalBipartite] at hcb ⊢
    exact (chordalBipartite_transpose_iff A).mpr hcb
  · have hmin : min nR nC = nC := Nat.min_eq_right (by omega)
    rw [hmin]
    exact chordalBipartite_bagWidth_le_cols_sub_four hcb

/-! ### Exact `K_{1, 5}` vs `K_{1, 6}` Pure-Star Phase Transition -/

/-- **Pure-Star `d ≤ 5` Universality (`starLeFive_rowTreeConvex_chordalBipartite_chainBags`)**:
Whereas general `4`-leaf trees (`S_{2, 2}`) already fail chain-bag decomposability on
chordal-bipartite matrices (`gammaFreeWitness6`), on **pure stars** `starTree d` (`K_{1, d}`),
**every** chordal-bipartite row-`starTree d`-convex matrix `A : Fin nR → Fin (d + 1) → Bool`
(for **all** `d ≤ 5`, i.e., up to `6` columns and unbounded `nR`) satisfies `MatrixChainBags A`. -/
theorem starLeFive_rowTreeConvex_chordalBipartite_chainBags {nR d : Nat} (hd : d ≤ 5)
    {A : Fin nR → Fin (d + 1) → Bool} (hconv : IsRowTreeConvex A (starTree d))
    (hcb : ChordalBipartite A) :
    MatrixChainBags A := by
  have hcb_core : ChordalBipartite (starLeafCore A) :=
    (starRowConvex_chordalBipartite_iff_leafCore hconv).mp hcb
  have hmcb_core : MatrixChainBags (starLeafCore A) :=
    chordalBipartite_le_five_cols_chainBags hd hcb_core
  have hw_core : MatrixBagWidthLe (starLeafCore A) 1 :=
    (matrixBagWidthLe_one_iff (starLeafCore A)).mpr hmcb_core
  exact (matrixBagWidthLe_one_iff A).mp
    ((starRowConvex_bagWidth_iff_leafCore (Nat.le_refl 1) hconv).mpr hw_core)

/-- Column-star dual: every chordal-bipartite column-`starTree d`-convex matrix (`d ≤ 5`) satisfies
`MatrixChainBags`. -/
theorem starLeFive_colTreeConvex_chordalBipartite_chainBags {d nC : Nat} (hd : d ≤ 5)
    {A : Fin (d + 1) → Fin nC → Bool} (hconv : IsColTreeConvex A (starTree d))
    (hcb : ChordalBipartite A) :
    MatrixChainBags A := by
  apply (matrixChainBags_transpose_iff A).mp
  refine starLeFive_rowTreeConvex_chordalBipartite_chainBags hd hconv ?_
  rw [← npChordalBipartite_iff_piChordalBipartite] at hcb ⊢
  exact (chordalBipartite_transpose_iff A).mpr hcb

/-- **Exact `K_{1, 5}` vs `K_{1, 6}` Pure-Star Dichotomy (`pureStar_six_leaf_sharpness`)**:
At `d = 6` (`starTree 6`, `7 × 7`), `biStarLift gammaFreeWitness6` is simultaneously bitree-convex
on `(starTree 6, starTree 6)` (`leafCount (starTree 6) = 6`), chordal bipartite, and has exact
antichain bag-width `2` (`¬ MatrixChainBags`). -/
theorem pureStar_six_leaf_sharpness :
    IsBitreeConvex (biStarLift gammaFreeWitness6) (starTree 6) (starTree 6) ∧
    leafCount (starTree 6) = 6 ∧
    ChordalBipartite (biStarLift gammaFreeWitness6) ∧
    MatrixBagWidthLe (biStarLift gammaFreeWitness6) 2 ∧
    ¬ MatrixChainBags (biStarLift gammaFreeWitness6) := by
  have hw6 := gammaFreeWitness6_exact_bagWidth_two
  have hcb6 : ChordalBipartite gammaFreeWitness6 :=
    (npChordalBipartite_iff_piChordalBipartite gammaFreeWitness6).mp
      (NPCompleteness.chordalBipartite_of_gammaFree gammaFreeWitness6_isGammaFree)
  refine ⟨biStarLift_bitreeConvex gammaFreeWitness6,
    leafCount_starTree (by omega),
    (biStarLift_chordalBipartite_iff gammaFreeWitness6).mpr hcb6,
    (biStarLift_matrixBagWidthLe_iff gammaFreeWitness6 2).mpr hw6.1,
    fun hmcb => hw6.2 ((biStarLift_matrixBagWidthLe_iff gammaFreeWitness6 1).mp
      ((matrixBagWidthLe_one_iff _).mpr hmcb))⟩


#print axioms exists_doublyLexical_perm
#print axioms chordalBipartite_iff_exists_gammaFree
#print axioms chordalBipartite_exists_bitreeConvex
#print axioms chordalBipartite_exists_colNestPoint
#print axioms starRowConvex_bagWidth_iff_leafCore
#print axioms starRowConvex_chordalBipartite_iff_leafCore
#print axioms chordalBipartite_le_five_cols_chainBags
#print axioms chordalBipartite_le_five_rows_chainBags
#print axioms chordalBipartite_bagWidth_le_min_sub_four
#print axioms starLeFive_rowTreeConvex_chordalBipartite_chainBags
#print axioms starLeFive_colTreeConvex_chordalBipartite_chainBags
#print axioms pureStar_six_leaf_sharpness

end ChainBags.DoublyLexicalStars
