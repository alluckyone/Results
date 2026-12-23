/-
Theorem 13 of the README (one window suffices), sufficiency half, for every pair `a, b`.

A window is an injective sequence `f 0, ..., f (len - 1)` of residues modulo `a + b` with
`f (p + 1) = f p + a`, of odd length.  Its odd places form `R` and its even places `N`; adding or
subtracting `a` moves to a neighbouring place, so `N ⊇ R ± a` and Theorem 12 applies.  The vertex
count `|P| - |M|` is the alternating sum of the multiplicities of the window's residues below `n`
(`not_hamiltonian_of_window`).  `mult_eq` evaluates a multiplicity for `n = Q (a + b) + s`.
Injectivity is a hypothesis: core Lean has no `Nat.Coprime`, and applications prove it directly.
-/
import ResidueFamiliesGeneral

namespace TwoJump

/-- The number of `x < n` with `x % L = v`. -/
def mult (L n v : Nat) : Int := lsum (fun x => if x % L = v then 1 else 0) (List.range n)

/-- `+1` at odd places of a window, `-1` at even places. -/
def sgn (p : Nat) : Int := if p % 2 = 1 then 1 else -1

/-- The residues at odd (`winR`) and even (`winN`) places of the window `f 0, ..., f (len-1)`. -/
def winR (f : Nat → Nat) (len v : Nat) : Bool := decide (∃ p, p < len ∧ p % 2 = 1 ∧ f p = v)
def winN (f : Nat → Nat) (len v : Nat) : Bool := decide (∃ p, p < len ∧ p % 2 = 0 ∧ f p = v)

theorem lsum_zero_fun (l : List Nat) : lsum (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [lsum, ih]; rfl

theorem lsum_add_fun (f g : Nat → Int) (l : List Nat) :
    lsum (fun x => f x + g x) l = lsum f l + lsum g l := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => simp only [lsum, ih]; omega

theorem lsum_const_mul (c : Int) (g : Nat → Int) (l : List Nat) :
    lsum (fun x => c * g x) l = c * lsum g l := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => simp only [lsum, ih]; rw [Int.mul_add]

theorem lsum_swap (g : Nat → Nat → Int) (X P : List Nat) :
    lsum (fun x => lsum (fun p => g x p) P) X = lsum (fun p => lsum (fun x => g x p) X) P := by
  induction X with
  | nil => simp only [lsum]; exact (lsum_zero_fun P).symm
  | cons x X ih =>
    simp only [lsum]
    rw [ih, ← lsum_add_fun]

/-- A predicate that holds at most once below `len` contributes at most one. -/
theorem lsum_unique (P : Nat → Prop) [DecidablePred P] :
    ∀ len, (∀ p q, p < len → q < len → P p → P q → p = q) →
      lsum (fun p => if P p then 1 else 0) (List.range len) =
        if (∃ p, p < len ∧ P p) then 1 else 0 := by
  intro len
  induction len with
  | zero => intro _; simp [lsum]
  | succ k ih =>
    intro hu
    rw [List.range_succ, lsum_append, ih (fun p q hp hq => hu p q (by omega) (by omega))]
    simp only [lsum]
    by_cases hk : P k
    · have hnone : ¬ ∃ p, p < k ∧ P p := fun ⟨p, hp, hP⟩ => by
        have := hu p k (by omega) (by omega) hP hk; omega
      have hsome : ∃ p, p < k + 1 ∧ P p := ⟨k, by omega, hk⟩
      rw [if_neg hnone, if_pos hk, if_pos hsome]; rfl
    · by_cases hex : ∃ p, p < k ∧ P p
      · have hsome : ∃ p, p < k + 1 ∧ P p := by
          obtain ⟨p, hp, hP⟩ := hex; exact ⟨p, by omega, hP⟩
        rw [if_pos hex, if_neg hk, if_pos hsome]; rfl
      · have hnone : ¬ ∃ p, p < k + 1 ∧ P p := fun ⟨p, hp, hP⟩ => by
          by_cases h : p = k
          · subst h; exact hk hP
          · exact hex ⟨p, by omega, hP⟩
        rw [if_neg hex, if_neg hk, if_neg hnone]; rfl

/-- At a residue `v`, the weight `[R] - [N]` is the signed count of the window places holding `v`. -/
theorem win_point (f : Nat → Nat) (len v : Nat)
    (hinj : ∀ p, p < len → ∀ q, q < len → f p = f q → p = q) :
    (if winR f len v = true then (1 : Int) else 0) - (if winN f len v = true then 1 else 0) =
      lsum (fun p => sgn p * (if v = f p then 1 else 0)) (List.range len) := by
  rw [lsum_congr_range _ (fun p => (if p % 2 = 1 ∧ f p = v then 1 else 0) -
      (if p % 2 = 0 ∧ f p = v then 1 else 0)) len (fun p _ => by
        unfold sgn; by_cases h1 : p % 2 = 1 <;> by_cases h2 : v = f p <;> simp [h1, h2] <;> omega),
    lsum_sub_fun,
    lsum_unique (fun p => p % 2 = 1 ∧ f p = v) len
      (fun p q hp hq h1 h2 => hinj p hp q hq (h1.2.trans h2.2.symm)),
    lsum_unique (fun p => p % 2 = 0 ∧ f p = v) len
      (fun p q hp hq h1 h2 => hinj p hp q hq (h1.2.trans h2.2.symm))]
  unfold winR winN
  simp only [decide_eq_true_eq]

/-- **Theorem 13, sufficiency.** Let `f 0, ..., f (len-1)` be an injective window of odd length
`≥ 3` along `x ↦ x + a` modulo `a + b`.  If the alternating sum of the multiplicities of its
residues below `n` (`+` at odd places) is nonnegative, and some vertex `u < n` lies outside the
window, then `T_n(a,b)` has no Hamiltonian cycle. -/
theorem not_hamiltonian_of_window (a b n len u : Nat) (f : Nat → Nat) (ha : 0 < a)
    (hlt : ∀ p, p < len → f p < a + b)
    (hstep : ∀ p, p < len - 1 → f (p + 1) = (f p + a) % (a + b))
    (hinj : ∀ p, p < len → ∀ q, q < len → f p = f q → p = q)
    (hodd : len % 2 = 1) (h3 : 3 ≤ len) (hp : f 1 < n)
    (hu : u < n) (hout : ∀ p, p < len → f p ≠ u % (a + b))
    (hcount : 0 ≤ lsum (fun p => sgn p * mult (a + b) n (f p)) (List.range len)) :
    ¬ Hamiltonian a b n := by
  have hL : 0 < a + b := by omega
  refine not_hamiltonian_of_residues a b n (winR f len) (winN f len) (f 1) u ha
    ?_ ?_ ?_ ?_ hp ?_ hu ?_ ?_
  · intro r _ hR
    unfold winR at hR; unfold winN
    simp only [decide_eq_true_eq] at hR
    simp only [decide_eq_false_iff_not]
    rintro ⟨q, hq, hq2, hfq⟩
    obtain ⟨p, hp, hp2, hfp⟩ := hR
    have := hinj p hp q hq (hfp.trans hfq.symm)
    omega
  · intro r _ hR
    unfold winR at hR; unfold winN
    simp only [decide_eq_true_eq] at hR ⊢
    obtain ⟨p, hp, hp2, hfp⟩ := hR
    have hp1 : p + 1 < len := by omega
    exact ⟨p + 1, hp1, by omega, by rw [hstep p (by omega), hfp]⟩
  · intro r _ hR
    unfold winR at hR; unfold winN
    simp only [decide_eq_true_eq] at hR ⊢
    obtain ⟨p, hp, hp2, hfp⟩ := hR
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    refine ⟨q, by omega, by omega, ?_⟩
    rw [← hfp, hstep q (by omega), Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right,
      Nat.mod_eq_of_lt (hlt q (by omega))]
  · show 0 ≤ lsum (fun x => (if winR f len (x % (a + b)) = true then (1 : Int) else 0) -
      (if winN f len (x % (a + b)) = true then 1 else 0)) (List.range n)
    rw [lsum_congr_range _ (fun x => lsum (fun p => sgn p * (if x % (a + b) = f p then 1 else 0))
      (List.range len)) n (fun x _ => win_point f len (x % (a + b)) hinj), lsum_swap,
      lsum_congr_range _ (fun p => sgn p * mult (a + b) n (f p)) len
        (fun p _ => lsum_const_mul (sgn p) _ _)]
    exact hcount
  · unfold winR; simp only [decide_eq_true_eq]
    exact ⟨1, by omega, rfl, (Nat.mod_eq_of_lt (hlt 1 (by omega))).symm⟩
  · unfold winR; simp only [decide_eq_false_iff_not]
    rintro ⟨p, hp, _, hfp⟩; exact hout p hp hfp
  · unfold winN; simp only [decide_eq_false_iff_not]
    rintro ⟨p, hp, _, hfp⟩; exact hout p hp hfp

/-- Multiplicities for `n = Q (a + b) + s`. -/
theorem mult_eq (L n Q s v : Nat) (hs : s ≤ L) (hv : v < L) (hn : n = L * Q + s) :
    mult L n v = (Q : Int) + (if v < s then 1 else 0) := by
  unfold mult
  rw [hn]
  have h := lsum_periodic (fun c => if c = v then 1 else 0) L s hs Q
  simp only at h
  have e : ∀ k, lsum (fun c => if c = v then (1 : Int) else 0) (List.range k) =
      lsum (fun c => if v ≤ c ∧ c ≤ v then 1 else 0) (List.range k) := fun k =>
    lsum_congr_range _ _ k (fun c _ => by
      by_cases h : c = v
      · simp [h]
      · rw [if_neg h, if_neg (by omega)])
  rw [h, e, e, count_interval v v L 1 (by omega) (by omega)]
  by_cases hvs : v < s
  · rw [count_interval v v s 1 (by omega) (by omega), if_pos hvs]; omega
  · rw [count_interval v v s 0 (by omega) (by omega), if_neg hvs]; omega

/-- Theorem 11's smallest gap order again: `T_26(3,8)` from the window `9, 1, 4, 7, 10, 2, 5`. -/
theorem window_example : ¬ Hamiltonian 3 8 26 :=
  not_hamiltonian_of_window 3 8 26 7 0 (fun p => (9 + 3 * p) % 11) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end TwoJump

#print axioms TwoJump.not_hamiltonian_of_window
#print axioms TwoJump.window_example
