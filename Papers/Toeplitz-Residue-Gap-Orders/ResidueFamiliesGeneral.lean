/-
Theorem 17 of the README in Lean, for every parameter choice.

For `a ≥ 2`, `m ≥ 1`, `e = ±1`, `b = 2am + a + e` and `1 ≤ q ≤ a - 1`, the order
`n = (q+1)b + (q-1)(a+e)` equals `q(a+b) + s` with `s = 2am + eq`.  The residue sets of the README
(`R` and `N = R ± a` modulo `L = a + b`, both unions of blocks of length `q` along `r mod 2a`) satisfy
the hypotheses of `not_hamiltonian_of_residues`:

* `R` and `N` are disjoint and `N ⊇ R ± a`, by writing `r = 2a·j + c`;
* the vertex count is `q (|R| - |N|) + (|R ∩ [0,s)| - |N ∩ [0,s)|) = q·(-1) + q = 0`, by a periodic
  sum lemma (`lsum_periodic`) and interval counts (`count_blk`, `count_interval`).

This replaces the 84 instances of ResidueFamilies.lean (kept as a check of families.py) by
`residue_family_minus` and `residue_family_plus`.
-/
import Residues

namespace TwoJump

theorem lsum_sub_fun (f g : Nat → Int) (l : List Nat) :
    lsum (fun x => f x - g x) l = lsum f l - lsum g l := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => simp only [lsum, ih]; omega

theorem lsum_periodic (g : Nat → Int) (M u : Nat) (hu : u ≤ M) :
    ∀ t, lsum (fun x => g (x % M)) (List.range (M * t + u)) =
      (t : Int) * lsum g (List.range M) + lsum g (List.range u) := by
  have base : ∀ k, k ≤ M → lsum (fun x => g (x % M)) (List.range k) = lsum g (List.range k) :=
    fun k hk => lsum_congr_range _ _ k (fun c hc => by
      show g (c % M) = g c
      rw [Nat.mod_eq_of_lt (by omega)])
  intro t
  induction t with
  | zero => rw [Nat.mul_zero, Nat.zero_add, base u hu]; simp
  | succ t ih =>
    have e : M * (t + 1) + u = M + (M * t + u) := by rw [Nat.mul_succ]; omega
    have shift : lsum (fun c => g ((M + c) % M)) (List.range (M * t + u)) =
        lsum (fun x => g (x % M)) (List.range (M * t + u)) :=
      lsum_congr_range _ _ _ (fun c _ => by simp only [Nat.add_mod_left])
    have h := lsum_range_add (fun x => g (x % M)) M (M * t + u)
    simp only at h
    rw [e, h, base M (Nat.le_refl M), shift, ih]
    push_cast
    rw [Int.add_mul, Int.one_mul]
    omega

theorem lsum_interval (lo hi : Nat) (hlo : lo ≤ hi + 1) :
    ∀ u, lsum (fun c => if lo ≤ c ∧ c ≤ hi then 1 else 0) (List.range u) =
      ((min (hi + 1) u : Nat) : Int) - ((min lo u : Nat) : Int) := by
  intro u
  induction u with
  | zero => simp [lsum]
  | succ u ih =>
    rw [List.range_succ, lsum_append, ih]
    simp only [lsum]
    split <;> omega

theorem lsum_trunc (f : Nat → Int) (B : Nat) :
    ∀ k, lsum (fun x => if x < B then f x else 0) (List.range k) =
      lsum f (List.range (min k B)) := by
  intro k
  induction k with
  | zero => simp [lsum]
  | succ k ih =>
    rw [List.range_succ, lsum_append, ih]
    by_cases h : k < B
    · rw [show min (k + 1) B = min k B + 1 by omega, List.range_succ, lsum_append]
      simp [lsum, h, show min k B = k by omega]
    · rw [show min (k + 1) B = min k B by omega]
      simp [lsum, h]

/-- Count of `x < M * t + u` with `x % M ∈ [lo, hi]`. -/
theorem count_mod (M lo hi t u w v : Nat) (hhi : hi < M) (hlo : lo ≤ hi + 1) (hu : u ≤ M)
    (hw : hi + 1 - lo = w) (hv : min (hi + 1) u - min lo u = v) :
    lsum (fun x => if lo ≤ x % M ∧ x % M ≤ hi then 1 else 0) (List.range (M * t + u)) =
      (t : Int) * (w : Int) + (v : Int) := by
  have h := lsum_periodic (fun c => if lo ≤ c ∧ c ≤ hi then 1 else 0) M u hu t
  simp only at h
  rw [h, lsum_interval lo hi hlo, lsum_interval lo hi hlo]
  have e1 : min (hi + 1) M = hi + 1 := by omega
  have e2 : min lo M = lo := by omega
  rw [e1, e2, show ((hi + 1 : Nat) : Int) - (lo : Int) = (w : Int) by omega]
  omega

theorem count_interval (lo hi u v : Nat) (hlo : lo ≤ hi + 1)
    (hv : min (hi + 1) u - min lo u = v) :
    lsum (fun c => if lo ≤ c ∧ c ≤ hi then 1 else 0) (List.range u) = (v : Int) := by
  rw [lsum_interval lo hi hlo]; omega

theorem mul_step (M j m : Nat) (h : j < m) : M * j + M ≤ M * m := by
  have := Nat.mul_le_mul_left M (show j + 1 ≤ m from h)
  rw [Nat.mul_succ] at this; exact this


theorem count_blk (M lo hi B k t u w v : Nat) (hhi : hi < M) (hlo : lo ≤ hi + 1) (hu : u ≤ M)
    (hk : min k B = M * t + u) (hw : hi + 1 - lo = w) (hv : min (hi + 1) u - min lo u = v) :
    lsum (fun x => if x < B ∧ lo ≤ x % M ∧ x % M ≤ hi then 1 else 0) (List.range k) =
      (t : Int) * (w : Int) + (v : Int) := by
  rw [lsum_congr_range _ (fun x => if x < B then (if lo ≤ x % M ∧ x % M ≤ hi then 1 else 0) else 0)
    k (fun c _ => by by_cases h : c < B <;> simp [h]), lsum_trunc, hk]
  exact count_mod M lo hi t u w v hhi hlo hu hw hv

/-! ### The family `b = 2am + a - 1` -/

def rmR (a b q r : Nat) : Bool := decide (r < b ∧ a - q ≤ r % (2 * a) ∧ r % (2 * a) ≤ a - 1)

def rmN (a b X q r : Nat) : Bool :=
  decide ((r < X ∧ 2 * a - q ≤ r % (2 * a) ∧ r % (2 * a) ≤ 2 * a - 1) ∨
    (a + b - q ≤ r ∧ r ≤ a + b - 1))

def rmW (a b X q r : Nat) : Int :=
  (if rmR a b q r = true then 1 else 0) - (if rmN a b X q r = true then 1 else 0)

theorem rmW_eq (a b X q r : Nat) (hqa : q < a) (hb : b = X + a - 1) :
    rmW a b X q r = (if r < b ∧ a - q ≤ r % (2 * a) ∧ r % (2 * a) ≤ a - 1 then 1 else 0)
      - (if r < X ∧ 2 * a - q ≤ r % (2 * a) ∧ r % (2 * a) ≤ 2 * a - 1 then 1 else 0)
      - (if a + b - q ≤ r ∧ r ≤ a + b - 1 then 1 else 0) := by
  unfold rmW rmR rmN
  simp only [decide_eq_true_eq]
  (repeat' split) <;> omega

theorem family_minus_core (a k q b X : Nat) (hq : 1 ≤ q) (hqa : q < a)
    (hX : X = 2 * a * (k + 1)) (hb : b = X + a - 1) :
    ¬ Hamiltonian a b ((a + b) * q + (X - q)) := by
  have hM : 0 < 2 * a := by omega
  have hXk : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  refine not_hamiltonian_of_residues a b _ (rmR a b q) (rmN a b X q) (a - 1) 0 (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r _ hR
    unfold rmR at hR; unfold rmN
    simp only [decide_eq_true_eq] at hR
    simp only [decide_eq_false_iff_not]
    omega
  · intro r _ hR
    unfold rmR at hR; unfold rmN
    simp only [decide_eq_true_eq] at hR ⊢
    have hd := Nat.div_add_mod r (2 * a)
    have hra : (r + a) % (2 * a) = r % (2 * a) + a := by
      rw [show r + a = 2 * a * (r / (2 * a)) + (r % (2 * a) + a) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (show r + a < a + b by omega), hra]
    generalize r / (2 * a) = j at hd
    rcases Nat.lt_trichotomy j (k + 1) with h | h | h
    · have := mul_step (2 * a) j (k + 1) h; omega
    · subst h; omega
    · have := mul_step (2 * a) (k + 1) j h; omega
  · intro r _ hR
    unfold rmR at hR; unfold rmN
    simp only [decide_eq_true_eq] at hR ⊢
    have hd := Nat.div_add_mod r (2 * a)
    generalize r / (2 * a) = j at hd
    cases j with
    | zero =>
      rw [Nat.mul_zero] at hd
      rw [Nat.mod_eq_of_lt (show r + b < a + b by omega)]
      omega
    | succ j =>
      rw [Nat.mul_succ] at hd
      have hra : (r - a) % (2 * a) = r % (2 * a) + a := by
        rw [show r - a = 2 * a * j + (r % (2 * a) + a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      rw [show r + b = (r - a) + (a + b) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show r - a < a + b by omega), hra]
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · have := mul_step (2 * a) j (k + 1) h; omega
      · have : 2 * a * (k + 1) ≤ 2 * a * j := Nat.mul_le_mul_left _ h
        omega
  · show 0 ≤ lsum (fun x => rmW a b X q (x % (a + b))) (List.range ((a + b) * q + (X - q)))
    rw [lsum_periodic (rmW a b X q) (a + b) (X - q) (by omega) q]
    have hL : lsum (rmW a b X q) (List.range (a + b)) = -1 := by
      rw [lsum_congr_range (rmW a b X q) _ (a + b) (fun r _ => rmW_eq a b X q r hqa hb),
        lsum_sub_fun, lsum_sub_fun,
        count_blk (2 * a) (a - q) (a - 1) b (a + b) (k + 1) (a - 1) q (q - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_blk (2 * a) (2 * a - q) (2 * a - 1) X (a + b) (k + 1) 0 q 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_interval (a + b - q) (a + b - 1) (a + b) q (by omega) (by omega)]
      omega
    have hs : lsum (rmW a b X q) (List.range (X - q)) = q := by
      rw [lsum_congr_range (rmW a b X q) _ (X - q) (fun r _ => rmW_eq a b X q r hqa hb),
        lsum_sub_fun, lsum_sub_fun,
        count_blk (2 * a) (a - q) (a - 1) b (X - q) k (2 * a - q) q q
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_blk (2 * a) (2 * a - q) (2 * a - 1) X (X - q) k (2 * a - q) q 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_interval (a + b - q) (a + b - 1) (X - q) 0 (by omega) (by omega)]
      omega
    rw [hL, hs]
    omega
  · omega
  · unfold rmR
    simp only [decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (show a - 1 < a + b by omega),
      Nat.mod_eq_of_lt (show a - 1 < 2 * a by omega)]
    omega
  · omega
  · unfold rmR
    simp only [decide_eq_false_iff_not, Nat.zero_mod]
    omega
  · unfold rmN
    simp only [decide_eq_false_iff_not, Nat.zero_mod]
    omega


/-! ### The family `b = 2am + a + 1` -/

def rpR (a Y q r : Nat) : Bool := decide (r < Y ∧ 0 ≤ r % (2 * a) ∧ r % (2 * a) ≤ q - 1)

def rpN (a X q r : Nat) : Bool :=
  decide ((r < X ∧ a ≤ r % (2 * a) ∧ r % (2 * a) ≤ a + q - 1) ∨ (X + a ≤ r ∧ r ≤ X + a + q))

def rpW (a X Y q r : Nat) : Int :=
  (if rpR a Y q r = true then 1 else 0) - (if rpN a X q r = true then 1 else 0)

theorem rpW_eq (a X Y q r : Nat) :
    rpW a X Y q r = (if r < Y ∧ 0 ≤ r % (2 * a) ∧ r % (2 * a) ≤ q - 1 then 1 else 0)
      - (if r < X ∧ a ≤ r % (2 * a) ∧ r % (2 * a) ≤ a + q - 1 then 1 else 0)
      - (if X + a ≤ r ∧ r ≤ X + a + q then 1 else 0) := by
  unfold rpW rpR rpN
  simp only [decide_eq_true_eq]
  (repeat' split) <;> omega

theorem family_plus_core (a m q b X Y : Nat) (hq : 1 ≤ q) (hqa : q < a)
    (hX : X = 2 * a * m) (hY : Y = 2 * a * (m + 1)) (hb : b = X + a + 1) :
    ¬ Hamiltonian a b ((a + b) * q + (X + q)) := by
  have hM : 0 < 2 * a := by omega
  have hYm : 2 * a * (m + 1) = 2 * a * m + 2 * a := Nat.mul_succ _ _
  -- every residue of `R` is `2aj + c` with `j ≤ m` and `c ≤ q - 1`
  have dec : ∀ r, r < Y → r % (2 * a) ≤ q - 1 →
      ∃ j, j ≤ m ∧ 2 * a * j + r % (2 * a) = r ∧ 2 * a * j ≤ X := by
    intro r hr _
    have hd := Nat.div_add_mod r (2 * a)
    refine ⟨r / (2 * a), ?_, hd, ?_⟩
    · rcases Nat.lt_or_ge m (r / (2 * a)) with h | h
      · have := mul_step (2 * a) m (r / (2 * a)) h; omega
      · exact h
    · rcases Nat.lt_or_ge m (r / (2 * a)) with h | h
      · have := mul_step (2 * a) m (r / (2 * a)) h; omega
      · rw [hX]; exact Nat.mul_le_mul_left _ h
  have hn : (a + b) * 1 ≤ (a + b) * q := Nat.mul_le_mul_left _ hq
  refine not_hamiltonian_of_residues a b _ (rpR a Y q) (rpN a X q) 0 q (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r _ hR
    unfold rpR at hR; unfold rpN
    simp only [decide_eq_true_eq] at hR
    simp only [decide_eq_false_iff_not]
    obtain ⟨j, _, hj, hjX⟩ := dec r hR.1 hR.2.2
    omega
  · intro r _ hR
    unfold rpR at hR; unfold rpN
    simp only [decide_eq_true_eq] at hR ⊢
    obtain ⟨j, hjm, hj, hjX⟩ := dec r hR.1 hR.2.2
    have hra : (r + a) % (2 * a) = r % (2 * a) + a := by
      rw [show r + a = 2 * a * j + (r % (2 * a) + a) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (show r + a < a + b by omega), hra]
    rcases Nat.lt_or_ge j m with h | h
    · have := mul_step (2 * a) j m h; omega
    · have : j = m := by omega
      subst this; omega
  · intro r _ hR
    unfold rpR at hR; unfold rpN
    simp only [decide_eq_true_eq] at hR ⊢
    obtain ⟨j, hjm, hj, _⟩ := dec r hR.1 hR.2.2
    cases j with
    | zero =>
      rw [Nat.mul_zero] at hj
      rw [Nat.mod_eq_of_lt (show r + b < a + b by omega)]
      omega
    | succ j =>
      rw [Nat.mul_succ] at hj
      have hra : (r - a) % (2 * a) = r % (2 * a) + a := by
        rw [show r - a = 2 * a * j + (r % (2 * a) + a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      rw [show r + b = (r - a) + (a + b) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show r - a < a + b by omega), hra]
      have := mul_step (2 * a) j m (by omega)
      omega
  · show 0 ≤ lsum (fun x => rpW a X Y q (x % (a + b))) (List.range ((a + b) * q + (X + q)))
    rw [lsum_periodic (rpW a X Y q) (a + b) (X + q) (by omega) q]
    have hmq : ((m + 1 : Nat) : Int) * (q : Int) = (m : Int) * (q : Int) + (q : Int) := by
      push_cast; rw [Int.add_mul, Int.one_mul]
    have hL : lsum (rpW a X Y q) (List.range (a + b)) = -1 := by
      rw [lsum_congr_range (rpW a X Y q) _ (a + b) (fun r _ => rpW_eq a X Y q r),
        lsum_sub_fun, lsum_sub_fun,
        count_blk (2 * a) 0 (q - 1) Y (a + b) (m + 1) 0 q 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_blk (2 * a) a (a + q - 1) X (a + b) m 0 q 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_interval (X + a) (X + a + q) (a + b) (q + 1) (by omega) (by omega)]
      omega
    have hs : lsum (rpW a X Y q) (List.range (X + q)) = q := by
      rw [lsum_congr_range (rpW a X Y q) _ (X + q) (fun r _ => rpW_eq a X Y q r),
        lsum_sub_fun, lsum_sub_fun,
        count_blk (2 * a) 0 (q - 1) Y (X + q) m q q q
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_blk (2 * a) a (a + q - 1) X (X + q) m 0 q 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        count_interval (X + a) (X + a + q) (X + q) 0 (by omega) (by omega)]
      omega
    rw [hL, hs]
    omega
  · omega
  · unfold rpR
    simp only [decide_eq_true_eq, Nat.zero_mod]
    omega
  · omega
  · unfold rpR
    simp only [decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (show q < a + b by omega), Nat.mod_eq_of_lt (show q < 2 * a by omega)]
    omega
  · unfold rpN
    simp only [decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (show q < a + b by omega), Nat.mod_eq_of_lt (show q < 2 * a by omega)]
    omega

/-! ### Theorem 17 with the orders as in the README -/

theorem order_minus (a q B X : Nat) (ha : 1 ≤ a) (hq : 1 ≤ q) (hqX : q ≤ X)
    (hB : B = X + a - 1) : (q + 1) * B + (q - 1) * (a - 1) = (a + B) * q + (X - q) := by
  have h1 : (q + 1) * B = q * B + B := Nat.succ_mul q B
  have h2 : (a + B) * q = a * q + B * q := Nat.add_mul a B q
  have h3 : q * B = B * q := Nat.mul_comm q B
  have h4 : (q - 1) * (a - 1) + (q - 1) = (q - 1) * a := by
    rw [← Nat.mul_succ]; congr 1; omega
  have h5 : (q - 1) * a + a = q * a := by
    rw [← Nat.succ_mul]; congr 1; omega
  have h6 : q * a = a * q := Nat.mul_comm q a
  omega

theorem order_plus (a q B X : Nat) (hq : 1 ≤ q) (hB : B = X + a + 1) :
    (q + 1) * B + (q - 1) * (a + 1) = (a + B) * q + (X + q) := by
  have h1 : (q + 1) * B = q * B + B := Nat.succ_mul q B
  have h2 : (a + B) * q = a * q + B * q := Nat.add_mul a B q
  have h3 : q * B = B * q := Nat.mul_comm q B
  have h4 : (q - 1) * (a + 1) = (q - 1) * a + (q - 1) := Nat.mul_succ _ _
  have h5 : (q - 1) * a + a = q * a := by
    rw [← Nat.succ_mul]; congr 1; omega
  have h6 : q * a = a * q := Nat.mul_comm q a
  omega

/-- **Theorem 17, `e = -1`.** For `m ≥ 1` and `1 ≤ q ≤ a - 1`, `T_n(a,b)` with `b = 2am + a - 1`
and `n = (q+1)b + (q-1)(a-1)` has no Hamiltonian cycle. -/
theorem residue_family_minus (a m q : Nat) (hm : 1 ≤ m) (hq : 1 ≤ q) (hqa : q < a) :
    ¬ Hamiltonian a (2 * a * m + a - 1) ((q + 1) * (2 * a * m + a - 1) + (q - 1) * (a - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hX : 2 * a * 1 ≤ 2 * a * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [order_minus a q _ (2 * a * (k + 1)) (by omega) hq (by omega) rfl]
  exact family_minus_core a k q _ _ hq hqa rfl rfl

/-- **Theorem 17, `e = +1`.** For `1 ≤ q ≤ a - 1`, `T_n(a,b)` with `b = 2am + a + 1` and
`n = (q+1)b + (q-1)(a+1)` has no Hamiltonian cycle.  (The README states `m ≥ 1`; the proof also
covers `m = 0`, that is `T_{2q(a+1)}(a,a+1)`.) -/
theorem residue_family_plus (a m q : Nat) (hq : 1 ≤ q) (hqa : q < a) :
    ¬ Hamiltonian a (2 * a * m + a + 1) ((q + 1) * (2 * a * m + a + 1) + (q - 1) * (a + 1)) := by
  rw [order_plus a q _ (2 * a * m) hq rfl]
  exact family_plus_core a m q _ _ (2 * a * (m + 1)) hq hqa rfl rfl rfl

/-- Two instances: Theorem 11's smallest gap orders `T_26(3,8)` (`e = -1`) and `T_34(3,10)` (`e = +1`). -/
theorem residue_family_examples : ¬ Hamiltonian 3 8 26 ∧ ¬ Hamiltonian 3 10 34 :=
  ⟨residue_family_minus 3 1 2 (by decide) (by decide) (by decide),
    residue_family_plus 3 1 2 (by decide) (by decide)⟩

end TwoJump

#print axioms TwoJump.residue_family_minus
#print axioms TwoJump.residue_family_plus
#print axioms TwoJump.residue_family_examples
