/-
Theorem 40 of the README, obstruction half, end to end for every coprime pair.

For `b = 2am + r` with `m ≥ 1` and `2 ≤ r ≤ 2a - 2`, `r ≠ a`, put `n = 3b + r`.  The window of the
README proof is written out place by place:
* `r < a` (`wlt`): place 0 is the top of the column before `x_0`; places `1, ..., 2m+2` run up
  column `x_0`; then the columns `x_J = x_0 + a - (J+1) r`, `J ≤ 2t`, follow in blocks of `2m + 1`,
  the last one up to its first high entry;
* `r = a + d > a` (`wgt`): the same with `x_0 = x_1 + d`, columns `x_J = x_1 + J (a - d)` and blocks
  of `2m + 3`.
`glt`/`ggt` read the place back from the column `v % a` and the height `v / a`, which proves
injectivity.  `wlt_lows`/`wgt_lows` evaluate the alternating count of low residues: the first and
last columns contribute `1` each and the full columns in between cancel.  `not_hamiltonian_of_window`
(Windows.lean) then gives `class_gap_lt` (only `r ∤ a` is needed) and `class_gap_gt` (only
`(a - d) ∤ d`).  `class_gap` states the result for coprime `a, b`, choosing `x_0` and `t` as in the
README.
-/
import Windows

namespace TwoJump

/-! ### Alternating sums -/

theorem sgn_add_two (c : Nat) : sgn (c + 2) = sgn c := by
  unfold sgn; simp only [Nat.add_mod_right]

theorem sgn_pair (c : Nat) : sgn c + sgn (c + 1) = 0 := by
  unfold sgn; by_cases h : c % 2 = 1
  · rw [if_pos h, if_neg (by omega)]; omega
  · rw [if_neg h, if_pos (by omega)]; omega

theorem lsum_sgn_even (c : Nat) : ∀ t, lsum (fun k => sgn (c + k)) (List.range (2 * t)) = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, lsum_range_add, ih]
    simp only [List.range_succ, List.range_zero, List.nil_append, lsum_append, lsum]
    have := sgn_pair (c + (2 * t + 0))
    rw [show c + (2 * t + 1) = c + (2 * t + 0) + 1 by omega]
    omega

theorem sgn_add_even (c t : Nat) : sgn (c + 2 * t) = sgn c := by
  unfold sgn; rw [Nat.add_mul_mod_self_left]

theorem lsum_sgn_odd (c t : Nat) : lsum (fun k => sgn (c + k)) (List.range (2 * t + 1)) = sgn c := by
  rw [lsum_range_add, lsum_sgn_even]
  simp only [List.range_succ, List.range_zero, List.nil_append, lsum, Nat.add_zero, sgn_add_even]
  omega

/-- An alternating sum over a prefix of length `λ` of a run of length `ℓ ≥ λ`. -/
theorem lsum_sgn_prefix (c lam len : Nat) (h : lam ≤ len) :
    lsum (fun k => sgn (c + k) * (if k < lam then 1 else 0)) (List.range len) =
      lsum (fun k => sgn (c + k)) (List.range lam) := by
  rw [lsum_congr_range _ (fun k => if k < lam then sgn (c + k) else 0) len
    (fun k _ => by by_cases hk : k < lam <;> simp [hk]), lsum_trunc,
    show min len lam = lam by omega]

/-- Splitting `range (M * J + t)` into `J` blocks of length `M` and a tail. -/
theorem lsum_blocks (f : Nat → Int) (M : Nat) : ∀ J t,
    lsum f (List.range (M * J + t)) =
      lsum (fun i => lsum (fun k => f (M * i + k)) (List.range M)) (List.range J) +
        lsum (fun k => f (M * J + k)) (List.range t) := by
  intro J
  induction J with
  | zero => intro t; simp only [Nat.mul_zero, Nat.zero_add]; simp [lsum]
  | succ J ih =>
    intro t
    rw [show M * (J + 1) + t = M * J + (M + t) by rw [Nat.mul_succ]; omega, ih (M + t),
      lsum_range_add, List.range_succ, lsum_append]
    simp only [lsum]
    have e : lsum (fun c => f (M * J + (M + c))) (List.range t) =
        lsum (fun k => f (M * (J + 1) + k)) (List.range t) :=
      lsum_congr_range _ _ t (fun c _ => by rw [show M * J + (M + c) = M * (J + 1) + c by
        rw [Nat.mul_succ]; omega])
    rw [e]; omega


/-! ### The window for `b = 2am + r`, `2 ≤ r < a` -/

/-- Window positions: `0` is the top of the column before `x_0`; `1, ..., 2m+2` run up column `x_0`;
then the columns `x_J = x_0 + a - (J+1) r` follow in blocks of `2m + 1`. -/
def wlt (a m r x0 p : Nat) : Nat :=
  if p = 0 then 2 * a * m + r + x0
  else if p < 2 * m + 3 then x0 + (p - 1) * a
  else x0 + a - ((p - (2 * m + 3)) / (2 * m + 1) + 1) * r + ((p - (2 * m + 3)) % (2 * m + 1)) * a

theorem wlt_zero (a m r x0 : Nat) : wlt a m r x0 0 = 2 * a * m + r + x0 := by
  unfold wlt; rw [if_pos rfl]

theorem wlt_col (a m r x0 c : Nat) (hc : c < 2 * m + 2) : wlt a m r x0 (c + 1) = x0 + c * a := by
  unfold wlt; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

theorem wlt_blk (a m r x0 J k : Nat) (hk : k < 2 * m + 1) :
    wlt a m r x0 (2 * m + 3 + ((2 * m + 1) * J + k)) = x0 + a - (J + 1) * r + k * a := by
  unfold wlt
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hk]

/-- `A = a m` linearizes the products that occur. -/
theorem prod_facts (a m : Nat) (hm : 1 ≤ m) :
    2 * a * m = 2 * (a * m) ∧ (2 * m + 1) * a = 2 * (a * m) + a ∧ (2 * m + 2) * a = 2 * (a * m) + 2 * a ∧
    (2 * m) * a = 2 * (a * m) ∧ (2 * m - 1) * a = 2 * (a * m) - a ∧
    (2 * m - 2) * a = 2 * (a * m) - 2 * a ∧ a ≤ a * m := by
  have h1 : m * a = a * m := Nat.mul_comm m a
  have h2 : a * 1 ≤ a * m := Nat.mul_le_mul_left a hm
  refine ⟨Nat.mul_assoc 2 a m, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [Nat.succ_mul, Nat.mul_assoc, h1]
  · rw [Nat.add_mul, Nat.mul_assoc, h1]
  · rw [Nat.mul_assoc, h1]
  · rw [Nat.sub_mul, Nat.mul_assoc, h1, Nat.one_mul]
  · rw [Nat.sub_mul, Nat.mul_assoc, h1]

/-- Monotonicity of `c * a` in `c`, in the form `omega` needs. -/
theorem mul_mono (a c d : Nat) (h : c ≤ d) : c * a ≤ d * a := Nat.mul_le_mul_right a h


/-- Bounds for the columns `x_J = x_0 + a - (J+1) r`, `J ≤ 2t`, when `K = 2t + 1`. -/
theorem col_facts (a r x0 t J : Nat) (hx0 : x0 < r) (hK1 : (2 * t + 2) * r ≤ x0 + a)
    (hK2 : x0 + a < (2 * t + 3) * r) (hJ : J ≤ 2 * t) :
    (J + 1) * r + r ≤ x0 + a ∧ x0 < (J + 1) * r ∧
      (J < 2 * t → (J + 1) * r + 2 * r ≤ x0 + a) ∧ (J = 2 * t → x0 + a < (J + 1) * r + 2 * r) := by
  have e1 : (J + 1) * r + r = (J + 2) * r := (Nat.succ_mul (J + 1) r).symm
  have e2 : (J + 1) * r + 2 * r = (J + 3) * r := by rw [← Nat.add_mul]
  have m1 := mul_mono r (J + 2) (2 * t + 2) (by omega)
  have m2 := mul_mono r 1 (J + 1) (by omega)
  rw [Nat.one_mul] at m2
  refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
  · have := mul_mono r (J + 3) (2 * t + 2) (by omega); omega
  · subst h; rw [e2]; omega

/-- A left inverse of the window: column `v % a` and height `v / a` determine the place. -/
def glt (a m r x0 v : Nat) : Nat :=
  if v % a = x0 then v / a + 1
  else if r ≤ v % a ∧ (x0 + a - v % a) % r = 0 then
    2 * m + 3 + ((2 * m + 1) * ((x0 + a - v % a) / r - 1) + v / a)
  else 0

theorem split_av (a k x : Nat) (hx : x < a) : (a * k + x) % a = x ∧ (a * k + x) / a = k := by
  refine ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx], ?_⟩
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]

/-- The column before `x_0` is not in the window (it needs `r ∤ a`). -/
theorem glt_prev (a m r x0 : Nat) (hr : 2 ≤ r) (hra : r < a) (hx0 : x0 < r) (hcop : a % r ≠ 0)
    (v : Nat) (hv : v % a = (x0 + r) % a) : glt a m r x0 v = 0 := by
  unfold glt
  by_cases hw : x0 + r < a
  · rw [Nat.mod_eq_of_lt hw] at hv
    rw [hv, if_neg (by omega), if_neg]
    rintro ⟨_, h⟩
    apply hcop
    rw [show x0 + a - (x0 + r) = a - r by omega] at h
    rw [show a = (a - r) + r by omega, Nat.add_mod_right, h]
  · have : (x0 + r) % a = x0 + r - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this] at hv
    rw [hv, if_neg (by omega), if_neg (by omega)]

theorem glt_wlt (a m r x0 t : Nat) (hm : 1 ≤ m) (hr : 2 ≤ r) (hra : r < a) (hx0 : x0 < r)
    (hcop : a % r ≠ 0) (hK1 : (2 * t + 2) * r ≤ x0 + a) (hK2 : x0 + a < (2 * t + 3) * r) :
    ∀ p, p < 2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m → glt a m r x0 (wlt a m r x0 p) = p := by
  intro p hp
  obtain ⟨h2am, h2m1, h2m2, h2m, -, -, hA⟩ := prod_facts a m hm
  have e2 : 2 * a * m = a * (2 * m) := by rw [Nat.mul_comm 2 a, Nat.mul_assoc]
  by_cases p0 : p = 0
  · subst p0
    rw [wlt_zero]
    by_cases hw : x0 + r < a
    · have := split_av a (2 * m) (x0 + r) hw
      rw [show 2 * a * m + r + x0 = a * (2 * m) + (x0 + r) by omega] at *
      exact glt_prev a m r x0 hr hra hx0 hcop _ (by rw [this.1, Nat.mod_eq_of_lt hw])
    · have hlt : x0 + r - a < a := by omega
      have := split_av a (2 * m + 1) (x0 + r - a) hlt
      have e3 : a * (2 * m + 1) = a * (2 * m) + a := Nat.mul_succ a (2 * m)
      rw [show 2 * a * m + r + x0 = a * (2 * m + 1) + (x0 + r - a) by omega]
      refine glt_prev a m r x0 hr hra hx0 hcop _ ?_
      rw [this.1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
  by_cases p1 : p < 2 * m + 3
  · obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
    rw [wlt_col a m r x0 c (by omega), show x0 + c * a = a * c + x0 by rw [Nat.mul_comm c a]; omega]
    have := split_av a c x0 (by omega)
    unfold glt
    rw [this.1, if_pos rfl, this.2]
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * m + 3 + q := ⟨p - (2 * m + 3), by omega⟩
    have hq := Nat.div_add_mod q (2 * m + 1)
    have hk := Nat.mod_lt q (show 0 < 2 * m + 1 by omega)
    generalize q / (2 * m + 1) = J at hq
    generalize q % (2 * m + 1) = k at hq hk
    subst hq
    have hJ : J ≤ 2 * t := by
      rcases Nat.lt_or_ge (2 * t) J with h | h
      · have := Nat.mul_le_mul_left (2 * m + 1) (show 2 * t + 1 ≤ J by omega)
        rw [Nat.mul_succ] at this; omega
      · exact h
    obtain ⟨c1, c2, -, -⟩ := col_facts a r x0 t J hx0 hK1 hK2 hJ
    rw [wlt_blk a m r x0 J k hk]
    have hxa : x0 + a - (J + 1) * r < a := by omega
    have := split_av a k (x0 + a - (J + 1) * r) hxa
    rw [show x0 + a - (J + 1) * r + k * a = a * k + (x0 + a - (J + 1) * r) by
      rw [Nat.mul_comm k a]; omega]
    have hsub : x0 + a - (x0 + a - (J + 1) * r) = (J + 1) * r := by omega
    unfold glt
    rw [this.1, this.2, if_neg (by omega), if_pos ⟨by omega, by rw [hsub, Nat.mul_mod_left]⟩,
      hsub, Nat.mul_div_cancel _ (by omega), Nat.add_sub_cancel]


theorem blk_decomp (m q : Nat) : ∃ J k, k < 2 * m + 1 ∧ q = (2 * m + 1) * J + k :=
  ⟨q / (2 * m + 1), q % (2 * m + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod q _).symm⟩

theorem blk_bound (m t J k : Nat) (h : (2 * m + 1) * J + k < (2 * m + 1) * (2 * t) + 2 * m)
    (hk : k < 2 * m + 1) : J ≤ 2 * t ∧ (J = 2 * t → k < 2 * m) := by
  rcases Nat.lt_or_ge (2 * t) J with hJ | hJ
  · have := Nat.mul_le_mul_left (2 * m + 1) (show 2 * t + 1 ≤ J by omega)
    rw [Nat.mul_succ] at this; omega
  · exact ⟨hJ, fun e => by subst e; omega⟩

theorem wlt_lt (a m r x0 t : Nat) (hm : 1 ≤ m) (hra : r < a) (hx0 : x0 < r)
    (hK1 : (2 * t + 2) * r ≤ x0 + a) (hK2 : x0 + a < (2 * t + 3) * r) :
    ∀ p, p < 2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m → wlt a m r x0 p < a + (2 * a * m + r) := by
  intro p hp
  obtain ⟨h2am, h2m1, -, h2m, -, -, -⟩ := prod_facts a m hm
  by_cases p0 : p = 0
  · subst p0; rw [wlt_zero]; omega
  by_cases p1 : p < 2 * m + 3
  · obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
    rw [wlt_col a m r x0 c (by omega)]
    have := mul_mono a c (2 * m + 1) (by omega); omega
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * m + 3 + q := ⟨p - (2 * m + 3), by omega⟩
    obtain ⟨J, k, hk, rfl⟩ := blk_decomp m q
    obtain ⟨hJ, -⟩ := blk_bound m t J k (by omega) hk
    obtain ⟨c1, c2, -, -⟩ := col_facts a r x0 t J hx0 hK1 hK2 hJ
    rw [wlt_blk a m r x0 J k hk]
    have := mul_mono a k (2 * m) (by omega); omega

theorem wlt_step (a m r x0 t : Nat) (hm : 1 ≤ m) (hra : r < a) (hx0 : x0 < r)
    (hK1 : (2 * t + 2) * r ≤ x0 + a) (hK2 : x0 + a < (2 * t + 3) * r) :
    ∀ p, p < 2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m - 1 →
      wlt a m r x0 (p + 1) = (wlt a m r x0 p + a) % (a + (2 * a * m + r)) := by
  intro p hp
  obtain ⟨h2am, h2m1, -, h2m, -, -, -⟩ := prod_facts a m hm
  by_cases p0 : p = 0
  · subst p0
    rw [wlt_zero, show (0 : Nat) + 1 = 0 + 1 from rfl, wlt_col a m r x0 0 (by omega), Nat.zero_mul,
      Nat.add_zero, show 2 * a * m + r + x0 + a = x0 + (a + (2 * a * m + r)) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases p1 : p < 2 * m + 2
  · obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
    rw [wlt_col a m r x0 (c + 1) (by omega), wlt_col a m r x0 c (by omega), Nat.succ_mul c a]
    have := mul_mono a c (2 * m) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases p2 : p = 2 * m + 2
  · subst p2
    rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, wlt_col a m r x0 (2 * m + 1) (by omega),
      show 2 * m + 1 + 1 + 1 = 2 * m + 3 + ((2 * m + 1) * 0 + 0) by omega,
      wlt_blk a m r x0 0 0 (by omega), Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero,
      show x0 + (2 * m + 1) * a + a = (x0 + a - r) + (a + (2 * a * m + r)) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * m + 3 + q := ⟨p - (2 * m + 3), by omega⟩
    obtain ⟨J, k, hk, rfl⟩ := blk_decomp m q
    obtain ⟨hJ, hJk⟩ := blk_bound m t J k (by omega) hk
    obtain ⟨c1, c2, -, -⟩ := col_facts a r x0 t J hx0 hK1 hK2 hJ
    rw [wlt_blk a m r x0 J k hk]
    by_cases hk2 : k < 2 * m
    · rw [show 2 * m + 3 + ((2 * m + 1) * J + k) + 1 = 2 * m + 3 + ((2 * m + 1) * J + (k + 1))
        by omega, wlt_blk a m r x0 J (k + 1) (by omega), Nat.succ_mul k a]
      have := mul_mono a (k + 1) (2 * m) (by omega)
      rw [Nat.succ_mul k a] at this
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hk' : k = 2 * m := by omega
      subst hk'
      rw [show 2 * m + 3 + ((2 * m + 1) * J + 2 * m) + 1 = 2 * m + 3 + ((2 * m + 1) * (J + 1) + 0)
        by rw [Nat.mul_succ]; omega, wlt_blk a m r x0 (J + 1) 0 (by omega), Nat.zero_mul,
        Nat.add_zero, Nat.succ_mul (J + 1) r,
        show x0 + a - (J + 1) * r + 2 * m * a + a =
          (x0 + a - ((J + 1) * r + r)) + (a + (2 * a * m + r)) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]


/-- `x + c a < s` exactly for `c < λ`. -/
theorem low_iff (x a s lam : Nat) (h1 : x + lam * a < s + a) (h2 : s ≤ x + lam * a) (c : Nat) :
    x + c * a < s ↔ c < lam := by
  constructor
  · intro h
    rcases Nat.lt_or_ge c lam with hc | hc
    · exact hc
    · have := mul_mono a lam c hc; omega
  · intro hc
    have := mul_mono a (c + 1) lam hc
    rw [Nat.succ_mul] at this; omega

theorem sgn_one : sgn 1 = 1 := rfl

theorem ite_iff (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) (x y : Int) :
    (if P then x else y) = (if Q then x else y) := by
  by_cases hq : Q
  · rw [if_pos (h.mpr hq), if_pos hq]
  · rw [if_neg (mt h.mp hq), if_neg hq]

/-- The low entries of the window, counted alternately, sum to `2`. -/
theorem wlt_lows (a m r x0 t : Nat) (hm : 1 ≤ m) (hra : r < a) (hx0 : x0 < r)
    (hK1 : (2 * t + 2) * r ≤ x0 + a) (hK2 : x0 + a < (2 * t + 3) * r) :
    lsum (fun p => sgn p * (if wlt a m r x0 p < 2 * a * m - 2 * a + 2 * r then 1 else 0))
      (List.range (2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m)) = 2 := by
  obtain ⟨h2am, h2m1, -, h2m, h2m1', h2m2, hA⟩ := prod_facts a m hm
  have k1 := (col_facts a r x0 t 0 hx0 hK1 hK2 (by omega)).1
  rw [Nat.zero_add, Nat.one_mul] at k1
  rw [show 2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m =
      1 + ((2 * m + 2) + ((2 * m + 1) * (2 * t) + 2 * m)) by omega,
    lsum_range_add, lsum_range_add, lsum_blocks _ (2 * m + 1) (2 * t) (2 * m)]
  -- place 0: the top of the column before `x_0` is high
  have e0 : lsum (fun p => sgn p * (if wlt a m r x0 p < 2 * a * m - 2 * a + 2 * r then 1 else 0))
      (List.range 1) = 0 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, lsum, wlt_zero]
    rw [if_neg (by omega)]; rfl
  -- column `x_0`: `2m - 1` low entries, starting at an odd place
  have e1 : lsum (fun c => sgn (1 + c) *
      (if wlt a m r x0 (1 + c) < 2 * a * m - 2 * a + 2 * r then 1 else 0)) (List.range (2 * m + 2))
      = 1 := by
    rw [lsum_congr_range _ (fun c => sgn (1 + c) * (if c < 2 * m - 1 then 1 else 0)) (2 * m + 2)
      (fun c hc => by
        rw [show wlt a m r x0 (1 + c) = x0 + c * a by
            rw [Nat.add_comm 1 c]; exact wlt_col a m r x0 c hc,
          ite_iff _ _ (low_iff x0 a _ (2 * m - 1) (by omega) (by omega) c)]),
      lsum_sgn_prefix 1 (2 * m - 1) (2 * m + 2) (by omega),
      show 2 * m - 1 = 2 * (m - 1) + 1 by omega, lsum_sgn_odd]
    rfl
  -- full columns `x_J`, `J < 2t`: `2m - 2` low entries, so they cancel
  have e2 : ∀ i, i < 2 * t → lsum (fun k => sgn (1 + (2 * m + 2 + ((2 * m + 1) * i + k))) *
      (if wlt a m r x0 (1 + (2 * m + 2 + ((2 * m + 1) * i + k))) < 2 * a * m - 2 * a + 2 * r
        then 1 else 0)) (List.range (2 * m + 1)) = 0 := by
    intro i hi
    obtain ⟨c1, c2, c3, -⟩ := col_facts a r x0 t i hx0 hK1 hK2 (by omega)
    have c3 := c3 hi
    rw [lsum_congr_range _ (fun k => sgn ((2 * m + 3 + (2 * m + 1) * i) + k) *
        (if k < 2 * m - 2 then 1 else 0)) (2 * m + 1) (fun k hk => by
        rw [show 1 + (2 * m + 2 + ((2 * m + 1) * i + k)) = 2 * m + 3 + ((2 * m + 1) * i + k) by omega,
          wlt_blk a m r x0 i k hk,
          ite_iff _ _ (low_iff (x0 + a - (i + 1) * r) a _ (2 * m - 2) (by omega) (by omega) k),
          show 2 * m + 3 + ((2 * m + 1) * i + k) = 2 * m + 3 + (2 * m + 1) * i + k by omega]),
      lsum_sgn_prefix _ (2 * m - 2) (2 * m + 1) (by omega),
      show 2 * m - 2 = 2 * (m - 1) by omega, lsum_sgn_even]
  -- the last column `x_{2t}`, up to its first high entry: `2m - 1` low entries
  have e3 : lsum (fun k => sgn (1 + (2 * m + 2 + ((2 * m + 1) * (2 * t) + k))) *
      (if wlt a m r x0 (1 + (2 * m + 2 + ((2 * m + 1) * (2 * t) + k))) <
        2 * a * m - 2 * a + 2 * r then 1 else 0)) (List.range (2 * m)) = 1 := by
    obtain ⟨c1, c2, -, c4⟩ := col_facts a r x0 t (2 * t) hx0 hK1 hK2 (by omega)
    have c4 := c4 rfl
    have hev : (2 * m + 1) * (2 * t) = 2 * ((2 * m + 1) * t) := Nat.mul_left_comm _ _ _
    rw [lsum_congr_range _ (fun k => sgn ((2 * m + 3 + (2 * m + 1) * (2 * t)) + k) *
        (if k < 2 * m - 1 then 1 else 0)) (2 * m) (fun k hk => by
        rw [show 1 + (2 * m + 2 + ((2 * m + 1) * (2 * t) + k)) =
            2 * m + 3 + ((2 * m + 1) * (2 * t) + k) by omega,
          wlt_blk a m r x0 (2 * t) k (by omega),
          ite_iff _ _ (low_iff (x0 + a - (2 * t + 1) * r) a _ (2 * m - 1) (by omega) (by omega) k),
          show 2 * m + 3 + ((2 * m + 1) * (2 * t) + k) = 2 * m + 3 + (2 * m + 1) * (2 * t) + k
            by omega]),
      lsum_sgn_prefix _ (2 * m - 1) (2 * m) (by omega),
      show 2 * m - 1 = 2 * (m - 1) + 1 by omega, lsum_sgn_odd,
      show 2 * m + 3 + (2 * m + 1) * (2 * t) = 1 + 2 * (m + 1 + (2 * m + 1) * t) by omega,
      sgn_add_even]
    rfl
  rw [e0, e1, lsum_congr_range _ (fun _ => 0) (2 * t) (fun i hi => e2 i hi), lsum_zero_fun, e3]
  rfl


theorem lsum_sgn_len (T : Nat) : lsum (fun p => sgn p) (List.range (2 * T + 1)) = -1 := by
  have := lsum_sgn_odd 0 T
  simp only [Nat.zero_add] at this
  rw [this]; rfl

/-- Theorem 40 for `r < a`, from an explicit window. -/
theorem gap_window_lt (a m r x0 t : Nat) (hm : 1 ≤ m) (hr : 2 ≤ r) (hra : r < a) (hx0 : x0 < r)
    (hcop : a % r ≠ 0) (hK1 : (2 * t + 2) * r ≤ x0 + a) (hK2 : x0 + a < (2 * t + 3) * r) :
    ¬ Hamiltonian a (2 * a * m + r) (3 * (2 * a * m + r) + r) := by
  obtain ⟨h2am, -, -, -, -, -, hA⟩ := prod_facts a m hm
  have hev : (2 * m + 1) * (2 * t) = 2 * ((2 * m + 1) * t) := Nat.mul_left_comm _ _ _
  have hlt := wlt_lt a m r x0 t hm hra hx0 hK1 hK2
  have hinv := glt_wlt a m r x0 t hm hr hra hx0 hcop hK1 hK2
  have hu : (x0 + r) % a < a := Nat.mod_lt _ (by omega)
  apply not_hamiltonian_of_window a (2 * a * m + r) (3 * (2 * a * m + r) + r)
    (2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m) ((x0 + r) % a) (wlt a m r x0) (by omega) hlt
    (wlt_step a m r x0 t hm hra hx0 hK1 hK2)
  · intro p hp q hq h
    have e1 := hinv p hp
    rw [h, hinv q hq] at e1
    exact e1.symm
  · omega
  · omega
  · rw [show (1 : Nat) = 0 + 1 from rfl, wlt_col a m r x0 0 (by omega)]; omega
  · omega
  · intro p hp h
    rw [Nat.mod_eq_of_lt (show (x0 + r) % a < a + (2 * a * m + r) by omega)] at h
    have e1 := hinv p hp
    rw [h, glt_prev a m r x0 hr hra hx0 hcop _ (Nat.mod_mod _ _)] at e1
    subst e1
    rw [wlt_zero] at h
    omega
  · rw [lsum_congr_range _ (fun p => 2 * sgn p +
        sgn p * (if wlt a m r x0 p < 2 * a * m - 2 * a + 2 * r then 1 else 0))
        (2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m) (fun p hp => by
          rw [mult_eq (a + (2 * a * m + r)) _ 2 (2 * a * m - 2 * a + 2 * r) _ (by omega) (hlt p hp)
            (by omega), Int.mul_add, Int.mul_comm (sgn p) _]
          rfl),
      lsum_add_fun, lsum_const_mul, wlt_lows a m r x0 t hm hra hx0 hK1 hK2,
      show 2 * m + 3 + (2 * m + 1) * (2 * t) + 2 * m = 2 * (2 * m + 1 + (2 * m + 1) * t) + 1
        by omega, lsum_sgn_len]
    omega

/-- **Theorem 40, `r < a`.** If `2 ≤ r < a` and `r ∤ a`, then `T_{3b+r}(a,b)` with
`b = 2am + r`, `m ≥ 1`, has no Hamiltonian cycle. -/
theorem class_gap_lt (a m r : Nat) (hm : 1 ≤ m) (hr : 2 ≤ r) (hra : r < a) (hcop : a % r ≠ 0) :
    ¬ Hamiltonian a (2 * a * m + r) (3 * (2 * a * m + r) + r) := by
  have hd := Nat.div_add_mod a r
  have hmod := Nat.mod_lt a (show 0 < r by omega)
  have e1 : r * (a / r) = (a / r) * r := Nat.mul_comm _ _
  have hF : 1 ≤ a / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hF2 : (a / r) % 2 = 0
  · -- `x_0 = 0`, `K + 1 = a / r`
    obtain ⟨t, ht⟩ : ∃ t, a / r = 2 * t + 2 := ⟨a / r / 2 - 1, by omega⟩
    refine gap_window_lt a m r 0 t hm hr hra (by omega) hcop ?_ ?_
    · rw [← ht]; omega
    · rw [show 2 * t + 3 = a / r + 1 by omega, Nat.succ_mul]; omega
  · -- `x_0 = r - 1`, `K + 1 = a / r + 1`
    obtain ⟨t, ht⟩ : ∃ t, a / r = 2 * t + 1 := ⟨a / r / 2, by omega⟩
    refine gap_window_lt a m r (r - 1) t hm hr hra (by omega) hcop ?_ ?_
    · rw [show 2 * t + 2 = a / r + 1 by omega, Nat.succ_mul]; omega
    · rw [show 2 * t + 3 = a / r + 2 by omega, Nat.add_mul]; omega


/-! ### The window for `b = 2am + a + d`, `1 ≤ d ≤ a - 2`, `e = a - d` -/

def wgt (a m d e x1 p : Nat) : Nat :=
  if p = 0 then 2 * a * m + a + d + (x1 + d)
  else if p < 2 * m + 3 then x1 + d + (p - 1) * a
  else x1 + ((p - (2 * m + 3)) / (2 * m + 3)) * e + ((p - (2 * m + 3)) % (2 * m + 3)) * a

theorem wgt_zero (a m d e x1 : Nat) : wgt a m d e x1 0 = 2 * a * m + a + d + (x1 + d) := by
  unfold wgt; rw [if_pos rfl]

theorem wgt_col (a m d e x1 c : Nat) (hc : c < 2 * m + 2) :
    wgt a m d e x1 (c + 1) = x1 + d + c * a := by
  unfold wgt; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

theorem wgt_blk (a m d e x1 J k : Nat) (hk : k < 2 * m + 3) :
    wgt a m d e x1 (2 * m + 3 + ((2 * m + 3) * J + k)) = x1 + J * e + k * a := by
  unfold wgt
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hk]

theorem prod_facts' (a m : Nat) :
    2 * a * m = 2 * (a * m) ∧ (2 * m + 1) * a = 2 * (a * m) + a ∧
    (2 * m + 2) * a = 2 * (a * m) + 2 * a ∧ (2 * m + 3) * a = 2 * (a * m) + 3 * a := by
  have h1 : m * a = a * m := Nat.mul_comm m a
  refine ⟨Nat.mul_assoc 2 a m, ?_, ?_, ?_⟩
  · rw [Nat.succ_mul, Nat.mul_assoc, h1]
  · rw [Nat.add_mul, Nat.mul_assoc, h1]
  · rw [Nat.add_mul, Nat.mul_assoc, h1]

/-- Bounds for the columns `x_J = x_1 + J e`, `J ≤ 2t`. -/
theorem col_facts' (d e x1 t J : Nat) (hK1 : x1 + 2 * t * e < d) (hJ : J ≤ 2 * t) :
    x1 + J * e < d ∧ (J < 2 * t → x1 + J * e + e < d) := by
  have m1 := mul_mono e J (2 * t) hJ
  refine ⟨by omega, fun h => ?_⟩
  have := mul_mono e (J + 1) (2 * t) (by omega)
  rw [Nat.succ_mul] at this; omega

def ggt (a m d e x1 v : Nat) : Nat :=
  if v % a = x1 + d then v / a + 1
  else if x1 ≤ v % a ∧ v % a < d ∧ (v % a - x1) % e = 0 then
    2 * m + 3 + ((2 * m + 3) * ((v % a - x1) / e) + v / a)
  else 0

theorem ggt_prev (a m d e x1 : Nat) (hde : d + e = a) (hd : 1 ≤ d) (he : 2 ≤ e) (hx1 : x1 < e)
    (hcop : d % e ≠ 0) (v : Nat) (hv : v % a = (x1 + 2 * d) % a) : ggt a m d e x1 v = 0 := by
  unfold ggt
  by_cases hw : x1 + 2 * d < a
  · rw [Nat.mod_eq_of_lt hw] at hv
    rw [hv, if_neg (by omega), if_neg (by omega)]
  · have : (x1 + 2 * d) % a = x1 + 2 * d - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this] at hv
    rw [hv, if_neg (by omega), if_neg]
    rintro ⟨h1, -, h3⟩
    apply hcop
    rw [show x1 + 2 * d - a - x1 = d - e by omega] at h3
    rw [show d = (d - e) + e by omega, Nat.add_mod_right, h3]

theorem ggt_wgt (a m d e x1 t : Nat) (hde : d + e = a) (hd : 1 ≤ d) (he : 2 ≤ e) (hx1 : x1 < e)
    (hcop : d % e ≠ 0) (hK1 : x1 + 2 * t * e < d) :
    ∀ p, p < 2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2) →
      ggt a m d e x1 (wgt a m d e x1 p) = p := by
  intro p hp
  obtain ⟨h2am, h2m1, h2m2, -⟩ := prod_facts' a m
  by_cases p0 : p = 0
  · subst p0
    rw [wgt_zero]
    by_cases hw : x1 + 2 * d < a
    · have e1 : a * (2 * m + 1) = 2 * (a * m) + a := by rw [Nat.mul_comm]; omega
      have := split_av a (2 * m + 1) (x1 + 2 * d) hw
      rw [show 2 * a * m + a + d + (x1 + d) = a * (2 * m + 1) + (x1 + 2 * d) by omega]
      exact ggt_prev a m d e x1 hde hd he hx1 hcop _ (by rw [this.1, Nat.mod_eq_of_lt hw])
    · have hlt : x1 + 2 * d - a < a := by omega
      have e1 : a * (2 * m + 2) = 2 * (a * m) + 2 * a := by rw [Nat.mul_comm]; omega
      have := split_av a (2 * m + 2) (x1 + 2 * d - a) hlt
      rw [show 2 * a * m + a + d + (x1 + d) = a * (2 * m + 2) + (x1 + 2 * d - a) by omega]
      refine ggt_prev a m d e x1 hde hd he hx1 hcop _ ?_
      rw [this.1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
  by_cases p1 : p < 2 * m + 3
  · obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
    rw [wgt_col a m d e x1 c (by omega), show x1 + d + c * a = a * c + (x1 + d) by
      rw [Nat.mul_comm c a]; omega]
    have := split_av a c (x1 + d) (by omega)
    unfold ggt
    rw [this.1, if_pos rfl, this.2]
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * m + 3 + q := ⟨p - (2 * m + 3), by omega⟩
    have hq := Nat.div_add_mod q (2 * m + 3)
    have hk := Nat.mod_lt q (show 0 < 2 * m + 3 by omega)
    generalize q / (2 * m + 3) = J at hq
    generalize q % (2 * m + 3) = k at hq hk
    subst hq
    have hJ : J ≤ 2 * t := by
      rcases Nat.lt_or_ge (2 * t) J with h | h
      · have := Nat.mul_le_mul_left (2 * m + 3) (show 2 * t + 1 ≤ J by omega)
        rw [Nat.mul_succ] at this; omega
      · exact h
    obtain ⟨c1, -⟩ := col_facts' d e x1 t J hK1 hJ
    rw [wgt_blk a m d e x1 J k hk]
    have hxa : x1 + J * e < a := by omega
    have := split_av a k (x1 + J * e) hxa
    rw [show x1 + J * e + k * a = a * k + (x1 + J * e) by rw [Nat.mul_comm k a]; omega]
    have hsub : x1 + J * e - x1 = J * e := by omega
    unfold ggt
    rw [this.1, this.2, if_neg (by omega), if_pos ⟨by omega, c1, by rw [hsub, Nat.mul_mod_left]⟩,
      hsub, Nat.mul_div_cancel _ (by omega)]


theorem blk_bound' (m t J k : Nat) (h : (2 * m + 3) * J + k < (2 * m + 3) * (2 * t) + (2 * m + 2))
    (hk : k < 2 * m + 3) : J ≤ 2 * t ∧ (J = 2 * t → k < 2 * m + 2) := by
  rcases Nat.lt_or_ge (2 * t) J with hJ | hJ
  · have := Nat.mul_le_mul_left (2 * m + 3) (show 2 * t + 1 ≤ J by omega)
    rw [Nat.mul_succ] at this; omega
  · exact ⟨hJ, fun e => by subst e; omega⟩

theorem wgt_lt (a m d e x1 t : Nat) (hde : d + e = a) (hx1 : x1 < e) (hK1 : x1 + 2 * t * e < d) :
    ∀ p, p < 2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2) →
      wgt a m d e x1 p < a + (2 * a * m + a + d) := by
  intro p hp
  obtain ⟨h2am, h2m1, h2m2, -⟩ := prod_facts' a m
  by_cases p0 : p = 0
  · subst p0; rw [wgt_zero]; omega
  by_cases p1 : p < 2 * m + 3
  · obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
    rw [wgt_col a m d e x1 c (by omega)]
    have := mul_mono a c (2 * m + 1) (by omega); omega
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * m + 3 + q := ⟨p - (2 * m + 3), by omega⟩
    obtain ⟨J, k, hk, rfl⟩ : ∃ J k, k < 2 * m + 3 ∧ q = (2 * m + 3) * J + k :=
      ⟨q / (2 * m + 3), q % (2 * m + 3), Nat.mod_lt _ (by omega), (Nat.div_add_mod q _).symm⟩
    obtain ⟨hJ, -⟩ := blk_bound' m t J k (by omega) hk
    obtain ⟨c1, -⟩ := col_facts' d e x1 t J hK1 hJ
    rw [wgt_blk a m d e x1 J k hk]
    have := mul_mono a k (2 * m + 2) (by omega); omega

theorem wgt_step (a m d e x1 t : Nat) (hde : d + e = a) (hx1 : x1 < e) (hK1 : x1 + 2 * t * e < d) :
    ∀ p, p < 2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2) - 1 →
      wgt a m d e x1 (p + 1) = (wgt a m d e x1 p + a) % (a + (2 * a * m + a + d)) := by
  intro p hp
  obtain ⟨h2am, h2m1, h2m2, h2m3⟩ := prod_facts' a m
  by_cases p0 : p = 0
  · subst p0
    rw [wgt_zero, show (0 : Nat) + 1 = 0 + 1 from rfl, wgt_col a m d e x1 0 (by omega), Nat.zero_mul,
      Nat.add_zero, show 2 * a * m + a + d + (x1 + d) + a = x1 + d + (a + (2 * a * m + a + d)) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases p1 : p < 2 * m + 2
  · obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
    rw [wgt_col a m d e x1 (c + 1) (by omega), wgt_col a m d e x1 c (by omega), Nat.succ_mul c a]
    have := mul_mono a (c + 1) (2 * m + 1) (by omega)
    rw [Nat.succ_mul c a] at this
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases p2 : p = 2 * m + 2
  · subst p2
    rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, wgt_col a m d e x1 (2 * m + 1) (by omega),
      show 2 * m + 1 + 1 + 1 = 2 * m + 3 + ((2 * m + 3) * 0 + 0) by omega,
      wgt_blk a m d e x1 0 0 (by omega), Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
      show x1 + d + (2 * m + 1) * a + a = x1 + (a + (2 * a * m + a + d)) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * m + 3 + q := ⟨p - (2 * m + 3), by omega⟩
    obtain ⟨J, k, hk, rfl⟩ : ∃ J k, k < 2 * m + 3 ∧ q = (2 * m + 3) * J + k :=
      ⟨q / (2 * m + 3), q % (2 * m + 3), Nat.mod_lt _ (by omega), (Nat.div_add_mod q _).symm⟩
    obtain ⟨hJ, hJk⟩ := blk_bound' m t J k (by omega) hk
    obtain ⟨c1, c2⟩ := col_facts' d e x1 t J hK1 hJ
    rw [wgt_blk a m d e x1 J k hk]
    by_cases hk2 : k < 2 * m + 2
    · rw [show 2 * m + 3 + ((2 * m + 3) * J + k) + 1 = 2 * m + 3 + ((2 * m + 3) * J + (k + 1))
        by omega, wgt_blk a m d e x1 J (k + 1) (by omega), Nat.succ_mul k a]
      have := mul_mono a (k + 1) (2 * m + 2) (by omega)
      rw [Nat.succ_mul k a] at this
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hk' : k = 2 * m + 2 := by omega
      subst hk'
      have hJ2 : J < 2 * t := by
        rcases Nat.lt_or_ge J (2 * t) with h | h
        · exact h
        · have : J = 2 * t := by omega
          subst this
          omega
      have c2 := c2 hJ2
      rw [show 2 * m + 3 + ((2 * m + 3) * J + (2 * m + 2)) + 1 = 2 * m + 3 + ((2 * m + 3) * (J + 1) + 0)
        by rw [Nat.mul_succ]; omega, wgt_blk a m d e x1 (J + 1) 0 (by omega), Nat.zero_mul,
        Nat.add_zero, Nat.succ_mul J e,
        show x1 + J * e + (2 * m + 2) * a + a = (x1 + (J * e + e)) + (a + (2 * a * m + a + d)) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem wgt_lows (a m d e x1 t : Nat) (hde : d + e = a) (hx1 : x1 < e) (hK1 : x1 + 2 * t * e < d)
    (hK2 : d ≤ x1 + 2 * t * e + e) :
    lsum (fun p => sgn p * (if wgt a m d e x1 p < 2 * a * m + 2 * d then 1 else 0))
      (List.range (2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2))) = 2 := by
  obtain ⟨h2am, h2m1, h2m2, h2m3⟩ := prod_facts' a m
  rw [show 2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2) =
      1 + ((2 * m + 2) + ((2 * m + 3) * (2 * t) + (2 * m + 2))) by omega,
    lsum_range_add, lsum_range_add, lsum_blocks _ (2 * m + 3) (2 * t) (2 * m + 2)]
  have e0 : lsum (fun p => sgn p * (if wgt a m d e x1 p < 2 * a * m + 2 * d then 1 else 0))
      (List.range 1) = 0 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, lsum, wgt_zero]
    rw [if_neg (by omega)]; rfl
  have e1 : lsum (fun c => sgn (1 + c) *
      (if wgt a m d e x1 (1 + c) < 2 * a * m + 2 * d then 1 else 0)) (List.range (2 * m + 2)) = 1 := by
    rw [lsum_congr_range _ (fun c => sgn (1 + c) * (if c < 2 * m + 1 then 1 else 0)) (2 * m + 2)
      (fun c hc => by
        rw [show wgt a m d e x1 (1 + c) = x1 + d + c * a by
            rw [Nat.add_comm 1 c]; exact wgt_col a m d e x1 c hc,
          ite_iff _ _ (low_iff (x1 + d) a _ (2 * m + 1) (by omega) (by omega) c)]),
      lsum_sgn_prefix 1 (2 * m + 1) (2 * m + 2) (by omega), lsum_sgn_odd]
    rfl
  have e2 : ∀ i, i < 2 * t → lsum (fun k => sgn (1 + (2 * m + 2 + ((2 * m + 3) * i + k))) *
      (if wgt a m d e x1 (1 + (2 * m + 2 + ((2 * m + 3) * i + k))) < 2 * a * m + 2 * d
        then 1 else 0)) (List.range (2 * m + 3)) = 0 := by
    intro i hi
    obtain ⟨c1, c2⟩ := col_facts' d e x1 t i hK1 (by omega)
    have c2 := c2 hi
    rw [lsum_congr_range _ (fun k => sgn ((2 * m + 3 + (2 * m + 3) * i) + k) *
        (if k < 2 * m + 2 then 1 else 0)) (2 * m + 3) (fun k hk => by
        rw [show 1 + (2 * m + 2 + ((2 * m + 3) * i + k)) = 2 * m + 3 + ((2 * m + 3) * i + k) by omega,
          wgt_blk a m d e x1 i k hk,
          ite_iff _ _ (low_iff (x1 + i * e) a _ (2 * m + 2) (by omega) (by omega) k),
          show 2 * m + 3 + ((2 * m + 3) * i + k) = 2 * m + 3 + (2 * m + 3) * i + k by omega]),
      lsum_sgn_prefix _ (2 * m + 2) (2 * m + 3) (by omega),
      show 2 * m + 2 = 2 * (m + 1) by omega, lsum_sgn_even]
  have e3 : lsum (fun k => sgn (1 + (2 * m + 2 + ((2 * m + 3) * (2 * t) + k))) *
      (if wgt a m d e x1 (1 + (2 * m + 2 + ((2 * m + 3) * (2 * t) + k))) <
        2 * a * m + 2 * d then 1 else 0)) (List.range (2 * m + 2)) = 1 := by
    obtain ⟨c1, -⟩ := col_facts' d e x1 t (2 * t) hK1 (by omega)
    rw [lsum_congr_range _ (fun k => sgn ((2 * m + 3 + (2 * m + 3) * (2 * t)) + k) *
        (if k < 2 * m + 1 then 1 else 0)) (2 * m + 2) (fun k hk => by
        rw [show 1 + (2 * m + 2 + ((2 * m + 3) * (2 * t) + k)) =
            2 * m + 3 + ((2 * m + 3) * (2 * t) + k) by omega,
          wgt_blk a m d e x1 (2 * t) k (by omega),
          ite_iff _ _ (low_iff (x1 + 2 * t * e) a _ (2 * m + 1) (by omega) (by omega) k),
          show 2 * m + 3 + ((2 * m + 3) * (2 * t) + k) = 2 * m + 3 + (2 * m + 3) * (2 * t) + k
            by omega]),
      lsum_sgn_prefix _ (2 * m + 1) (2 * m + 2) (by omega), lsum_sgn_odd,
      show 2 * m + 3 + (2 * m + 3) * (2 * t) = 1 + 2 * (m + 1 + (2 * m + 3) * t) by
        rw [Nat.mul_left_comm]; omega,
      sgn_add_even]
    rfl
  rw [e0, e1, lsum_congr_range _ (fun _ => 0) (2 * t) (fun i hi => e2 i hi), lsum_zero_fun, e3]
  rfl

/-- Theorem 40 for `r = a + d > a`, from an explicit window. -/
theorem gap_window_gt (a m d e x1 t : Nat) (hde : d + e = a) (hd : 1 ≤ d) (he : 2 ≤ e)
    (hx1 : x1 < e) (hcop : d % e ≠ 0) (hK1 : x1 + 2 * t * e < d) (hK2 : d ≤ x1 + 2 * t * e + e) :
    ¬ Hamiltonian a (2 * a * m + a + d) (3 * (2 * a * m + a + d) + (a + d)) := by
  obtain ⟨h2am, -, -, -⟩ := prod_facts' a m
  have hlt := wgt_lt a m d e x1 t hde hx1 hK1
  have hinv := ggt_wgt a m d e x1 t hde hd he hx1 hcop hK1
  have hu : (x1 + 2 * d) % a < a := Nat.mod_lt _ (by omega)
  apply not_hamiltonian_of_window a (2 * a * m + a + d) (3 * (2 * a * m + a + d) + (a + d))
    (2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2)) ((x1 + 2 * d) % a) (wgt a m d e x1)
    (by omega) hlt (wgt_step a m d e x1 t hde hx1 hK1)
  · intro p hp q hq h
    have e1 := hinv p hp
    rw [h, hinv q hq] at e1
    exact e1.symm
  · rw [Nat.mul_left_comm]; omega
  · omega
  · rw [show (1 : Nat) = 0 + 1 from rfl, wgt_col a m d e x1 0 (by omega)]; omega
  · omega
  · intro p hp h
    rw [Nat.mod_eq_of_lt (show (x1 + 2 * d) % a < a + (2 * a * m + a + d) by omega)] at h
    have e1 := hinv p hp
    rw [h, ggt_prev a m d e x1 hde hd he hx1 hcop _ (Nat.mod_mod _ _)] at e1
    subst e1
    rw [wgt_zero] at h
    omega
  · rw [lsum_congr_range _ (fun p => 2 * sgn p +
        sgn p * (if wgt a m d e x1 p < 2 * a * m + 2 * d then 1 else 0))
        (2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2)) (fun p hp => by
          rw [mult_eq (a + (2 * a * m + a + d)) _ 2 (2 * a * m + 2 * d) _ (by omega) (hlt p hp)
            (by omega), Int.mul_add, Int.mul_comm (sgn p) _]
          rfl),
      lsum_add_fun, lsum_const_mul, wgt_lows a m d e x1 t hde hx1 hK1 hK2,
      show 2 * m + 3 + (2 * m + 3) * (2 * t) + (2 * m + 2) = 2 * (2 * m + 2 + (2 * m + 3) * t) + 1
        by rw [Nat.mul_left_comm]; omega, lsum_sgn_len]
    omega

/-- **Theorem 40, `r > a`.** If `r = a + d` with `1 ≤ d ≤ a - 2` and `(a - d) ∤ d`, then
`T_{3b+r}(a,b)` with `b = 2am + r` has no Hamiltonian cycle. -/
theorem class_gap_gt (a m d : Nat) (hd : 1 ≤ d) (hda : d + 2 ≤ a) (hcop : d % (a - d) ≠ 0) :
    ¬ Hamiltonian a (2 * a * m + a + d) (3 * (2 * a * m + a + d) + (a + d)) := by
  have he : 2 ≤ a - d := by omega
  have hdm := Nat.div_add_mod d (a - d)
  have hmod := Nat.mod_lt d (show 0 < a - d by omega)
  have e1 : (a - d) * (d / (a - d)) = d / (a - d) * (a - d) := Nat.mul_comm _ _
  by_cases hF : (d / (a - d)) % 2 = 0
  · obtain ⟨t, ht⟩ : ∃ t, d / (a - d) = 2 * t := ⟨d / (a - d) / 2, by omega⟩
    refine gap_window_gt a m d (a - d) 0 t (by omega) hd he (by omega) hcop ?_ ?_
    · rw [← ht]; omega
    · rw [← ht]; omega
  · obtain ⟨t, ht⟩ : ∃ t, d / (a - d) = 2 * t + 1 := ⟨d / (a - d) / 2, by omega⟩
    have e2 : (2 * t + 1) * (a - d) = 2 * t * (a - d) + (a - d) := Nat.succ_mul (2 * t) (a - d)
    rw [ht] at e1 hdm
    refine gap_window_gt a m d (a - d) (a - d - 1) t (by omega) hd he (by omega) hcop ?_ ?_ <;>
      omega


/-- **Theorem 40 (obstruction).** For coprime `a < b` with `b > 2a` and `b mod 2a ∉ {0, ±1}`,
`T_{3b + (b mod 2a)}(a,b)` has no Hamiltonian cycle. -/
theorem class_gap (a b : Nat) (hab : 2 * a < b) (hr1 : 2 ≤ b % (2 * a))
    (hr2 : b % (2 * a) + 2 ≤ 2 * a) (hcop : Nat.gcd a b = 1) :
    ¬ Hamiltonian a b (3 * b + b % (2 * a)) := by
  have hdm := Nat.div_add_mod b (2 * a)
  have hm : 1 ≤ b / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  generalize b % (2 * a) = r at *
  generalize b / (2 * a) = m at *
  subst hdm
  have hdiv : ∀ k, k ∣ a → k ∣ 2 * a * m + r → k ≤ 1 := fun k h1 h2 => by
    have := Nat.dvd_gcd h1 h2
    rw [hcop] at this
    exact Nat.le_of_dvd (by omega) this
  have ha_dvd : ∀ k, k ∣ a → k ∣ 2 * a * m := fun k h =>
    Nat.dvd_trans h ⟨2 * m, by rw [Nat.mul_comm 2 a, Nat.mul_assoc]⟩
  rcases Nat.lt_trichotomy r a with h | h | h
  · refine class_gap_lt a m r hm hr1 h fun h0 => ?_
    have hra := Nat.dvd_of_mod_eq_zero h0
    have := hdiv r hra (Nat.dvd_add (ha_dvd r hra) (Nat.dvd_refl r))
    omega
  · subst h
    have := hdiv r (Nat.dvd_refl r) (Nat.dvd_add (ha_dvd r (Nat.dvd_refl r)) (Nat.dvd_refl r))
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, r = a + d := ⟨r - a, by omega⟩
    rw [← Nat.add_assoc]
    refine class_gap_gt a m d (by omega) (by omega) fun h0 => ?_
    have hed := Nat.dvd_of_mod_eq_zero h0
    have hea : a - d ∣ a := by
      have := Nat.dvd_add hed (Nat.dvd_refl (a - d))
      rwa [show d + (a - d) = a by omega] at this
    have := hdiv (a - d) hea (Nat.dvd_add (ha_dvd _ hea) (Nat.dvd_add hea hed))
    omega

/-- Theorem 11 and Theorem 17 with `q = 2` are the cases `a = 3` and `r = a ± 1`; two instances. -/
theorem class_gap_examples : ¬ Hamiltonian 3 8 26 ∧ ¬ Hamiltonian 5 17 58 :=
  ⟨class_gap 3 8 (by decide) (by decide) (by decide) (by decide),
    class_gap 5 17 (by decide) (by decide) (by decide) (by decide)⟩

end TwoJump

#print axioms TwoJump.class_gap_lt
#print axioms TwoJump.class_gap_gt
#print axioms TwoJump.class_gap
#print axioms TwoJump.class_gap_examples
