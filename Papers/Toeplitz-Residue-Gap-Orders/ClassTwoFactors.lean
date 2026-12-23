/-
Theorem 40 of the README in Lean, end to end: for coprime `a < b` with `b > 2a` and
`b mod 2a ∉ {0, 1, 2a - 1}`, the order `n = 3b + (b mod 2a)` has a spanning 2-factor but no
Hamiltonian cycle.

The obstruction is `class_gap` (ClassGapsGeneral.lean).  This file proves the 2-factor, for every
`b = 2am + r` with `m ≥ 1`, `1 ≤ r < 2a` and `r ≠ a`, coprime or not.  Write `x = ib + j` (row
`i ≤ 3`, column `j < b`) and `j = ap + s` (ladder `s < a`, height `p`).  Column `j` is a top column
if `j + a ≥ b`; in ladder `s` that happens exactly at the largest height `K(s)` (`top40`).  A ladder
is deficient (`D40`) if it has an odd number of columns and one entry in row 3, square (`Q40`) if it
has an even number of columns and two entries in row 3, and plain otherwise.

The 2-factor of the README proof is given by edge indicators, `A40c` for the `a`-edges `{x, x+a}` and
`B40c` for the `b`-edges `{x, x+b}`:
- row 0 is a path along each ladder, closed by the `b`-edges at its two ends;
- rows 1 and 2 alternate along each ladder, with the parities chosen so that the cycles close;
- a deficient ladder gives up `(2,s)` and `(3,s)`, which instead go next to the top column
  `b - a + s` of another ladder (the `a`-edges from rows 1 and 2 at a top column `j`, to the
  deficient ladder `j + a - b` of the next row);
- a square ladder closes through its two entries in row 3.

`two_factor_class` checks the degree of every vertex: it splits on the class of the ladder, on
whether the column is a top column, on the height and on the row, and closes every case with
`omega`.  `class_gap_order` combines it with `class_gap`.
-/
import TwoFactors
import ClassGapsGeneral

namespace TwoJump

/-- Ladder `s` is deficient. -/
def D40 (a r s : Nat) : Prop := (r < a ∧ s < r) ∨ (a < r ∧ r - a ≤ s)

/-- Ladder `s` is square (two entries in row 3). -/
def Q40 (a r s : Nat) : Prop := a < r ∧ s < r - a

instance (a r s : Nat) : Decidable (D40 a r s) := by unfold D40; infer_instance
instance (a r s : Nat) : Decidable (Q40 a r s) := by unfold Q40; infer_instance

/-- The `a`-edge `{x, x+a}` at row `i`, ladder `s`, height `p` (column `j = ap + s`). -/
def A40c (a b r i s p : Nat) : Prop :=
  (i = 0 ∧ a * p + s + a < b) ∨
  (i = 1 ∧ ((a * p + s + a < b ∧ (D40 a r s ∧ p % 2 = 0 ∨ ¬ D40 a r s ∧ p % 2 = 1)) ∨
    (b ≤ a * p + s + a ∧ D40 a r (a * p + s + a - b)))) ∨
  (i = 2 ∧ ((a * p + s + a < b ∧ (D40 a r s ∧ p % 2 = 1 ∨
      ¬ D40 a r s ∧ p % 2 = 0 ∧ (2 ≤ p ∨ ¬ Q40 a r s))) ∨
    (b ≤ a * p + s + a ∧ D40 a r (a * p + s + a - b)))) ∨
  (i = 3 ∧ Q40 a r s ∧ p = 0)

/-- The `b`-edge `{x, x+b}` at row `i`, ladder `s`, height `p`. -/
def B40c (a b r i s p : Nat) : Prop :=
  (i = 0 ∧ (p = 0 ∨ b ≤ a * p + s + a)) ∨
  (i = 1 ∧ (¬ D40 a r s ∨ 1 ≤ p) ∧ ¬ (b ≤ a * p + s + a ∧ D40 a r (a * p + s + a - b))) ∨
  (i = 2 ∧ (Q40 a r s ∧ p ≤ 1 ∨ D40 a r s ∧ p = 0))

instance (a b r i s p : Nat) : Decidable (A40c a b r i s p) := by unfold A40c; infer_instance
instance (a b r i s p : Nat) : Decidable (B40c a b r i s p) := by unfold B40c; infer_instance

def A40 (a b r x : Nat) : Bool := decide (A40c a b r (x / b) (x % b % a) (x % b / a))
def B40 (a b r x : Nat) : Bool := decide (B40c a b r (x / b) (x % b % a) (x % b / a))

/-- Division by `b` of `bi + j` with `j < b`. -/
theorem dm40 (b i j : Nat) (hj : j < b) : (b * i + j) / b = i ∧ (b * i + j) % b = j := by
  have hb : 0 < b := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The row, ladder and height of `y = bi + (ap + s)`. -/
theorem idx40 (a b y i s p : Nat) (hs : s < a) (hj : a * p + s < b) (hy : y = b * i + (a * p + s)) :
    y / b = i ∧ y % b % a = s ∧ y % b / a = p := by
  have h1 := dm40 b i (a * p + s) hj
  rw [← hy] at h1
  obtain ⟨e1, e2⟩ := h1
  have h2 := dm40 a p s hs
  rw [e2]; exact ⟨e1, h2.2, h2.1⟩

/-- Every `y` is `bi + (ap + s)` with `s < a` and `ap + s < b`. -/
theorem decomp40 (a b y : Nat) (ha : 0 < a) (hb : 0 < b) : ∃ i p s, s < a ∧ a * p + s < b ∧
    y = b * i + (a * p + s) := by
  refine ⟨y / b, y % b / a, y % b % a, Nat.mod_lt _ ha, ?_, ?_⟩
  · rw [Nat.div_add_mod]; exact Nat.mod_lt _ hb
  · rw [Nat.div_add_mod, Nat.div_add_mod]

/-- Height facts: column `ap + s` is a top column exactly at height `K`. -/
theorem top40 (a s p K b E : Nat) (hE : a * K = E) (h1 : s + E < b) (h2 : b ≤ s + E + a)
    (hj : a * p + s < b) : (b ≤ a * p + s + a ∧ p = K ∧ a * p = E) ∨ (a * p + s + a < b ∧ p < K) := by
  rcases Nat.lt_or_ge K p with h | h
  · have := Nat.mul_le_mul_left a (show K + 1 ≤ p by omega)
    rw [Nat.mul_succ, hE] at this; omega
  · rcases Nat.lt_or_ge p K with h' | h'
    · have := Nat.mul_le_mul_left a (show p + 1 ≤ K by omega)
      rw [Nat.mul_succ, hE] at this; omega
    · have : p = K := by omega
      subst this; omega


/-- What `omega` needs to know about the product `ap`. -/
theorem mulc40 (a p : Nat) : (p = 0 ∧ a * p = 0) ∨ (p = 1 ∧ a * p = a) ∨
    (2 ≤ p ∧ 2 * a ≤ a * p) := by
  rcases p with _ | _ | q
  · simp
  · simp
  · right; right; rw [Nat.mul_succ, Nat.mul_succ]; omega

theorem predm40 (a p : Nat) (h : 1 ≤ p) : a * (p - 1) + a = a * p := by
  rw [← Nat.mul_succ]; congr 1; omega

/-- The four rows. -/
theorem rowc40 (b i : Nat) (h : i ≤ 3) : (i = 0 ∧ b * i = 0) ∨ (i = 1 ∧ b * i = b) ∨
    (i = 2 ∧ b * i = 2 * b) ∨ (i = 3 ∧ b * i = 3 * b) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> omega

set_option hygiene false in
/-- Unfold the edge indicators at one vertex, split the remaining conditions and close by `omega`. -/
macro "fin40" : tactic =>
  `(tactic| (clear Fa0 Fa1 Fb hra; simp only [A40c, B40c, hDf, hQ, c3, tt, nt, false_and, true_and, false_or, or_false,
      and_true, and_false, true_or, or_true, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
    (repeat' split) <;> omega))

set_option hygiene false in
/-- The cases of the height (`0`, `1`, at least `2`) and the row of a vertex. -/
macro "body40" : tactic =>
  `(tactic| (
    rcases P0 with ⟨hp, hp'⟩ | ⟨hp, hp'⟩ | ⟨hp, hp'⟩
    · rcases BI with ⟨rfl, hbi⟩ | ⟨rfl, hbi⟩ | ⟨rfl, hbi⟩ | ⟨rfl, hbi⟩
      · have hxa : ¬ a ≤ x := by omega
        have hxb : ¬ b ≤ x := by omega
        simp only [hxa, hxb, false_and, ↓reduceIte]; fin40
      all_goals
        have hxa : a ≤ x := by omega
        have hxb : b ≤ x := by omega
        obtain ⟨g1, g2⟩ := Fa0 hxa hp
        have g3 := Nat.div_add_mod (b + s - a) a
        obtain ⟨h1, h2, h3⟩ := Fb hxb
        have nb1 : b ≤ a * ((b + s - a) / a) + (b + s - a) % a + a := by omega
        have nb2 : ¬ a * ((b + s - a) / a) + (b + s - a) % a + a < b := by omega
        have nb3 : a * ((b + s - a) / a) + (b + s - a) % a + a - b = s := by omega
        simp only [g1, g2, h1, h2, h3, hxa, hxb, true_and]
        simp only [A40c, B40c, nb1, nb2, nb3]
        fin40
    all_goals
      have hxa : a ≤ x := by omega
      obtain ⟨g1, g2, g3⟩ := Fa1 hxa (by omega)
      have := predm40 a p (by omega)
      have nb1 : a * (p - 1) + s + a < b := by omega
      have nb2 : ¬ b ≤ a * (p - 1) + s + a := by omega
      rcases BI with ⟨rfl, hbi⟩ | ⟨rfl, hbi⟩ | ⟨rfl, hbi⟩ | ⟨rfl, hbi⟩
      · have hxb : ¬ b ≤ x := by omega
        simp only [g1, g2, g3, hxa, hxb, true_and, false_and, ↓reduceIte]
        simp only [A40c, B40c, nb1, nb2]
        fin40
      all_goals
        have hxb : b ≤ x := by omega
        obtain ⟨h1, h2, h3⟩ := Fb hxb
        simp only [g1, g2, g3, h1, h2, h3, hxa, hxb, true_and]
        simp only [A40c, B40c, nb1, nb2]
        fin40))

set_option hygiene false in
/-- Top column or not. -/
macro "main40" : tactic =>
  `(tactic| (
    rcases T with ⟨tt, t2, t3⟩ | ⟨t1, t2⟩
    · have nt : ¬ a * p + s + a < b := by omega
      body40
    · have tt : ¬ b ≤ a * p + s + a := by omega
      have nt : a * p + s + a < b := t1
      body40))

set_option maxHeartbeats 4000000 in
/-- Theorem 40, 2-factor: for `b = 2am + r` with `m ≥ 1`, `1 ≤ r < 2a`, `r ≠ a`, the order `3b + r`. -/
theorem two_factor_class (a b m r : Nat) (ha : 0 < a) (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hr2 : r < 2 * a)
    (hra : r ≠ a) (hb : b = 2 * (a * m) + r) : TwoFactor a b (3 * b + r) := by
  have hb0 : 0 < b := by omega
  have h2m : a * (2 * m) = 2 * (a * m) := Nat.mul_left_comm a 2 m
  have hM : a ≤ a * m := by
    have := Nat.mul_le_mul_left a hm
    rwa [Nat.mul_one] at this
  refine ⟨A40 a b r, B40 a b r, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, p, s, hs, hj, hy⟩ := decomp40 a b x ha hb0
    obtain ⟨e1, e2, e3⟩ := idx40 a b x i s p hs hj hy
    have P0 := mulc40 a p
    simp only [A40, decide_eq_true_eq, e1, e2, e3, A40c, D40, Q40] at hx
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | rfl | h4
    all_goals omega
  · intro x hx
    obtain ⟨i, p, s, hs, hj, hy⟩ := decomp40 a b x ha hb0
    obtain ⟨e1, e2, e3⟩ := idx40 a b x i s p hs hj hy
    have P0 := mulc40 a p
    simp only [B40, decide_eq_true_eq, e1, e2, e3, B40c, D40, Q40] at hx
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | h4
    all_goals omega
  · intro x hx
    obtain ⟨i, p, s, hs, hj, hy⟩ := decomp40 a b x ha hb0
    obtain ⟨e1, e2, e3⟩ := idx40 a b x i s p hs hj hy
    have hi : i ≤ 3 := by
      rcases Nat.lt_or_ge i 4 with h | h
      · omega
      · have := Nat.mul_le_mul_left b h; omega
    have BI := rowc40 b i hi
    have P0 := mulc40 a p
    have Fb : b ≤ x → (x - b) / b = i - 1 ∧ (x - b) % b % a = s ∧ (x - b) % b / a = p := by
      intro h
      have : 1 ≤ i := by omega
      have := predm40 b i this
      exact idx40 a b (x - b) (i - 1) s p hs hj (by omega)
    have Fa1 : a ≤ x → 1 ≤ p → (x - a) / b = i ∧ (x - a) % b % a = s ∧ (x - a) % b / a = p - 1 := by
      intro _ h
      have := predm40 a p h
      exact idx40 a b (x - a) i s (p - 1) hs (by omega) (by omega)
    have Fa0 : a ≤ x → p = 0 → (x - a) / b = i - 1 ∧ (x - a) % b = b + s - a := by
      intro h h0
      have h1 : 1 ≤ i := by omega
      have h2 := predm40 b i h1
      have h4 : a * p = 0 := by rw [h0, Nat.mul_zero]
      have h3 : x - a = b * (i - 1) + (b + s - a) := by
        clear Fb Fa1 BI P0 e1 e2 e3; omega
      rw [h3]; exact dm40 b (i - 1) (b + s - a) (by omega)
    have T1 : r < a → s < r → (b ≤ a * p + s + a ∧ p = 2 * m ∧ a * p = 2 * (a * m)) ∨
        (a * p + s + a < b ∧ p < 2 * m) :=
      fun _ _ => top40 a s p (2 * m) b (2 * (a * m)) h2m (by omega) (by omega) hj
    have T2 : r < a → r ≤ s → (b ≤ a * p + s + a ∧ p = 2 * m - 1 ∧ a * p = 2 * (a * m) - a) ∨
        (a * p + s + a < b ∧ p < 2 * m - 1) := by
      intro _ _
      have := predm40 a (2 * m) (by omega)
      exact top40 a s p (2 * m - 1) b (2 * (a * m) - a) (by omega) (by omega) (by omega) hj
    have T3 : a < r → s < r - a → (b ≤ a * p + s + a ∧ p = 2 * m + 1 ∧ a * p = 2 * (a * m) + a) ∨
        (a * p + s + a < b ∧ p < 2 * m + 1) := by
      intro _ _
      have : a * (2 * m + 1) = a * (2 * m) + a := Nat.mul_succ a (2 * m)
      exact top40 a s p (2 * m + 1) b (2 * (a * m) + a) (by omega) (by omega) (by omega) hj
    have T4 : a < r → r - a ≤ s → (b ≤ a * p + s + a ∧ p = 2 * m ∧ a * p = 2 * (a * m)) ∨
        (a * p + s + a < b ∧ p < 2 * m) :=
      fun _ _ => top40 a s p (2 * m) b (2 * (a * m)) h2m (by omega) (by omega) hj
    simp only [deg2, A40, B40, decide_eq_true_eq, e1, e2, e3]
    have CL : (r < a ∧ s < r) ∨ (r < a ∧ r ≤ s) ∨ (a < r ∧ s < r - a) ∨ (a < r ∧ r - a ≤ s) := by
      clear T1 T2 T3 T4 Fb Fa1 Fa0 BI P0; omega
    rcases CL with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have hDf : ∀ t, D40 a r t ↔ t < r := fun t => by unfold D40; omega
      have hQ : ¬ Q40 a r s := by unfold Q40; omega
      have c3 : s < r := c2
      have T := T1 c1 c2
      clear T1 T2 T3 T4
      main40
    · have hDf : ∀ t, D40 a r t ↔ t < r := fun t => by unfold D40; omega
      have hQ : ¬ Q40 a r s := by unfold Q40; omega
      have c3 : ¬ s < r := by omega
      have T := T2 c1 c2
      clear T1 T2 T3 T4
      main40
    · have hDf : ∀ t, D40 a r t ↔ r - a ≤ t := fun t => by unfold D40; omega
      have hQ : Q40 a r s := by unfold Q40; omega
      have c3 : ¬ r - a ≤ s := by omega
      have T := T3 c1 c2
      clear T1 T2 T3 T4
      main40
    · have hDf : ∀ t, D40 a r t ↔ r - a ≤ t := fun t => by unfold D40; omega
      have hQ : ¬ Q40 a r s := by unfold Q40; omega
      have c3 : r - a ≤ s := c2
      have T := T4 c1 c2
      clear T1 T2 T3 T4
      main40

/-- Theorem 40, end to end: the residue gap orders `3b + (b mod 2a)` in every class. -/
theorem class_gap_order (a b : Nat) (hab : 2 * a < b) (hr1 : 2 ≤ b % (2 * a))
    (hr2 : b % (2 * a) + 2 ≤ 2 * a) (hcop : Nat.gcd a b = 1) :
    TwoFactor a b (3 * b + b % (2 * a)) ∧ ¬ Hamiltonian a b (3 * b + b % (2 * a)) := by
  refine ⟨?_, class_gap a b hab hr1 hr2 hcop⟩
  have hdm := Nat.div_add_mod b (2 * a)
  have hm : 1 ≤ b / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hra : b % (2 * a) ≠ a := by
    intro h
    have hdiv : a ∣ b := ⟨2 * (b / (2 * a)) + 1, by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm a 2]; omega⟩
    rw [Nat.gcd_eq_left hdiv] at hcop
    omega
  refine two_factor_class a b (b / (2 * a)) (b % (2 * a)) (by omega) hm (by omega) (by omega) hra ?_
  rw [← Nat.mul_assoc]; omega

theorem class_gap_order_examples : (TwoFactor 3 8 26 ∧ ¬ Hamiltonian 3 8 26) ∧
    (TwoFactor 5 17 58 ∧ ¬ Hamiltonian 5 17 58) :=
  ⟨class_gap_order 3 8 (by decide) (by decide) (by decide) (by decide),
    class_gap_order 5 17 (by decide) (by decide) (by decide) (by decide)⟩

end TwoJump

#print axioms TwoJump.two_factor_class
#print axioms TwoJump.class_gap_order
