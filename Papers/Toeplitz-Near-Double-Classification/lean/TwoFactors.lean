/-
Spanning 2-factors of two-jump Toeplitz graphs, and the first gap family end to end.

`TwoFactor a b n` says that `T_n(a,b)` has a spanning 2-factor: a set of `a`-edges `{x, x+a}`
(`A x`) and `b`-edges `{x, x+b}` (`B x`) inside `0, ..., n-1` such that every vertex meets exactly
two of them.  For `a ≠ b` these are distinct edges of a simple graph, so their union is a disjoint
union of cycles through all vertices.

`two_factor_double` proves Theorem 2's 2-factor for `2a < b`: each ladder's boundary rectangle
(the `a`-edges inside a row, the end rungs).  `no_two_factor_double` proves the converse for
`b < 2a < 2b` by a local argument at the vertices `0, a, b, a + b, b - a`, and
`two_factor_double_iff` states Theorem 2 in full.  With `not_hamiltonian_double` (DoubleOrder.lean)
this gives `gap_double`: for `2 ≤ a`, `2a < b` and `a ∤ b`, the order `2b` has a spanning
2-factor but no Hamiltonian cycle.
-/
import DoubleOrder

namespace TwoJump

/-- The degree of `x` in the edge sets `A` (`a`-edges `{x, x+a}`) and `B` (`b`-edges `{x, x+b}`). -/
def deg2 (a b : Nat) (A B : Nat → Bool) (x : Nat) : Nat :=
  (if A x = true then 1 else 0) + (if a ≤ x ∧ A (x - a) = true then 1 else 0) +
    (if B x = true then 1 else 0) + (if b ≤ x ∧ B (x - b) = true then 1 else 0)

/-- `T_n(a,b)` has a spanning 2-factor. -/
def TwoFactor (a b n : Nat) : Prop :=
  ∃ A B : Nat → Bool, (∀ x, A x = true → x + a < n) ∧ (∀ x, B x = true → x + b < n) ∧
    ∀ x, x < n → deg2 a b A B x = 2

/-- Theorem 2, 2-factor: for `2a < b` the boundary rectangles of the ladders. -/
theorem two_factor_double (a b : Nat) (ha : 1 ≤ a) (h : 2 * a < b) : TwoFactor a b (2 * b) := by
  refine ⟨fun x => decide (x < 2 * b ∧ x % b + a < b),
    fun x => decide (x < b ∧ (x < a ∨ b ≤ x + a)), ?_, ?_, ?_⟩
  · intro x hx
    simp only [decide_eq_true_eq] at hx
    rcases Nat.lt_or_ge x b with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hx; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hx; omega
  · intro x hx
    simp only [decide_eq_true_eq] at hx
    omega
  · intro x hx
    unfold deg2
    simp only [decide_eq_true_eq]
    rcases Nat.lt_or_ge x b with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
      by_cases h2 : a ≤ x
      · rw [Nat.mod_eq_of_lt (show x - a < b by omega)]
        (repeat' split) <;> omega
      · (repeat' split) <;> omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (show x - b < b by omega)]
      by_cases h2 : b ≤ x - a
      · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (show x - a - b < b by omega)]
        (repeat' split) <;> omega
      · rw [Nat.mod_eq_of_lt (show x - a < b by omega)]
        (repeat' split) <;> omega

/-- Theorem 2, converse: for `b < 2a < 2b` there is no spanning 2-factor.  Vertices `0` and `a+b`
have degree 2 in the graph, which forces `{0,a}`, `{0,b}`, `{a,a+b}`, `{b,a+b}`; then `a` and `b`
cannot use `{a,2a}` and `{b-a,b}`, but `b-a` has only the neighbours `b` and `2b-a`. -/
theorem no_two_factor_double (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (h2 : b < 2 * a) :
    ¬ TwoFactor a b (2 * b) := by
  rintro ⟨A, B, hA, hB, hdeg⟩
  have nB : ∀ x, b ≤ x → B x = false := fun x hx => by
    cases h : B x
    · rfl
    · have := hB x h; omega
  have nA : ∀ x, 2 * b ≤ x + a → A x = false := fun x hx => by
    cases h : A x
    · rfl
    · have := hA x h; omega
  have d0 := hdeg 0 (by omega)
  have dab := hdeg (a + b) (by omega)
  have da := hdeg a (by omega)
  have db := hdeg b (by omega)
  have dba := hdeg (b - a) (by omega)
  have e1 : (a ≤ 0) = False := eq_false (by omega)
  have e2 : (b ≤ 0) = False := eq_false (by omega)
  have e3 : (b ≤ a) = False := eq_false (by omega)
  have e4 : (a ≤ b - a) = False := eq_false (by omega)
  have e5 : (b ≤ b - a) = False := eq_false (by omega)
  have e6 : (a ≤ a + b) = True := eq_true (by omega)
  have e7 : (b ≤ a + b) = True := eq_true (by omega)
  have e8 : (a ≤ a) = True := eq_true (Nat.le_refl a)
  have e9 : (a ≤ b) = True := eq_true (by omega)
  have e10 : (b ≤ b) = True := eq_true (Nat.le_refl b)
  have s1 : a + b - a = b := by omega
  have s2 : a + b - b = a := by omega
  simp only [deg2, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, s1, s2, Nat.sub_self,
    nA (a + b) (by omega), nB (a + b) (by omega), nB b (Nat.le_refl b), false_and, true_and,
    Bool.false_eq_true, if_false] at d0 dab da db dba
  revert d0 dab da db dba
  cases A 0 <;> cases B 0 <;> cases A a <;> cases B a <;> cases A b <;> cases A (b - a) <;>
    cases B (b - a) <;> simp

/-- **Theorem 2 in full**: for `1 ≤ a < b` with `2a ≠ b`, `T_{2b}(a,b)` has a spanning 2-factor
exactly when `2a < b`.  (No coprimality is needed.) -/
theorem two_factor_double_iff (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (h2 : 2 * a ≠ b) :
    TwoFactor a b (2 * b) ↔ 2 * a < b := by
  refine ⟨fun h => ?_, two_factor_double a b ha⟩
  rcases Nat.lt_or_ge (2 * a) b with h' | h'
  · exact h'
  · exact absurd h (no_two_factor_double a b ha hab (by omega))

/-- **The order `2b` is a gap order** (Theorem 2 with `not_hamiltonian_double`): for `2 ≤ a`,
`2a < b` and `a ∤ b`, `T_{2b}(a,b)` has a spanning 2-factor but no Hamiltonian cycle. -/
theorem gap_double (a b : Nat) (ha : 2 ≤ a) (h : 2 * a < b) (hb : b % a ≠ 0) :
    TwoFactor a b (2 * b) ∧ ¬ Hamiltonian a b (2 * b) :=
  ⟨two_factor_double a b (by omega) h, not_hamiltonian_double a b ha (by omega) hb⟩

end TwoJump

#print axioms TwoJump.two_factor_double
#print axioms TwoJump.no_two_factor_double
#print axioms TwoJump.two_factor_double_iff
#print axioms TwoJump.gap_double
