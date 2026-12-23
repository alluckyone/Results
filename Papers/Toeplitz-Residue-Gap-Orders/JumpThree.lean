/-
Two infinite families of orders where `T_n(3,b)` is not Hamiltonian although it
has a spanning 2-factor (the 2-factor half is a finite check, not proved here).

* `gap_three_two`:  `b ≡ 2 (mod 6)`, `b ≥ 8`:  `T_{3b+2}(3,b)` has no Hamiltonian cycle.
* `gap_three_four`: `b ≡ 4 (mod 6)`, `b ≥ 10`: `T_{3b+4}(3,b)` has no Hamiltonian cycle.

Both use an independent set `P` with `|N(P)| ≤ |P|` and a vertex outside
`P ∪ N(P)`, as in `not_hamiltonian_of_certificate`, but with `P` and the
neighbour set given by arithmetic predicates rather than lists. Write
`L = b + 3` and `o` for the offset of `x` in its block of `L` labels. Then `P`
is the offsets `o ≡ 1, 2 (mod 6)` (resp. `0, 1`) up to `b - 1` (resp. `b - 3`),
and the neighbours are the offsets three further on plus one extra offset.
-/
import DoubleOrder

namespace TwoJump

/-- An arithmetic Hall-type certificate: `P` independent, its neighbours in `M`,
`∑ ([P] - [M]) ≥ 0`, and a vertex outside both. -/
theorem not_hamiltonian_of_pred (a b n : Nat) (P M : Nat → Prop) [DecidablePred P]
    [DecidablePred M] (p u : Nat)
    (hdisj : ∀ x, x < n → P x → ¬ M x)
    (hind : ∀ x y, x < n → y < n → P x → Adj a b x y → M y)
    (hsum : 0 ≤ lsum (fun x => (if P x then 1 else 0) - (if M x then 1 else 0))
      (List.range n))
    (hp : p < n) (hpP : P p) (hu : u < n) (huP : ¬ P u) (huM : ¬ M u) :
    ¬ Hamiltonian a b n := by
  rintro ⟨x, l, _, hd, hm, hr⟩
  let w : Nat → Int := fun v => (if P v then 1 else 0) - (if M v then 1 else 0)
  let Q : Nat → Prop := fun v => P v ∨ M v
  have hstep : ∀ s t, s < n → t < n → Adj a b s t →
      w s + w t ≤ 0 ∧ (w s + w t = 0 → (Q s ↔ Q t)) := by
    intro s t hs ht hst
    have hts : Adj a b t s := by unfold Adj at *; omega
    by_cases sP : P s
    · have tM := hind s t hs ht sP hst
      have tP : ¬ P t := fun h => hdisj t ht h tM
      have sM := hdisj s hs sP
      simp [w, Q, sP, tM, tP, sM]
    · by_cases tP : P t
      · have sM := hind t s ht hs tP hts
        have tM := hdisj t ht tP
        simp [w, Q, sP, tM, tP, sM]
      · by_cases sM : M s <;> by_cases tM : M t <;> simp [w, Q, sP, tP, sM, tM]
  have hx : x < n := (hm x).1 (List.mem_cons_self ..)
  have R := route_constant a b n w Q hstep x hx l x (fun v hv => (hm v).1 hv) hr
  have perm := perm_of_nodup_members (x::l) (List.range n) hd List.nodup_range
    (fun v => by rw [hm v, List.mem_range])
  have hsum2 : pairSum w x x l = 2 * lsum w (List.range n) := by
    rw [pairSum_eq, lsum_perm _ perm]; omega
  have hz : pairSum w x x l = 0 := by have := R.1; have : 0 ≤ lsum w (List.range n) := hsum; omega
  have C := R.2 hz
  have Cp := C p ((hm p).2 hp)
  have Cu := C u ((hm u).2 hu)
  rcases Cu.2 (Cp.1 (Or.inl hpP)) with h | h
  · exact huP h
  · exact huM h

/-! ### Sums over blocks -/

theorem lsum_congr_range (f g : Nat → Int) :
    ∀ k, (∀ c, c < k → f c = g c) → lsum f (List.range k) = lsum g (List.range k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [List.range_succ, lsum_append, lsum_append, ih (fun c hc => h c (by omega))]
    simp only [lsum, h k (by omega)]

/-- Blocks of six with vanishing sum. -/
theorem lsum_six (g h : Nat → Int) (hh : h 0 + h 1 + h 2 + h 3 + h 4 + h 5 = 0) :
    ∀ k, (∀ o, o < 6*k → g o = h (o % 6)) → lsum g (List.range (6*k)) = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hg
    have I := ih (fun o ho => hg o (by omega))
    have S := lsum_range_add g (6*k) 6
    rw [show 6*k + 6 = 6*(k+1) by omega] at S
    rw [S, I]
    have e : ∀ c, c < 6 → g (6*k + c) = h c := fun c hc => by
      rw [hg (6*k + c) (by omega)]; congr 1; omega
    show 0 + (g (6*k + 0) + (g (6*k + 1) + (g (6*k + 2) + (g (6*k + 3) + (g (6*k + 4) +
      (g (6*k + 5) + 0)))))) = 0
    rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
      e 5 (by omega)]
    omega

theorem lsum_four (f : Nat → Int) :
    lsum f (List.range 4) = f 0 + (f 1 + (f 2 + (f 3 + 0))) := rfl

theorem lsum_five (f : Nat → Int) :
    lsum f (List.range 5) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) := rfl

theorem lsum_two (f : Nat → Int) : lsum f (List.range 2) = f 0 + (f 1 + 0) := rfl

theorem lsum_seven (f : Nat → Int) :
    lsum f (List.range 7) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0)))))) := rfl

/-- Offset of `x` in its block of `b + 3` labels (first three blocks). -/
def off3 (b x : Nat) : Nat :=
  if x < b + 3 then x else if x < 2*(b+3) then x - (b+3) else x - 2*(b+3)

/-! ### `b ≡ 2 (mod 6)`, order `3b + 2` -/

/-- Weight on offsets: `+1` on `P`, `-1` on its neighbours. -/
def g2 (b o : Nat) : Int :=
  (if o ≤ b - 1 ∧ (o % 6 = 1 ∨ o % 6 = 2) then 1 else 0) -
  (if (o ≤ b + 2 ∧ (o % 6 = 4 ∨ o % 6 = 5)) ∨ o = b + 1 then 1 else 0)

def h2 (r : Nat) : Int :=
  if r = 1 ∨ r = 2 then 1 else if r = 4 ∨ r = 5 then -1 else 0

theorem g2_full (b : Nat) (hb : b % 6 = 2) (hb8 : 8 ≤ b) :
    lsum (g2 b) (List.range (b + 3)) = -1 := by
  have S := lsum_range_add (g2 b) (b - 2) 5
  rw [show b - 2 + 5 = b + 3 by omega] at S
  rw [S, show b - 2 = 6 * ((b - 2) / 6) by omega,
    lsum_six (g2 b) h2 (by decide) _ (fun o ho => by
      unfold g2 h2; (repeat' split) <;> omega)]
  rw [lsum_five, show 6 * ((b - 2) / 6) = b - 2 by omega]
  have e0 : g2 b (b - 2 + 0) = 0 := by unfold g2; (repeat' split) <;> omega
  have e1 : g2 b (b - 2 + 1) = 1 := by unfold g2; (repeat' split) <;> omega
  have e2 : g2 b (b - 2 + 2) = 0 := by unfold g2; (repeat' split) <;> omega
  have e3 : g2 b (b - 2 + 3) = -1 := by unfold g2; (repeat' split) <;> omega
  have e4 : g2 b (b - 2 + 4) = -1 := by unfold g2; (repeat' split) <;> omega
  rw [e0, e1, e2, e3, e4]; decide

theorem g2_last (b : Nat) (hb : b % 6 = 2) (hb8 : 8 ≤ b) :
    lsum (g2 b) (List.range (b - 4)) = 2 := by
  have S := lsum_range_add (g2 b) (b - 8) 4
  rw [show b - 8 + 4 = b - 4 by omega] at S
  rw [S, show b - 8 = 6 * ((b - 8) / 6) by omega,
    lsum_six (g2 b) h2 (by decide) _ (fun o ho => by
      unfold g2 h2; (repeat' split) <;> omega)]
  rw [lsum_four, show 6 * ((b - 8) / 6) = b - 8 by omega]
  have e0 : g2 b (b - 8 + 0) = 0 := by unfold g2; (repeat' split) <;> omega
  have e1 : g2 b (b - 8 + 1) = 1 := by unfold g2; (repeat' split) <;> omega
  have e2 : g2 b (b - 8 + 2) = 1 := by unfold g2; (repeat' split) <;> omega
  have e3 : g2 b (b - 8 + 3) = 0 := by unfold g2; (repeat' split) <;> omega
  rw [e0, e1, e2, e3]; decide

/-- The weight of label `x`. -/
def wt2 (b x : Nat) : Int := g2 b (off3 b x)

/-- **`T_{3b+2}(3,b)` is not Hamiltonian for `b ≡ 2 (mod 6)`, `b ≥ 8`.** -/
theorem gap_three_two (b : Nat) (hb : b % 6 = 2) (hb8 : 8 ≤ b) :
    ¬ Hamiltonian 3 b (3*b + 2) := by
  apply not_hamiltonian_of_pred 3 b (3*b + 2)
    (fun x => off3 b x ≤ b - 1 ∧ (off3 b x % 6 = 1 ∨ off3 b x % 6 = 2))
    (fun x => (off3 b x ≤ b + 2 ∧ (off3 b x % 6 = 4 ∨ off3 b x % 6 = 5)) ∨ off3 b x = b + 1)
    1 0
  · intro x _ hP hN; omega
  · intro x y hx hy hP hxy
    unfold Adj at hxy
    revert hP; unfold off3
    (repeat' split) <;> omega
  · show 0 ≤ lsum (wt2 b) (List.range (3*b + 2))
    have B0 : lsum (wt2 b) (List.range (b + 3)) = -1 := by
      rw [lsum_congr_range (wt2 b) (g2 b) (b + 3) (fun c hc => by
        unfold wt2 off3; rw [if_pos hc])]
      exact g2_full b hb hb8
    have B1 : lsum (fun c => wt2 b (b + 3 + c)) (List.range (b + 3)) = -1 := by
      rw [lsum_congr_range (fun c => wt2 b (b + 3 + c)) (g2 b) (b + 3) (fun c hc => by
        show g2 b (off3 b (b + 3 + c)) = g2 b c
        unfold off3; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega)]
      exact g2_full b hb hb8
    have B2 : lsum (fun c => wt2 b (b + 3 + (b + 3) + c)) (List.range (b - 4)) = 2 := by
      rw [lsum_congr_range (fun c => wt2 b (b + 3 + (b + 3) + c)) (g2 b) (b - 4) (fun c hc => by
        show g2 b (off3 b (b + 3 + (b + 3) + c)) = g2 b c
        unfold off3; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega)]
      exact g2_last b hb hb8
    rw [show 3*b + 2 = (b + 3) + (b + 3) + (b - 4) by omega, lsum_range_add, lsum_range_add,
      B0, B1, B2]
    decide
  · omega
  · unfold off3; simp; omega
  · omega
  · unfold off3; simp
  · unfold off3; simp

/-! ### `b ≡ 4 (mod 6)`, order `3b + 4` -/

def g4 (b o : Nat) : Int :=
  (if o ≤ b - 3 ∧ (o % 6 = 0 ∨ o % 6 = 1) then 1 else 0) -
  (if (o ≤ b ∧ (o % 6 = 3 ∨ o % 6 = 4)) ∨ o = b + 1 then 1 else 0)

def h4 (r : Nat) : Int :=
  if r = 0 ∨ r = 1 then 1 else if r = 3 ∨ r = 4 then -1 else 0

theorem g4_full (b : Nat) (hb : b % 6 = 4) (hb10 : 10 ≤ b) :
    lsum (g4 b) (List.range (b + 3)) = -1 := by
  have S := lsum_range_add (g4 b) (b - 4) 7
  rw [show b - 4 + 7 = b + 3 by omega] at S
  rw [S, show b - 4 = 6 * ((b - 4) / 6) by omega,
    lsum_six (g4 b) h4 (by decide) _ (fun o ho => by
      unfold g4 h4; (repeat' split) <;> omega)]
  rw [lsum_seven, show 6 * ((b - 4) / 6) = b - 4 by omega]
  have e0 : g4 b (b - 4 + 0) = 1 := by unfold g4; (repeat' split) <;> omega
  have e1 : g4 b (b - 4 + 1) = 1 := by unfold g4; (repeat' split) <;> omega
  have e2 : g4 b (b - 4 + 2) = 0 := by unfold g4; (repeat' split) <;> omega
  have e3 : g4 b (b - 4 + 3) = -1 := by unfold g4; (repeat' split) <;> omega
  have e4 : g4 b (b - 4 + 4) = -1 := by unfold g4; (repeat' split) <;> omega
  have e5 : g4 b (b - 4 + 5) = -1 := by unfold g4; (repeat' split) <;> omega
  have e6 : g4 b (b - 4 + 6) = 0 := by unfold g4; (repeat' split) <;> omega
  rw [e0, e1, e2, e3, e4, e5, e6]; decide

theorem g4_last (b : Nat) (hb : b % 6 = 4) (hb10 : 10 ≤ b) :
    lsum (g4 b) (List.range (b - 2)) = 2 := by
  have S := lsum_range_add (g4 b) (b - 4) 2
  rw [show b - 4 + 2 = b - 2 by omega] at S
  rw [S, show b - 4 = 6 * ((b - 4) / 6) by omega,
    lsum_six (g4 b) h4 (by decide) _ (fun o ho => by
      unfold g4 h4; (repeat' split) <;> omega)]
  rw [lsum_two, show 6 * ((b - 4) / 6) = b - 4 by omega]
  have e0 : g4 b (b - 4 + 0) = 1 := by unfold g4; (repeat' split) <;> omega
  have e1 : g4 b (b - 4 + 1) = 1 := by unfold g4; (repeat' split) <;> omega
  rw [e0, e1]; decide

def wt4 (b x : Nat) : Int := g4 b (off3 b x)

/-- **`T_{3b+4}(3,b)` is not Hamiltonian for `b ≡ 4 (mod 6)`, `b ≥ 10`.** -/
theorem gap_three_four (b : Nat) (hb : b % 6 = 4) (hb10 : 10 ≤ b) :
    ¬ Hamiltonian 3 b (3*b + 4) := by
  apply not_hamiltonian_of_pred 3 b (3*b + 4)
    (fun x => off3 b x ≤ b - 3 ∧ (off3 b x % 6 = 0 ∨ off3 b x % 6 = 1))
    (fun x => (off3 b x ≤ b ∧ (off3 b x % 6 = 3 ∨ off3 b x % 6 = 4)) ∨ off3 b x = b + 1)
    0 2
  · intro x _ hP hN; omega
  · intro x y hx hy hP hxy
    unfold Adj at hxy
    revert hP; unfold off3
    (repeat' split) <;> omega
  · show 0 ≤ lsum (wt4 b) (List.range (3*b + 4))
    have B0 : lsum (wt4 b) (List.range (b + 3)) = -1 := by
      rw [lsum_congr_range (wt4 b) (g4 b) (b + 3) (fun c hc => by
        unfold wt4 off3; rw [if_pos hc])]
      exact g4_full b hb hb10
    have B1 : lsum (fun c => wt4 b (b + 3 + c)) (List.range (b + 3)) = -1 := by
      rw [lsum_congr_range (fun c => wt4 b (b + 3 + c)) (g4 b) (b + 3) (fun c hc => by
        show g4 b (off3 b (b + 3 + c)) = g4 b c
        unfold off3; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega)]
      exact g4_full b hb hb10
    have B2 : lsum (fun c => wt4 b (b + 3 + (b + 3) + c)) (List.range (b - 2)) = 2 := by
      rw [lsum_congr_range (fun c => wt4 b (b + 3 + (b + 3) + c)) (g4 b) (b - 2) (fun c hc => by
        show g4 b (off3 b (b + 3 + (b + 3) + c)) = g4 b c
        unfold off3; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega)]
      exact g4_last b hb hb10
    rw [show 3*b + 4 = (b + 3) + (b + 3) + (b - 2) by omega, lsum_range_add, lsum_range_add,
      B0, B1, B2]
    decide
  · omega
  · unfold off3; simp
  · omega
  · unfold off3; simp
  · unfold off3; simp; omega

#print axioms gap_three_two
#print axioms gap_three_four

end TwoJump
