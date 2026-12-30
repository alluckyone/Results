import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DecoratedCap22Audit

def states (s : Fin 6) (i : Fin 4) : Fin 4 :=
  let xs : List (Fin 4) :=
    match s.val with
    | 0 => [1, 2, 3, 0]
    | 1 => [1, 3, 0, 2]
    | 2 => [2, 0, 3, 1]
    | 3 => [2, 3, 1, 0]
    | 4 => [3, 0, 1, 2]
    | _ => [3, 2, 0, 1]
  xs.getD i.val 0

def adjacent (s t : Fin 6) : Prop :=
  ((List.finRange 4).filter (fun i => decide (states s i = states t i))).length = 1

instance (s t : Fin 6) : Decidable (adjacent s t) := by
  unfold adjacent
  infer_instance

theorem two_ports_determine_state :
    ∀ p q : Fin 4, p ≠ q → ∀ s t : Fin 6,
      states s p = states t p → states s q = states t q → s = t := by
  decide

theorem distinct_states_same_port_are_adjacent :
    ∀ p : Fin 4, ∀ s t : Fin 6, s ≠ t →
      states s p = states t p → adjacent s t := by
  decide

theorem ordered_extension_bounded :
    ∀ p q a b : Fin 4,
      p ≠ q → a ≠ p → b ≠ p → a ≠ b →
      ∃ s ∈ List.finRange 6, ∃ t ∈ List.finRange 6, adjacent s t ∧ states s p = a ∧
        states t p = b ∧ states s q = states t q := by
  decide

theorem ordered_extension :
    ∀ p q a b : Fin 4,
      p ≠ q → a ≠ p → b ≠ p → a ≠ b →
      ∃ s t : Fin 6, adjacent s t ∧ states s p = a ∧
        states t p = b ∧ states s q = states t q := by
  intro p q a b hp ha hb hab
  obtain ⟨s, _, t, _, h⟩ := ordered_extension_bounded p q a b hp ha hb hab
  exact ⟨s,t,h⟩

theorem branches_cannot_touch (a b : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ¬ (a + b ≤ 5) := by omega

theorem active_branch_side (a b : Nat) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (h : a + b ≤ 5) : a = 3 ∧ b = 2 := by omega

theorem max_three_sites (e f k : Nat) (he : 2 ≤ e) (hf : 2 ≤ f)
    (h : e + f + k ≤ 5) : k ≤ 1 := by omega

theorem triple_requires_unit_middle (e f m : Nat) (he : 2 ≤ e)
    (hf : 2 ≤ f) (hm : 1 ≤ m) (h : e + f + m ≤ 5) :
    e = 2 ∧ f = 2 ∧ m = 1 := by omega

theorem interval_sum (a b n : Nat) (h : n ≤ a + b) :
    ∃ i j : Nat, i ≤ a ∧ j ≤ b ∧ n = i + j := by
  by_cases hna : n ≤ a
  · exact ⟨n, 0, hna, Nat.zero_le b, by omega⟩
  · exact ⟨a, n-a, Nat.le_refl a, by omega, by omega⟩

end DecoratedCap22Audit

#print axioms DecoratedCap22Audit.two_ports_determine_state
#print axioms DecoratedCap22Audit.distinct_states_same_port_are_adjacent
#print axioms DecoratedCap22Audit.ordered_extension
#print axioms DecoratedCap22Audit.branches_cannot_touch
#print axioms DecoratedCap22Audit.active_branch_side
#print axioms DecoratedCap22Audit.max_three_sites
#print axioms DecoratedCap22Audit.triple_requires_unit_middle
#print axioms DecoratedCap22Audit.interval_sum
