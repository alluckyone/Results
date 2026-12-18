import WrochnaLookup

namespace Exchange.Rewriting.Universal
open Virtual FixedCeiling Machine

private def instructions (a b c : List Bool) :=
  store .pc a ++ store .left b ++ store .right c ++ [.again]

private theorem play (a b c : List Bool) (p s : List Token) (l r : List Bool) :
    Journey .execute (loaded (instructions a b c ++ p) s (triple [] l r))
      (.select .pc) (loaded (s ++ instructions a b c ++ p) [] (triple a (b++l) (c++r)))
      (5*(s ++ instructions a b c).length+3) := by
  let s₁ := s ++ store .pc a
  let s₂ := s₁ ++ store .left b
  let s₃ := s₂ ++ store .right c
  have x := deposit .pc a (store .left b ++ (store .right c ++ .again :: p)) s (triple [] l r)
  have y := deposit .left b (store .right c ++ .again :: p) s₁ (triple a l r)
  have z := deposit .right c (.again :: p) s₂ (triple a (b++l) r)
  simp only [add_pc,List.append_nil] at x
  simp only [add_left] at y
  simp only [add_right] at z
  have d := execute_one p s₃ (triple a (b++l) (c++r)) .again
  have e := rewind p (s₃ ++ [.again]) (triple a (b++l) (c++r))
  have h := (((x.trans y).trans z).trans d).trans e
  simp only [instructions,s₃,s₂,s₁,List.append_assoc,List.singleton_append] at h ⊢
  exact h.grow (by simp; omega)

variable {M : Machine 0}

private theorem step {u v : M.Config} {w} (d : M.step u = .inr (v,w)) :
    Journey (.select .pc) (current u) (.select .pc) (current v)
      (14*(table M).length+6) := by
  obtain ⟨p,s,e,h⟩ := search u
  rw [Machine.step] at d
  cases k : M.code u.pc u.left.head? u.right.head? with
  | halt => rw [k] at d; contradiction
  | step j x y t =>
    rw [k] at d
    cases d
    rw [line,k] at e h
    have g := play (state M j) (replacement M u.left.head? x) (replacement M u.right.head? y)
      p s (rest M u.left) (rest M u.right)
    rw [← edit,← edit] at g
    simp only [instructions] at g
    rw [← e] at g
    have len := congrArg List.length e
    simp only [List.length_append] at len
    exact (h.trans g).grow (by simp only [List.length_append]; omega)

private theorem finish {u : M.Config} {b} (d : M.step u = .inl b) :
    ∃ B, Journey (.select .pc) (current u) (.stop b) B (14*(table M).length+6) := by
  obtain ⟨p,s,e,h⟩ := search u
  rw [Machine.step] at d
  cases k : M.code u.pc u.left.head? u.right.head? with
  | halt y =>
    rw [k] at d
    cases d
    rw [line,k] at h
    have endRun := h.trans (execute_one p s (remaining u) (.halt b))
    exact ⟨_,endRun.grow (by omega)⟩
  | step => rw [k] at d; contradiction

attribute [local instance 2000] instBEqOfDecidableEq

private theorem upper_bound (M : Machine 0) (l : List (Symbol M.extra)) :
    (upper M l).length ≤ (keys M).length*l.length+1 := by
  induction l with
  | nil => simp [upper]
  | cons a l ih =>
    have size : (symbol M (some a)).length ≤ (keys M).length := by
      have := List.idxOf_lt_length (listed_key M (some a))
      simp [symbol,unary]
      omega
    rw [head,rest,List.head?_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

def reserve (M : Machine 0) (B : Nat) :=
  15*(table M).length + (pcs M).length + 8 + (keys M).length*B

private theorem enough {u : M.Config} {B : Nat} (size : u.left.length+u.right.length ≤ B) :
    weight (current u)+(14*(table M).length+6) ≤ reserve M B := by
  have pc : (state M u.pc).length ≤ (pcs M).length := by
    have := List.idxOf_lt_length (listed_pc M u.pc)
    simp [state,unary]
    omega
  have l := upper_bound M u.left
  have r := upper_bound M u.right
  have t := Nat.mul_le_mul_left (keys M).length size
  rw [Nat.mul_add] at t
  simp only [weight,current,loaded,triple,List.length_map,List.reverse_nil,List.length_nil,reserve]
  omega

/-- A linear cell bound for every input machine. All extra space for
a lookup, even at the end of the program, is independent of the run. -/
theorem simulate {u : M.Config} {b : Bool} {B cap : Nat}
    (h : M.Halts B u b) (room : reserve M B ≤ cap) :
    interpreter.Stops cap (.select .pc) (current u) b := by
  induction h with
  | done size d =>
    obtain ⟨_,j⟩ := finish d
    have bound := Nat.le_trans (enough size) room
    exact j.run bound (.done (Nat.le_trans j.size bound) rfl)
  | more size d _ ih => exact (step d).run (Nat.le_trans (enough size) room) ih

#print axioms simulate
end Exchange.Rewriting.Universal
