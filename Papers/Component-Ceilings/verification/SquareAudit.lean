import Lean
set_option warningAsError true
namespace SquareAudit
def bit (b : Bool) : Nat := if b then 1 else 0

def valid (xIn yIn xOut yOut ab bc cd da : Bool) : Prop :=
  bit xIn + bit ab + bit da = 2 ∧ bit yIn + bit ab + bit bc = 2 ∧
  bit yOut + bit bc + bit cd = 2 ∧ bit xOut + bit cd + bit da = 2

theorem flux (x y u v ab bc cd da : Bool) (h : valid x y u v ab bc cd da) :
    bit x + bit v = bit y + bit u := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  omega

theorem zeroTable (i o ab bc cd da : Bool) :
    valid i i o o ab bc cd da ↔
      (i = false ∧ o = false ∧ ab = true ∧ bc = true ∧ cd = true ∧ da = true) ∨
      (i = true ∧ o = false ∧ ab = false ∧ bc = true ∧ cd = true ∧ da = true) ∨
      (i = false ∧ o = true ∧ ab = true ∧ bc = true ∧ cd = false ∧ da = true) ∨
      (i = true ∧ o = true ∧ ab = true ∧ bc = false ∧ cd = true ∧ da = false) ∨
      (i = true ∧ o = true ∧ ab = false ∧ bc = true ∧ cd = false ∧ da = true) := by
  cases i <;> cases o <;> cases ab <;> cases bc <;> cases cd <;> cases da <;>
    simp [valid, bit]

theorem negUnique (ab bc cd da : Bool) :
    valid false true false true ab bc cd da ↔
      ab = true ∧ bc = false ∧ cd = true ∧ da = true := by
  cases ab <;> cases bc <;> cases cd <;> cases da <;> simp [valid, bit]

theorem posUnique (ab bc cd da : Bool) :
    valid true false true false ab bc cd da ↔
      ab = true ∧ bc = true ∧ cd = true ∧ da = false := by
  cases ab <;> cases bc <;> cases cd <;> cases da <;> simp [valid, bit]

/-- The hypotheses count the five local types, cap-bearing cycles and penalties.
The identification of graph cycles with capped interface paths is separate. -/
theorem ringCost (z l q b h c w : Nat) (balanced : l = q)
    (cycles : 2*(z+b)+l+q ≤ 2*c) (weights : l+h ≤ w) :
    z+l+q+b+h ≤ c+w := by omega

/-- With a seam bit s, subtracting s counts the two joined cycles only once.
Under positivity, each projection's count is bounded by the joint count. -/
theorem seamProjects (a g s : Nat) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hs : s ≤ 1) : a ≤ a+g-s ∧ g ≤ a+g-s := by omega

#print axioms flux
#print axioms zeroTable
#print axioms negUnique
#print axioms posUnique
#print axioms ringCost
#print axioms seamProjects
end SquareAudit
