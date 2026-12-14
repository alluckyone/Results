import Lean
set_option warningAsError true
namespace GateAudit

inductive Flux | neg | zero | pos deriving DecidableEq

def Adj (a b : Flux) : Prop := ¬ (a = .neg ∧ b = .pos)
inductive Walk : Flux → List Flux → Flux → Prop
  | done (a : Flux) : Walk a [a] a
  | step {a b c : Flux} {xs : List Flux} :
      Adj a b → Walk b xs c → Walk a (a::xs) c

theorem mustCross {a b : Flux} {xs : List Flux} (p : Walk a xs b)
    (ha : a = .neg) (hb : b = .pos) : Flux.zero ∈ xs := by
  induction p with
  | done t => rw [ha] at hb; cases hb
  | @step a b c xs h tail ih =>
      cases b with
      | neg => exact List.mem_cons.mpr (Or.inr (ih rfl hb))
      | pos => exact False.elim (h ⟨ha,rfl⟩)
      | zero =>
          apply List.mem_cons.mpr
          right
          cases tail with
          | done _ => exact List.mem_cons_self
          | step _ _ => exact List.mem_cons_self

theorem projectionBound (a g s n : Nat) (hg : 1 ≤ g) (hs : s ≤ 1)
    (h : a+g-s ≤ n) : a ≤ n := by omega

theorem gateForcesTour (a g s n : Nat) (ha : 1 ≤ a) (hgate : n ≤ g)
    (hs : s ≤ 1) (h : a+g-s ≤ n) : a=1 ∧ g=n ∧ s=1 := by omega

/-- Arbitrary coupled moves are allowed, so long as the gate projection
cannot jump from negative to positive flux. -/
theorem ceilingCertificate {S : Type} {xs : List S}
    (flux : S → Flux) (proj : Walk .neg (xs.map flux) .pos)
    (a g seam : S → Nat) (n : Nat)
    (positive : ∀ x ∈ xs, 1 ≤ a x)
    (zeroHeight : ∀ x ∈ xs, flux x = .zero → n ≤ g x)
    (bit : ∀ x ∈ xs, seam x ≤ 1)
    (bound : ∀ x ∈ xs, a x+g x-seam x ≤ n) :
    ∃ x ∈ xs, a x=1 ∧ g x=n ∧ seam x=1 := by
  obtain ⟨x,hx,fx⟩ := List.mem_map.mp (mustCross proj rfl rfl)
  exact ⟨x,hx,gateForcesTour _ _ _ _ (positive x hx) (zeroHeight x hx fx) (bit x hx) (bound x hx)⟩

theorem detourBudget (n before after gate : Nat) (hb : n-1 ≤ before)
    (ha : n-1 ≤ after) (hg : 2 ≤ gate) : 2*n ≤ before+after+gate := by omega

#print axioms mustCross
#print axioms projectionBound
#print axioms gateForcesTour
#print axioms ceilingCertificate
#print axioms detourBudget
end GateAudit
