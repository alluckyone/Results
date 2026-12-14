import ToeplitzSeed

namespace Toeplitz

/-- Quotient–remainder form of the paper's theorem, with its natural domain. -/
theorem classification (a n : Nat) (ha : 2≤a) :
    let m := 2*a+1
    let q := n/m
    let r := n%m
    Hamiltonian a n ↔
      (r=0 ∧ 1≤q) ∨ (0<r ∧ a≤q ∧ ¬ (3≤a ∧ n=2*a*(a+1))) := by
  have H := consecutive_classification a n (by omega)
  simp only [Predicted,if_neg (by omega : a≠1)] at H
  dsimp
  rw [H]
  omega

/-- Least integer from which every graph in the family is Hamiltonian. -/
def Conductor (a C : Nat) : Prop :=
  (∀ n, C≤n → Hamiltonian a n) ∧ ∀ c, c<C → ∃ n, c≤n ∧ ¬ Hamiltonian a n

theorem conductor_one : Conductor 1 3 := by
  refine ⟨fun n hn => (a1_iff n).2 hn, fun c hc => ⟨2,by omega,?_⟩⟩
  exact fewer_than_three 1 2 (by decide)

theorem conductor_two : Conductor 2 10 := by
  refine ⟨?_, fun c hc => ⟨9,by omega,?_⟩⟩
  · intro n hn
    have H := classification 2 n (by decide)
    dsimp at H
    apply H.2
    have q : 2≤n/5 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    change n%5=0 ∧ 1≤n/5 ∨ 0<n%5 ∧ 2≤n/5 ∧ ¬ (3≤2 ∧ n=12)
    omega
  · have H := classification 2 9 (by decide)
    exact fun G => (by decide : ¬ ((9%5=0 ∧ 1≤9/5) ∨ (0<9%5 ∧ 2≤9/5 ∧ ¬ (3≤2 ∧ 9=12)))) (H.1 G)

theorem conductor_general (a : Nat) (ha : 3≤a) : Conductor a (2*a*(a+1)+1) := by
  refine ⟨?_,fun c hc => ⟨2*a*(a+1),by omega,central_hole a ha⟩⟩
  intro n hn
  apply (classification a n (by omega)).2
  have e := central_eq a
  have Q : a≤n/(2*a+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  omega

#print axioms classification
#print axioms conductor_one
#print axioms conductor_two
#print axioms conductor_general

end Toeplitz
