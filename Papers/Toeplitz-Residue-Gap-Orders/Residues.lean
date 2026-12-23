/-
Residue-class certificates for two-jump Toeplitz graphs (Theorem 12 of the README).

Modulo `a + b` every edge of `T_n(a,b)` changes the residue by `+a` or by `+b`.  A set `R` of
residues disjoint from `N ⊇ (R + a) ∪ (R + b)` therefore gives an independent set (the classes of
`R`) whose neighbours lie in the classes of `N`, and Theorem 3 (`not_hamiltonian_of_pred`) applies.
ResidueCensus.lean instantiates the theorem at every residue-certified order with `b ≤ 11`.
-/
import DoubleOrder
import JumpThree

namespace TwoJump

/-- **Residue-class certificates.** If no residue of `R` lies in `N`, `N` contains `R + a` and
`R + b` modulo `a + b`, the classes of `R` have at least as many vertices below `n` as those of `N`,
and some vertex below `n` lies in neither, then `T_n(a,b)` has no Hamiltonian cycle. -/
theorem not_hamiltonian_of_residues (a b n : Nat) (R N : Nat → Bool) (p u : Nat) (ha : 0 < a)
    (hdisj : ∀ r, r < a + b → R r = true → N r = false)
    (hplus : ∀ r, r < a + b → R r = true → N ((r + a) % (a + b)) = true)
    (hminus : ∀ r, r < a + b → R r = true → N ((r + b) % (a + b)) = true)
    (hsum : 0 ≤ lsum (fun x => (if R (x % (a + b)) = true then 1 else 0)
      - (if N (x % (a + b)) = true then 1 else 0)) (List.range n))
    (hp : p < n) (hpR : R (p % (a + b)) = true)
    (hu : u < n) (huR : R (u % (a + b)) = false) (huN : N (u % (a + b)) = false) :
    ¬ Hamiltonian a b n := by
  have hL : 0 < a + b := by omega
  refine not_hamiltonian_of_pred a b n (fun x => R (x % (a + b)) = true)
    (fun x => N (x % (a + b)) = true) p u ?_ ?_ hsum hp hpR hu ?_ ?_
  · intro x _ h
    simp [hdisj _ (Nat.mod_lt _ hL) h]
  · intro x y _ _ h hadj
    have hx := Nat.mod_lt x hL
    have P1 := hplus _ hx h
    have P2 := hminus _ hx h
    rw [Nat.mod_add_mod] at P1 P2
    show N (y % (a + b)) = true
    unfold Adj at hadj
    rcases hadj with e | e | e | e
    · rw [← e]; exact P1
    · have : x + b = y + (a + b) := by omega
      rw [this, Nat.add_mod_right] at P2; exact P2
    · rw [← e]; exact P2
    · have : x + a = y + (a + b) := by omega
      rw [this, Nat.add_mod_right] at P1; exact P1
  · simp [huR]
  · simp [huN]

/-- Theorem 11 again, at its smallest orders: `T_26(3,8)` and `T_34(3,10)`. -/
theorem residue_examples : ¬ Hamiltonian 3 8 26 ∧ ¬ Hamiltonian 3 10 34 :=
  ⟨not_hamiltonian_of_residues 3 8 26 (fun r => [1, 2, 7].elem r)
      (fun r => [4, 5, 9, 10].elem r) 1 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    not_hamiltonian_of_residues 3 10 34 (fun r => [0, 1, 6, 7].elem r)
      (fun r => [3, 4, 9, 10, 11].elem r) 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end TwoJump

#print axioms TwoJump.not_hamiltonian_of_residues
#print axioms TwoJump.residue_examples
