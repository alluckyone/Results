import WrochnaLoader
import WrochnaInterpreter
import WrochnaTable

namespace Exchange.Rewriting.Universal
open FixedCeiling Virtual

def coefficient (M : Machine 0) (c : Nat) :=
  2*(program M).length + 15*(table M).length + (pcs M).length + 15 + (keys M).length*(c+1)

private theorem space (M : Machine 0) (c d n : Nat) :
    2*(program M).length + (table M).length + 7*n + 5 ≤ clock (coefficient M c) d n ∧
    reserve M (clock c d n) ≤ clock (coefficient M c) d n := by
  let a := 2*(program M).length + 15*(table M).length + (pcs M).length
  have eq : clock (coefficient M c) d n =
      a*(n+1)^(d+1) + 16*(n+1)^(d+1) + (keys M).length*clock c d n := by
    rw [clock,show coefficient M c + 1 = a + 16 + (keys M).length*(c+1) by
      unfold coefficient a; omega,Nat.add_mul,Nat.add_mul a,Nat.mul_assoc (keys M).length]
    rfl
  have h : n+1 ≤ (n+1)^(d+1) := by
    have e := Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ d+1 by omega)
    rwa [Nat.pow_one] at e
  have l := Nat.le_mul_of_pos_right a (show 0 < (n+1)^(d+1) by omega)
  rw [eq,reserve]
  unfold a at l ⊢
  constructor <;> omega

/-- One fixed binary-input two-stack machine. The program and the
space coefficient can depend on the input machine, never on `x`.
The exponent of the polynomial space bound is unchanged. -/
theorem universal : Interpreter interpreter.machine := by
  intro M c d
  refine ⟨program M,coefficient M c,d,fun x b h => ?_⟩
  obtain ⟨load,bound⟩ := space M c d x.length
  have r := simulate h bound
  have v := (boot x M).run (by
    rw [Controller.weight_view,List.length_map,List.length_append]
    omega) r
  exact Controller.implement v rfl

#print axioms universal
end Exchange.Rewriting.Universal

namespace Exchange.FixedCeiling
open WordCNF Rewriting

def wordGraph := Deck.machineGraph Universal.interpreter.machine

theorem hard_words (L : Language) (h : StackPSpace L) :
    ∃ g : Generator (width (Tape.Letter Universal.interpreter.machine)), ∀ x,
      ∃ z, g.source wordGraph x = some z ∧ (z.yes ↔ L x) := by
  rw [wordGraph,Deck.machineGraph_eq]
  exact (hard_of_interpreter Universal.universal).words L h

/-- Fixed-digraph word hardness in precisely the machine, clock and
paired-column conventions of `Transfer`. -/
theorem wrochna : Wrochna := ⟨_,wordGraph,hard_words⟩

/-- The same generator works simultaneously for every positive ceiling.
The polynomial bound is for the charged writer, not a machine translation
of the graph construction or search. -/
theorem stack_transfer :
    ∃ q, ∃ H : Digraph q, ∀ L, StackPSpace L → ∃ g : Generator q, ∀ x,
      ∀ k (hk : 1 ≤ k), ∃ p, g.compile H hk x = some p ∧
        p.time ≤ ((g.d+39+binaryLimit q k)*(g.c+1)^2)*(x.length+1)^((g.d+1)*2) ∧
        p.out.length ≤ bitLimit q k * (g.fuel x)^2 ∧
        (∃ I, p.out = Codec.packet.bits I ∧ I.valid k ∧ (I.yes k ↔ L x)) ∧
        ∃ b, solveBits k p.out = some b ∧ (b = true ↔ L x) := by
  obtain ⟨q,H,hard⟩ := wrochna
  refine ⟨q,H,fun L h => ?_⟩
  obtain ⟨g,works⟩ := hard L h
  refine ⟨g,fun x k hk => ?_⟩
  obtain ⟨z,e,yes⟩ := works x
  have len := g.length_bound e
  obtain ⟨time,bits,I,packet,valid,answer⟩ := z.binary_bound hk
  obtain ⟨b,result,correct⟩ := z.binary_decision hk
  rw [Generator.compile,e]
  exact ⟨_,rfl,g.total_cost k x len time,
    Nat.le_trans bits (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len 2)),
    ⟨I,packet,valid,answer.trans yes⟩,b,result,correct.trans yes⟩

#print axioms hard_words
#print axioms wrochna
#print axioms stack_transfer
end Exchange.FixedCeiling
