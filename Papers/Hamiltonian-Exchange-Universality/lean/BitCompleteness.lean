import BitGenerator
import BitGraph
import BitMembership
import ShortMoves
import Wrochna

namespace Exchange.FixedCeiling
open BitMachine

/-- A total binary function on the same machine model as `StackPSpace`.
Count the final halt too. The whole output is on the right stack, with
no extra symbols or saved work. The halt bit is not the output. -/
def StackPTime (f : Word → Word) :=
  ∃ (M : Machine 0) (c d : Nat), ∀ x, ∃ (u : M.Config) (t : Nat) (b : Bool),
    t+1 ≤ clock c d x.length ∧
    M.Trace (clock c d x.length) (M.start x) u t ∧ M.step u = .inl b ∧
    u.left = [] ∧ u.right = (f x).map Sum.inl

def StackComplete (P : Language) :=
  StackPSpace P ∧ ∀ L, StackPSpace L → ∃ f, StackPTime f ∧ ∀ x, P (f x) ↔ L x

theorem BitMachine.Time.stack {f : Word → Word} (h : Time (fun x => x) f) : StackPTime f := by
  obtain ⟨p,c,d,run⟩ := h.machine
  refine ⟨p.machine,c,d,fun x => ?_⟩
  obtain ⟨t,bound,path,halt⟩ := run x
  exact ⟨_,t,_,bound,path,halt,rfl,rfl⟩

theorem Generator.graphTime {q k : Nat} {H : WordCNF.Digraph q} (g : Generator q)
    {z : Word → Source H} (ok : ∀ x, g.source H x = some (z x)) (hk : 1 ≤ k) :
    StackPTime (fun x => ((z x).binary hk).out) := by
  have input := g.sourceTime (e := fun x => x) ok
  exact (input.trans ((writer H hk).pull z)).stack

/-- One digraph for all languages, one generator per language, and one
binary reduction per fixed ceiling. Both yes and no instances satisfy
the graph promises. Only the raw input `x` is supplied to the machine. -/
theorem graph_reduction :
    ∃ q, ∃ H : WordCNF.Digraph q, ∀ L, StackPSpace L → ∃ g : Generator q,
      ∀ k (hk : 1 ≤ k), ∃ f, StackPTime f ∧ ∀ x,
        (graphLanguage k (f x) ↔ L x) ∧
        (∃ z, g.source H x = some z ∧ f x = (z.binary hk).out) ∧
        (f x).length ≤ bitLimit q k * (g.fuel x)^2 ∧
        ∃ I, f x = Codec.packet.bits I ∧ I.valid k ∧
          I.graph.Banded (7 * Layout.width q k) ∧
          I.graph.ShortMoves k (3 * Layout.width q k) ∧ (I.yes k ↔ L x) := by
  obtain ⟨q,H,hard⟩ := wrochna
  refine ⟨q,H,fun L h => ?_⟩
  obtain ⟨g,works⟩ := hard L h
  let z := fun x => Classical.choose (works x)
  have ok (x) : g.source H x = some (z x) ∧ ((z x).yes ↔ L x) :=
    Classical.choose_spec (works x)
  refine ⟨g,fun k hk => ⟨_,g.graphTime (fun x => (ok x).1) hk,fun x => ?_⟩⟩
  obtain ⟨emitted,yes⟩ := ok x
  have len := g.length_bound emitted
  have bits := ((z x).binary_bound hk).2.1
  obtain ⟨_,_,_,valid,answer⟩ := (z x).quadratic hk
  exact ⟨((z x).graph_iff hk).trans yes,⟨_,emitted,rfl⟩,
    Nat.le_trans bits (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len 2)),
    ((z x).reduce hk).out,rfl,valid,(z x).banded hk,(z x).short_moves hk,answer.trans yes⟩

/-- Hardness is independent of answers off the promise. The same two
bounds work for every source language and every such extension. -/
theorem promise_complete (k : Nat) (hk : 1 ≤ k) :
    ∃ b d, ∀ P, StackPSpace P →
      (∀ I : Instance Label, I.valid k → I.graph.Banded b → I.graph.ShortMoves k d →
        (P (Codec.packet.bits I) ↔ I.yes k)) → StackComplete P := by
  obtain ⟨q,_,hard⟩ := graph_reduction
  refine ⟨7 * Layout.width q k,3 * Layout.width q k,fun P p agrees => ⟨p,fun L h => ?_⟩⟩
  obtain ⟨_,all⟩ := hard L h
  obtain ⟨f,t,ok⟩ := all k hk
  refine ⟨f,t,fun x => ?_⟩
  obtain ⟨_,_,_,I,packet,valid,band,moves,yes⟩ := ok x
  rw [packet,agrees I valid band moves,yes]

theorem graph_complete (k : Nat) (hk : 1 ≤ k) : StackComplete (graphLanguage k) := by
  obtain ⟨_,_,complete⟩ := promise_complete k hk
  exact complete _ (graph_stack_pspace k) (fun I ok _ _ => graph_answer k I ok.simple)

#print axioms BitMachine.Time.stack
#print axioms Generator.graphTime
#print axioms graph_reduction
#print axioms promise_complete
#print axioms graph_complete
end Exchange.FixedCeiling
