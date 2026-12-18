import BitTrace

namespace Exchange.FixedCeiling

/-- A total extension of the promise problem. Require a canonical
packet and a well-formed simple graph. Do not require the hardness
promises (or use the supplied tour) to decide reachability. -/
def graphLanguage (k : Nat) (w : List Bool) : Prop :=
  ∃ I : Instance Label, w = Codec.packet.bits I ∧ I.graph.well ∧ I.yes k

namespace BitMachine
open Eval

theorem graph_time : Time instanceBits (fun I => table I.graph) := by
  have h := Time.id instanceBits
  exact h.fst.pair h.snd.fst

namespace Eval

theorem boot : Time instanceBits (fun i => state i.graph [.call (firstJob i)] []) := by
  have z := Time.id instanceBits
  have pair := z.snd.snd.fst.pair z.snd.snd.snd.fst
  have j : Time instanceBits (fun i => job (firstJob i)) :=
    (Time.const _ (num 0)).pair (graph_time.edges.length.pair pair)
  exact ((j.cons true).pair (.const _ [])).pair (graph_time.pair (.const _ []))

theorem polynomial : Small instanceBits (fun i => limit i.graph (allowance i)) := by
  have recs : Small instanceBits records := by
    apply (Small.input _).le
    intro i
    have := rows.lower vertex i.graph.vs
    have := rows.lower edge i.graph.es
    have := rows.lower edge i.start
    have := rows.lower edge i.goal
    simp only [records,Table.input,instanceBits,pack_size]
    omega
  have two := Small.const instanceBits 2
  have h := ((two.mul recs).add (.const _ 3)).add (recs.mul (recs.add two))
  have s := h.mul (((Small.const _ 21).mul recs).add (.const _ 32))
  have a := (Small.const _ 8).mul (s.mul ((two.mul (.input _)).add (.const _ 1)))
  exact ((two.mul a).add (two.mul graph_time.size)).add two

theorem search {J : Type} (p : J → Packet) (k : Nat) (b : J → Bool)
    (run : ∀ j, (p j).solve k = some (b j)) :
    Space (fun j => instanceBits (p j)) (fun j => truth (b j)) := by
  let result := fun j => state (p j).graph [] [b j]
  have small : Small (fun j => instanceBits (p j)) (fun j => (result j).length) := by
    apply (((Small.const _ 2).mul (graph_time.pull p).size).add (.const _ 3)).le
    intro j
    simp [result,state,rows,pack_size]; omega
  have s := Space.loop (y := result) (boot.pull p) (pass k) (polynomial.pull p)
    small (fun j => solve (run j)) (fun _ => rfl)
  have out : Time result (fun j => [b j]) := (Time.id result).snd.snd
  exact s.trans out.lead.space
end Eval

def accept (k : Nat) : Option Packet → Bool
  | none => false
  | some i => regular i.graph && (i.solve k == some true)

theorem accepts (k : Nat) (w : Word) :
    accept k (Codec.unpack w) = true ↔ graphLanguage k w := by
  simp only [graphLanguage,← Reader.canonical]
  cases Codec.unpack w with
  | none => simp [accept]
  | some i =>
    simp only [accept,Bool.and_eq_true,regular_iff,beq_iff_eq,Option.some.injEq,exists_eq_left']
    apply and_congr_right
    intro ok
    obtain ⟨b,h,a⟩ := i.membership k ok
    rw [h,Option.some.injEq,a]

private theorem checked {J : Type} {e : J → Word} {p : J → Packet}
    (k : Nat) (t : Time e (fun j => instanceBits (p j))) :
    Space e (fun j => truth (accept k (some (p j)))) := by
  have good := t.trans (graph_time.regular.pull p)
  apply Space.split good
  · let D := {i // regular (p i).graph = true}
    let f (i : D) := p i.val
    have ok (i : D) := (regular_iff _).mp i.property
    have result (i : D) := (f i).membership k (ok i)
    let b (i : D) := Classical.choose (result i)
    have run (i : D) : (f i).solve k = some (b i) := (Classical.choose_spec (result i)).1
    have eq (i : D) : accept k (some (p i.val)) = b i := by
      change (regular (p i.val).graph && ((f i).solve k == some true)) = b i
      rw [i.property,run]
      cases b i <;> rfl
    simp only [eq]
    exact (t.pull (fun i : D => i.val)).space.trans (search f k b run)
  · exact ((Time.const _ (truth false)).eq (fun i => by simp [accept,i.property])).space

theorem decideSpace (k : Nat) :
    Space (fun w => w) (fun w => truth (accept k (Codec.unpack w))) := by
  have ok : Time (fun w => w) (fun w => truth (Codec.unpack w).isSome) :=
    Reader.unpack.nonempty.eq (fun w => by cases Codec.unpack w <;> rfl)
  apply Space.split ok
  · let D := {w // (Codec.unpack w).isSome = true}
    let f (w : D) := (Codec.unpack w.val).get w.property
    have eq (w : D) : Codec.unpack w.val = some (f w) := (Option.some_get _).symm
    have input : Time (fun w : D => w.val) (fun w => instanceBits (f w)) :=
      (Reader.unpack.pull (fun w : D => w.val)).tail.eq (fun w => by rw [eq]; rfl)
    simp only [eq]
    exact checked k input
  · apply Time.space
    apply (Time.const _ (truth false)).eq
    intro w
    cases h : Codec.unpack w.val with
    | none => rfl
    | some => have := w.property; simp [h] at this

end BitMachine
open BitMachine

/-- One finite-control two-stack decider, with scratch space and
decoding included, for *every* binary input at this fixed ceiling. -/
theorem graph_stack_pspace (k : Nat) : StackPSpace (graphLanguage k) :=
  Space.decide _ (decideSpace k) _ (fun w => by rw [truth_bit,accepts])

theorem graph_answer (k : Nat) (I : Instance Label) (ok : I.graph.well) :
    graphLanguage k (Codec.packet.bits I) ↔ I.yes k := by
  rw [← accepts,Codec.roundtrip,accept,(regular_iff _).mpr ok,Bool.true_and,beq_iff_eq]
  obtain ⟨b,h,e⟩ := I.membership k ok
  rw [h,Option.some.injEq,e]

theorem Source.graph_iff {q k : Nat} {H : WordCNF.Digraph q} (z : Source H) (hk : 1 ≤ k) :
    graphLanguage k (z.binary hk).out ↔ z.yes := by
  obtain ⟨_,_,I,h,v,a⟩ := z.binary_bound hk
  rw [h,graph_answer k I v.simple,a]

#print axioms Eval.polynomial
#print axioms Eval.search
#print axioms accepts
#print axioms decideSpace
#print axioms graph_stack_pspace
#print axioms graph_answer
#print axioms Source.graph_iff
end Exchange.FixedCeiling
