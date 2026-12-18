import Binary
import TwoStack

namespace Exchange.FixedCeiling
open WordCNF
variable {q k n : Nat} {H : Digraph q}

namespace Source

def check (H : Digraph q) (s : Vector (Fin q) (n+1)) :=
  (indices n).all fun i => H (s.get i.castSucc) (s.get i.succ)

theorem check_iff (H : Digraph q) (s : Vector (Fin q) (n+1)) :
    check H s = true ↔ legal H s.get := by
  rw [check,List.all_eq_true]
  constructor
  · intro h i j e
    unfold WordCNF.next at e
    let t : Fin n := ⟨i.val,by omega⟩
    have f : t.succ = j := Fin.ext e
    have p := h t (listed t)
    rw [f] at p
    exact p
  · exact fun h i _ => h _ _ rfl

/-- Input from a transducer is an ordinary stream of pairs. The
constructor gets both legality proofs from scans, not an oracle. -/
def parse (H : Digraph q) : List (Column q) → Option (Source H)
  | [] => none
  | p::ps =>
    let s : Vector (Fin q) (ps.length+1) := ⟨((p::ps).map Prod.fst).toArray,by simp⟩
    let t : Vector (Fin q) (ps.length+1) := ⟨((p::ps).map Prod.snd).toArray,by simp⟩
    if h : (check H s && check H t) = true then
      let a := (Bool.and_eq_true ..).mp h
      some ⟨_,s,t,(check_iff _ _).mp a.1,(check_iff _ _).mp a.2⟩
    else none

theorem parse_length {xs} {z : Source H} (e : parse H xs = some z) : z.length = xs.length := by
  cases xs with
  | nil => contradiction
  | cons p ps =>
    simp only [parse] at e
    split at e
    · cases e; rfl
    · contradiction

end Source

structure Generator (q : Nat) where
  machine : Machine q
  c : Nat
  d : Nat

namespace Generator
variable (g : Generator q)

def fuel (x : List Bool) := clock g.c g.d x.length

def source (H : Digraph q) (x : List Bool) :=
  (g.machine.emit (g.fuel x) (g.machine.start x)).bind (Source.parse H)

theorem length_bound {x} {z : Source H} (h : g.source H x = some z) : z.length ≤ g.fuel x := by
  unfold source at h
  cases e : g.machine.emit (g.fuel x) (g.machine.start x) with
  | none => rw [e] at h; contradiction
  | some xs =>
    rw [e,Option.some_bind] at h
    rw [Source.parse_length h]
    exact g.machine.output_bound e

/-- Two input scans, clock arithmetic, the entire clock of transitions
and linear passes to unpack, tabulate and check the two words. -/
def prefixCost (x : List Bool) (l : Nat) :=
  2*x.length + g.d + 24 + g.fuel x + 12*l

def compile (H : Digraph q) (hk : 1 ≤ k) (x : List Bool) : Option (Work (List Bool)) :=
  (g.source H x).map fun z =>
    let p := z.binary hk
    ⟨p.out,g.prefixCost x z.length + p.time⟩

theorem total_cost (k : Nat) (x : List Bool) {l t : Nat} (len : l ≤ g.fuel x)
    (time : t ≤ binaryLimit q k * l^2) :
    g.prefixCost x l + t ≤
      ((g.d+39+binaryLimit q k)*(g.c+1)^2)*(x.length+1)^((g.d+1)*2) := by
  have size : x.length+1 ≤ g.fuel x := input_le_clock ..
  have pos : 1 ≤ g.fuel x := by omega
  have pre : g.prefixCost x l ≤ (g.d+39)*g.fuel x := by
    have := Nat.le_mul_of_pos_right g.d pos
    rw [prefixCost,Nat.add_mul]; omega
  rw [Nat.pow_mul,Nat.mul_assoc _ ((g.c+1)^2),← Nat.mul_pow]
  change _ ≤ (g.d+39+binaryLimit q k)*(g.fuel x)^2
  rw [Nat.add_mul]
  refine Nat.add_le_add (Nat.le_trans pre (Nat.mul_le_mul_left _ ?_))
    (Nat.le_trans time (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len 2)))
  rw [Nat.pow_two]
  exact Nat.le_mul_of_pos_right _ pos

end Generator

/-- External premise, in the two-stack model and paired-letter encoding.
The same digraph must work for every language and every input length. -/
def Wrochna :=
  ∃ q, ∃ H : Digraph q, ∀ L, StackPSpace L → ∃ g : Generator q,
    ∀ x, ∃ z, g.source H x = some z ∧ (z.yes ↔ L x)

/-- Conditional hardness transfer to the promised graph tables. Only the
source reduction is hypothesized; the second phase is the actual writer. -/
theorem transfer (w : Wrochna) (hk : 1 ≤ k) :
    ∃ q, ∃ H : Digraph q, ∀ L, StackPSpace L → ∃ g : Generator q, ∀ x,
      ∃ p, g.compile H hk x = some p ∧
        p.time ≤ ((g.d+39+binaryLimit q k)*(g.c+1)^2)*(x.length+1)^((g.d+1)*2) ∧
        p.out.length ≤ bitLimit q k * (g.fuel x)^2 ∧
        ∃ I, p.out = Codec.packet.bits I ∧ I.valid k ∧ (I.yes k ↔ L x) := by
  obtain ⟨q,H,hard⟩ := w
  refine ⟨q,H,fun L h => ?_⟩
  obtain ⟨g,works⟩ := hard L h
  refine ⟨g,fun x => ?_⟩
  obtain ⟨z,e,yes⟩ := works x
  have len := g.length_bound e
  obtain ⟨time,bits,I,packet,valid,answer⟩ := z.binary_bound hk
  rw [Generator.compile,e]
  exact ⟨_,rfl,g.total_cost k x len time,
    Nat.le_trans bits (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len 2)),
    I,packet,valid,answer.trans yes⟩

#print axioms Source.check_iff
#print axioms Source.parse_length
#print axioms Generator.length_bound
#print axioms Generator.total_cost
#print axioms transfer
end Exchange.FixedCeiling
