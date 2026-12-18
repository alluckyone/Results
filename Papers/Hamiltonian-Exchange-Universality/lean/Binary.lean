import Packets

namespace Exchange.FixedCeiling
open Codec Table WordCNF
variable {q k w : Nat}

private theorem sections (I : Instance Label) :
    (packet.bits I).length = (vertex.many.bits I.graph.vs).length +
      ((edge.many.bits I.graph.es).length + ((edge.many.bits I.start).length +
        ((edge.many.bits I.goal).length + (edge.many.bits I.tour).length))) := by
  simp only [packet,via,pair,List.length_append]

theorem records_le_bits (I : Instance Label) : I.records ≤ (packet.bits I).length := by
  have := vertex.lower I.graph.vs
  have := edge.lower I.graph.es
  have := edge.lower I.start
  have := edge.lower I.goal
  have := edge.lower I.tour
  rw [sections,Instance.records,input]
  omega

/-- Every edge record, including those in the three masks, has both
endpoints in the vertex table. The five lists each use one end bit. -/
theorem bits_le {I : Instance Label} (ok : I.valid k)
    (cap : ∀ v ∈ I.graph.vs, v.weight ≤ w) :
    (packet.bits I).length ≤ (2*w+21)*I.records+5 := by
  have v (x) (m : x ∈ I.graph.vs) : (vertex.bits x).length ≤ w+10 :=
    Nat.le_trans (vertex_bits x) (Nat.add_le_add_right (cap x m) 10)
  have e (p) (m : p ∈ I.graph.es) : (edge.bits p).length ≤ 2*w+20 := by
    obtain ⟨a,b⟩ := (ok.simple.2.2 p m).1
    have := v p.1 a
    have := v p.2 b
    simp only [edge,pair,List.length_append]
    omega
  have mask (x : Mask Label) (h : I.graph.supports (mark x)) :=
    edge.upper x (fun p m => e p (h p ((marked ..).mpr m)))
  have := vertex.upper I.graph.vs (w := 2*w+20) (fun x m => Nat.le_trans (v x m) (by omega))
  have := edge.upper I.graph.es e
  have := mask I.start ok.first.1.1.1
  have := mask I.goal ok.last.1.1.1
  have := mask I.tour ok.tour.1.1
  rw [sections,Instance.records,input,show 2*w+21 = 2*w+20+1 from rfl]
  simp only [Nat.mul_add]
  omega

def solveBits (k : Nat) (bs : List Bool) := (unpack bs).bind (fun I => I.solve k)

/-- On a well-formed table the parser recovers the exact instance and
the *search* budget is cubic even as a function of the bit input size. -/
theorem binary_membership (k : Nat) (I : Instance Label) (ok : I.graph.well) :
    storage (I.graph.input I.start I.goal) ≤ 96*((packet.bits I).length+1)^3 ∧
    ∃ b, solveBits k (packet.bits I) = some b ∧ (b = true ↔ I.yes k) := by
  have le := Nat.le_trans (Nat.le_add_right _ I.tour.length) (records_le_bits I)
  refine ⟨Nat.le_trans (polynomial _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ le) 3)),?_⟩
  rw [solveBits,roundtrip,Option.some_bind]
  exact I.membership k ok

def bitLimit (q k : Nat) := (2*fieldLimit q k 1+21)*(6*volume q k 1)+5
def binaryLimit (q k : Nat) := timeLimit q k 1 + 16*bitLimit q k + 1

namespace Source
variable {H : Digraph q} (z : Source H)

/-- Unary field emission and a fixed number of enclosing record copies.
`rows` prepends only the current record, never copying the remaining rows. -/
def binary (hk : 1 ≤ k) : Work (List Bool) :=
  let p := z.reduce hk
  let bs := packet.bits p.out
  ⟨bs,p.time + 16*bs.length + 1⟩

theorem binary_bound (hk : 1 ≤ k) :
    let p := z.binary hk
    p.time ≤ binaryLimit q k * z.length^2 ∧ p.out.length ≤ bitLimit q k * z.length^2 ∧
    ∃ I, p.out = packet.bits I ∧ I.valid k ∧ (I.yes k ↔ z.yes) := by
  obtain ⟨time,records,cap,ok,answer⟩ := z.quadratic hk
  have pos : 1 ≤ z.length := Nat.succ_pos _
  have size : 1 ≤ z.length^2 := Nat.pow_pos pos
  have w : 2*(fieldLimit q k 1*z.length)+21 ≤ (2*fieldLimit q k 1+21)*z.length := by
    rw [Nat.add_mul,Nat.mul_assoc]; omega
  have b : (packet.bits (z.reduce hk).out).length ≤ bitLimit q k * z.length^2 := by
    have le := Nat.mul_le_mul w records
    rw [Nat.mul_mul_mul_comm _ z.length _ z.length,← Nat.pow_two] at le
    rw [bitLimit,Nat.add_mul]
    exact Nat.le_trans (bits_le ok cap) (Nat.add_le_add le (Nat.le_mul_of_pos_right _ size))
  refine ⟨?_,b,(z.reduce hk).out,rfl,ok,answer⟩
  simp only [binary,binaryLimit,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add time (Nat.mul_le_mul_left 16 b)) size

theorem binary_decision (hk : 1 ≤ k) :
    ∃ b, solveBits k (z.binary hk).out = some b ∧ (b = true ↔ z.yes) := by
  obtain ⟨_,_,I,packet,valid,answer⟩ := z.binary_bound hk
  rw [packet]
  obtain ⟨b,h,m⟩ := (binary_membership k I valid.simple).2
  exact ⟨b,h,m.trans answer⟩

end Source

#print axioms records_le_bits
#print axioms bits_le
#print axioms binary_membership
#print axioms Source.binary_bound
#print axioms Source.binary_decision
end Exchange.FixedCeiling
