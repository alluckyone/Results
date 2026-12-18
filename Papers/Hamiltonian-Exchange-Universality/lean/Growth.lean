import Construction

namespace Exchange.FixedCeiling
open WordCNF Work Network Splice

/- Compare the same cost expression at length N and at length one.
All coefficients, including the alphabet and ceiling, stay fixed. -/
private def Scales (l x y : Nat) := x ≤ y*l

namespace Scales
variable {l x y u v : Nat}

private theorem const (h : 1 ≤ l) (a) : Scales l a a := Nat.le_mul_of_pos_right _ h
private theorem arg (l) : Scales l l 1 := Nat.le_of_eq (Nat.one_mul _).symm

private theorem add (a : Scales l x y) (b : Scales l u v) : Scales l (x+u) (y+v) := by
  rw [Scales,Nat.add_mul]; exact Nat.add_le_add a b

private theorem left (a : Scales l x y) (k) : Scales l (k*x) (k*y) := by
  rw [Scales,Nat.mul_assoc]; exact Nat.mul_le_mul_left k a

private theorem right (a : Scales l x y) (k) : Scales l (x*k) (y*k) := by
  rw [Nat.mul_comm x,Nat.mul_comm y]; exact a.left k

private theorem mul (a : Scales l x y) (b : Scales l u v) :
    Scales (l*l) (x*u) (y*v) := by
  rw [Scales,Nat.mul_mul_mul_comm]; exact Nat.mul_le_mul a b

private theorem square (a : Scales l x y) (h : 1 ≤ l) : Scales (l*l) x y :=
  Nat.le_trans a (Nat.mul_le_mul_left y (Nat.le_mul_of_pos_right l h))

private theorem scan (a : Scales l x y) (h : 1 ≤ l) :
    Scales l (scanCost x) (scanCost y) := (a.left 2).add (const h 1)

private theorem join (a : Scales l x y) (b : Scales l u v) (h : 1 ≤ l) :
    Scales l (joinCost x u) (joinCost y v) := ((a.left 2).add b).add (const h 1)

private theorem loop (a : Scales l x y) (h : 1 ≤ l) (k) :
    Scales l (loopCost x k) (loopCost y k) :=
  (a.add (a.right (2*k+1))).add (const h 1)

private theorem unique (a : Scales l x y) (h : 1 ≤ l) :
    Scales (l*l) (uniqueCost x) (uniqueCost y) := by
  have t := a.add (const h 1)
  exact ((a.square h).add (t.mul t)).add ((const h 1).square h)

private theorem visits (a : Scales l x y) (h : 1 ≤ l) (d) :
    Scales l (passCost x d) (passCost y d) := by
  have t := (((a.add (const h 1)).loop h (scanCost (d+1))).scan h)
  exact t.join t h

end Scales

variable {l : Nat} (h : 1 ≤ l) (q k : Nat)
include h

private theorem clause_scale : Scales l (clauseCost q k l) (clauseCost q k 1) := by
  unfold clauseCost
  apply Scales.loop _ h
  apply Scales.join _ (Scales.const h 3) h
  apply Scales.add _ (Scales.const h 1)
  apply Scales.add
  · apply Scales.add <;> exact ((Scales.arg l).add (Scales.const h 1)).loop h _
  · exact (((Scales.arg l).add (Scales.const h 1)).loop h _).right _

private theorem volume_scale : Scales l (volume q k l) (volume q k 1) := by
  have a := (clause_scale h q k).visits h (q+3)
  have b := (a.loop h 4).loop h (chunkCost k)
  exact ((b.scan h).scan h).join (Scales.const h _) h

private theorem field_scale : Scales l (fieldLimit q k l) (fieldLimit q k 1) := by
  have a := (Scales.arg l).add (Scales.const h q)
  have b := ((clause_scale h q k).right (q+3)).left 2
  exact ((a.add b).add (Scales.const h k)).add (Scales.const h 8)

private theorem index_scale :
    Scales (l*l) (indexCost l q (clauseCost q k l) (q+3))
      (indexCost 1 q (clauseCost q k 1) (q+3)) := by
  have row := clause_scale h q k
  have a := row.visits h (q+3)
  have length := Scales.arg l
  have one := Scales.const h 1
  have c := Scales.const h 3
  have b := (a.left 2).add one
  have cell := (((b.add c).left q).add one).add c
  have cells := (length.mul cell).add (one.square h)
  have flags := (length.mul (b.add c)).add (one.square h)
  have vars := (((cells.add flags).add (b.square h)).add (b.square h)).add (one.square h)
  have t := a.add (Scales.const h 2)
  have loc := (((((t.add t).add one).add c).left (q+3)).add one).add c
  have pos := ((row.mul loc).add (one.square h)).add (one.square h)
  exact (((a.square h).add vars).add pos).add (one.square h)

private theorem setup_scale : Scales (l*l) (setupCost q k l) (setupCost q k 1) := by
  have a := clause_scale h q k
  have mat := ((a.left 2).add (a.right (q+3))).add (Scales.const h 1)
  exact (((a.add mat).square h).add (index_scale h q k)).add ((Scales.const h 1).square h)

private theorem time_scale : Scales (l*l) (timeLimit q k l) (timeLimit q k 1) := by
  have a := volume_scale h q k
  have t := ((a.add (Scales.const h 1)).loop h 3).unique h
  have one := (Scales.const h 1).square h
  have table := ((a.unique h).add t).add one
  have emit := (table.add ((a.unique h).left 3)).add one
  exact (((setup_scale h q k).add emit).add ((a.left 6).square h)).add ((Scales.const h 5).square h)

omit h

/-- The source has two array-backed legal words. The adjacency table
is fixed, and the proofs of legality are not part of the input data. -/
structure Source {q : Nat} (H : Digraph q) where
  n : Nat
  start : Vector (Fin q) (n+1)
  target : Vector (Fin q) (n+1)
  first : legal H start.get
  last : legal H target.get

namespace Source
variable {q k : Nat} {H : Digraph q} (z : Source H)

def length := z.n+1
def yes := Reach (legal H) One z.start.get z.target.get
def reduce (hk : 1 ≤ k) := compileGraph hk H z.start.get z.target.get z.last

/-- Explicit quadratic work, linear record count and linear coordinate
bound, with constants independent of both words and their length. -/
theorem quadratic (hk : 1 ≤ k) :
    let p := z.reduce hk
    p.time ≤ timeLimit q k 1 * z.length^2 ∧
    p.out.records ≤ (6*volume q k 1)*z.length ∧
    (∀ v ∈ p.out.graph.vs, v.weight ≤ fieldLimit q k 1 * z.length) ∧
    p.out.valid k ∧ (p.out.yes k ↔ z.yes) := by
  have pos : 1 ≤ z.length := Nat.succ_pos _
  obtain ⟨a,b,c,d,e⟩ := construction hk z.first z.last
  rw [Nat.pow_two]
  exact ⟨Nat.le_trans a (time_scale pos q k),Nat.le_trans b ((volume_scale pos q k).left 6),
    fun v m => Nat.le_trans (c v m) (field_scale pos q k),d,e⟩

#print axioms quadratic
end Source
end Exchange.FixedCeiling
