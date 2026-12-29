import Std

-- Candidate finite checks only. Not compiled in the research environment.
def states : List (List Nat) :=
  [[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,1,0],[3,0,1,2],[3,2,0,1]]

def val (p : List Nat) (i : Nat) : Nat := p[i]?.getD 4

def agreements (p q : List Nat) : Nat :=
  ([0,1,2,3].filter (fun i => val p i == val q i)).length

def adjacent (p q : List Nat) : Bool := agreements p q == 1

theorem six_states : states.length = 6 := by decide

theorem each_state_four_neighbors :
    states.all (fun p => (states.filter (adjacent p)).length == 4) = true := by decide

theorem each_label_two_states :
    ([0,1,2,3] : List Nat).all (fun i =>
      ([0,1,2,3] : List Nat).all (fun j =>
        (states.filter (fun p => val p i == j)).length == (if i == j then 0 else 2))) = true := by decide

theorem extend_every_port :
    states.all (fun p => ([0,1,2,3] : List Nat).all (fun i =>
      ([0,1,2,3] : List Nat).all (fun j =>
        (i == j) || states.any (fun q => adjacent p q && val q i == j)))) = true := by decide

theorem local_diameter_two :
    states.all (fun p => states.all (fun q =>
      (p == q) || adjacent p q ||
        states.any (fun z => adjacent p z && adjacent z q))) = true := by decide

theorem distinct_same_fiber_adjacent :
    states.all (fun p => states.all (fun q =>
      (p == q) || !(([0,1,2,3] : List Nat).any (fun i => val p i == val q i)) ||
        adjacent p q)) = true := by decide
#print axioms six_states
#print axioms each_state_four_neighbors
#print axioms each_label_two_states
#print axioms extend_every_port
#print axioms local_diameter_two
#print axioms distinct_same_fiber_adjacent

namespace CubeCensus

def assignments : List (List Nat) :=
  (List.range 4).flatMap fun a =>
    (List.range 4).flatMap fun b =>
      (List.range 4).flatMap fun c =>
        (List.range 4).map fun d => [a,b,c,d]

def deranged (p : List Nat) : Bool :=
  (List.range 4).all fun i => val p i != i &&
    ((List.range 4).filter fun j => val p j == i).length == 1

def edges (p : List Nat) : List (Nat × Nat) :=
  (List.range 4).flatMap fun i =>
    (List.range 4).filterMap fun j =>
      if i != j && val p i != j then some (i,j+4) else none

def reach (es : List (Nat × Nat)) (vs : List Nat) : List Nat :=
  (List.range 8).filter fun v =>
    vs.contains v || es.any fun e =>
      (e.1 == v && vs.contains e.2) || (e.2 == v && vs.contains e.1)

def tour (p : List Nat) : Bool :=
  deranged p &&
  (List.range 8).all (fun v => ((edges p).filter fun e => e.1 == v || e.2 == v).length == 2) &&
  ((List.range 8).foldl (fun vs _ => reach (edges p) vs) [0]).length == 8

theorem derangement_count : (assignments.filter deranged).length = 9 := by decide +kernel
theorem exact_cube_census :
    (assignments.filter tour) = states := by decide +kernel

end CubeCensus

#print axioms CubeCensus.derangement_count
#print axioms CubeCensus.exact_cube_census

namespace CountArithmetic

-- The physical length formula and two recurrences used in the tree proof.
theorem single_exchange_length (p c : Nat) (hp : p = c+1) :
    6*p - 2*c = 4*p+2 := by omega

def supportSize : Nat → Nat
  | 0 => 1
  | h+1 => 2 * supportSize h + 2

theorem support_formula (h : Nat) : supportSize h = 3*2^h-2 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hpos : 0 < 2^h := Nat.pow_pos (by decide)
    rw [supportSize, ih, Nat.pow_succ]
    omega

def treeSize : Nat → Nat
  | 0 => 1
  | h+1 => 3*treeSize h+2

theorem tree_formula (h : Nat) : treeSize h = 2*3^h-1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hpos : 0 < 3^h := Nat.pow_pos (by decide)
    rw [treeSize, ih, Nat.pow_succ]
    omega

theorem threshold_formula (h : Nat) :
    4 * supportSize h + 2 = 12 * 2^h - 6 := by
  have hpos : 0 < 2^h := Nat.pow_pos (by decide)
  rw [support_formula]
  omega

theorem physical_order_formula (h : Nat) :
    6*treeSize h+2 = 12*3^h-4 := by
  have hpos : 0 < 3^h := Nat.pow_pos (by decide)
  rw [tree_formula]
  omega
end CountArithmetic

#print axioms CountArithmetic.single_exchange_length
#print axioms CountArithmetic.support_formula
#print axioms CountArithmetic.tree_formula
#print axioms CountArithmetic.threshold_formula
#print axioms CountArithmetic.physical_order_formula
