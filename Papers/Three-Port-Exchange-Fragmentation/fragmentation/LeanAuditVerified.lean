import Std

/-! Independent finite certificate for the 16-vertex capped shore, with checked adjacency list and bitset reachability.
    The universal substitution proof is outside this certificate. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
namespace ThreePortFragmentation

abbrev Edge := Nat × Nat
def edges : List Edge :=
  [(0,4),(0,13),(0,15),(1,7),(1,10),(1,12),(2,5),(2,6),
   (2,14),(3,7),(3,8),(3,11),(4,9),(4,14),(5,12),(5,15),
   (6,9),(6,10),(7,8),(8,11),(9,13),(10,13),(11,12),(14,15)]
def indexed : List (Edge × Nat) := edges.zip (List.range edges.length)

-- Precomputed incidences, checked against every raw edge below.
def incidences : Array (List (Nat × Nat)) := #[[(4, 0), (13, 1), (15, 2)],
[(7, 3), (10, 4), (12, 5)],
[(5, 6), (6, 7), (14, 8)],
[(7, 9), (8, 10), (11, 11)],
[(0, 0), (9, 12), (14, 13)],
[(2, 6), (12, 14), (15, 15)],
[(2, 7), (9, 16), (10, 17)],
[(1, 3), (3, 9), (8, 18)],
[(3, 10), (7, 18), (11, 19)],
[(4, 12), (6, 16), (13, 20)],
[(1, 4), (6, 17), (13, 21)],
[(3, 11), (8, 19), (12, 22)],
[(1, 5), (5, 14), (11, 22)],
[(0, 1), (9, 20), (10, 21)],
[(2, 8), (4, 13), (15, 23)],
[(0, 2), (5, 15), (14, 23)]]

theorem incidences_exact :
    (List.range 16).all (fun u =>
      incidences[u]! == (indexed.filterMap fun p =>
        let (a,b) := p.1
        if a == u then some (b,p.2)
        else if b == u then some (a,p.2) else none)) = true := by decide +kernel

def enumerate : Nat → List Nat → List Nat
  | _, [] => [0]
  | 0, _ :: _ => []
  | fuel+1, u :: us =>
    incidences[u]!.flatMap fun (v,j) =>
      if us.contains v then
        (enumerate fuel (us.filter fun x => x != v)).map (· + 2^j)
      else []

def matchings : List Nat := enumerate 16 (List.range 16)

def selected (m : Nat) : List Edge :=
  (indexed.filter fun p => m.testBit p.2).map Prod.fst

-- Reachability closure on vertices represented by an 16-bit mask.
def pass (es : List Edge) (s : Nat) : Nat :=
  es.foldl (fun seen e =>
    if seen.testBit e.1 || seen.testBit e.2
    then seen ||| (2^e.1) ||| (2^e.2)
    else seen) s

def reach (es : List Edge) (v : Nat) : Nat :=
  (List.range 16).foldl (fun s _ => pass es s) (2^v)

def active (es : List Edge) : Nat :=
  es.foldl (fun s (u,v) => s ||| 2^u ||| 2^v) 0

def components (m : Nat) : Nat :=
  let es := selected m
  let activeMask := active es
  ((List.range 16).foldl (fun (seen,c) v =>
    if activeMask.testBit v && !seen.testBit v
    then (seen ||| reach es v,c+1)
    else (seen,c)) (0,0)).2

def count (m : Nat) : Nat := components ((2^24-1) ^^^ m)
def adjacent (a b : Nat) : Bool := components (a ^^^ b) == 1
def label (m : Nat) : Nat :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else 2

def tours : List Nat :=
  [0x162864,0x168921,0x1a2264,0x1a8321,
   0x861862,0x8a1262,0xa50861,0xa90261]

def tourEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(1,3),(2,3),(2,5),(4,5),(4,6),(5,7),(6,7)]
def indices : List (Nat × Nat) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).filter fun j => decide (i < j)).map fun j => (i,j)
def actualEdges : List (Nat × Nat) :=
  indices.filter fun p => adjacent (tours[p.1]!) (tours[p.2]!)

def low (l : Nat) : List Nat :=
  matchings.filter fun m => label m == l && decide (count m ≤ 2)

def expand (vs seen : List Nat) : List Nat :=
  seen ++ vs.filter (fun v => !seen.contains v && seen.any (fun u => adjacent u v))
def reachesAll (vs : List Nat) : Bool :=
  match vs with
  | [] => false
  | r :: _ =>
    let seen := (List.range vs.length).foldl (fun s _ => expand vs s) [r]
    vs.all (fun v => seen.contains v)

theorem matchingCensus : matchings.length = 30 := by decide +kernel
theorem capActive :
    (matchings.all fun m =>
      ((List.range 3).filter (fun i => m.testBit i)).length == 1) = true := by
  decide +kernel
theorem tourCensus :
    ((matchings.filter fun m => count m == 1).length == 8 &&
      tours.all (fun m => matchings.contains m && count m == 1)) = true := by
  decide +kernel
theorem tourLabels : tours.map label = [2,0,2,0,1,1,0,0] := by decide +kernel
theorem tourGraph : actualEdges = tourEdges := by decide +kernel
theorem lowCounts : [0,1,2].map (fun l => (low l).length) = [12,5,5] := by decide +kernel
theorem lowConnected : ([0,1,2].all fun l => reachesAll (low l)) = true := by decide +kernel

#print axioms incidences_exact
#print axioms matchingCensus
#print axioms capActive
#print axioms tourCensus
#print axioms tourLabels
#print axioms tourGraph
#print axioms lowCounts
#print axioms lowConnected
end ThreePortFragmentation


/-! Ceiling-two extension, 2026-12-28. Finite computations only.
    Universal projection/quotient and odd-prism proofs remain informal.
    Compiler status is recorded separately; do not infer it from this file. -/
namespace ThreePortFragmentation

def closedMasks : List Nat :=
  enumerate 16 ((List.range 16).filter (fun v => !([0,4,13,15] : List Nat).contains v))

def closedCount (m : Nat) : Nat := components (((2^24-1) ^^^ 7) ^^^ m)

def classes : List (List Nat) :=
  [[0x168921,0x1a8321],[0xa50861,0xa90261],
   [0x861862,0x8a1262],[0x162864,0x1a2264]]

def minExtra (l : Nat) (xs : List Nat) : Nat :=
  if (low l).any (fun m => count m == 1 && xs.any (fun t => adjacent m t)) then 0
  else if (low l).any (fun m => xs.any (fun t => adjacent m t)) then 1
  else 2

theorem closedCensus :
    closedMasks.length = 2 ∧
      closedMasks.contains 0x94310 = true ∧
      closedMasks.contains 0x54910 = true := by decide +kernel

theorem closedTwo :
    (closedMasks.all (fun m => closedCount m == 2)) = true := by decide +kernel

theorem distinctLabelCosts :
    [minExtra 0 (classes[2]!), minExtra 0 (classes[3]!),
     minExtra 1 (classes[0]!), minExtra 1 (classes[1]!),
     minExtra 1 (classes[3]!), minExtra 2 (classes[0]!),
     minExtra 2 (classes[1]!), minExtra 2 (classes[2]!)]
      = [0,0,1,0,0,0,1,0] := by decide +kernel

#print axioms closedCensus
#print axioms closedTwo
#print axioms distinctLabelCosts
end ThreePortFragmentation
