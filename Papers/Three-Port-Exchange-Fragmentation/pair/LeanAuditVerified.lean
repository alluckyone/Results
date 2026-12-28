import Std

/-! Independent finite certificate with a checked adjacency table and bitset reach closure.
    Edge masks encode complementary perfect matchings. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
namespace ThreePortPairMinima

abbrev Edge := Nat × Nat
def edges : List Edge :=
  [(0,6),(0,9),(0,11),(1,4),(1,5),(1,13),(2,6),(2,7),(2,10),
   (3,8),(3,13),(4,11),(4,14),(5,8),(5,9),(6,7),(7,10),
   (8,12),(9,12),(10,11),(13,14),(15,16),(15,17),(16,17),
   (3,15),(12,16),(14,17)]
def indexed : List (Edge × Nat) := edges.zip (List.range edges.length)

-- Precomputed incidences, checked against every raw edge below.
def incidences : Array (List (Nat × Nat)) := #[[(6, 0), (9, 1), (11, 2)],
[(4, 3), (5, 4), (13, 5)],
[(6, 6), (7, 7), (10, 8)],
[(8, 9), (13, 10), (15, 24)],
[(1, 3), (11, 11), (14, 12)],
[(1, 4), (8, 13), (9, 14)],
[(0, 0), (2, 6), (7, 15)],
[(2, 7), (6, 15), (10, 16)],
[(3, 9), (5, 13), (12, 17)],
[(0, 1), (5, 14), (12, 18)],
[(2, 8), (7, 16), (11, 19)],
[(0, 2), (4, 11), (10, 19)],
[(8, 17), (9, 18), (16, 25)],
[(1, 5), (3, 10), (14, 20)],
[(4, 12), (13, 20), (17, 26)],
[(16, 21), (17, 22), (3, 24)],
[(15, 21), (17, 23), (12, 25)],
[(15, 22), (16, 23), (14, 26)]]

theorem incidences_exact :
    (List.range 18).all (fun u =>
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

def matchings : List Nat := enumerate 18 (List.range 18)

def selected (m : Nat) : List Edge :=
  (indexed.filter fun p => m.testBit p.2).map Prod.fst

-- Reachability closure on vertices represented by an 18-bit mask.
def pass (es : List Edge) (s : Nat) : Nat :=
  es.foldl (fun seen e =>
    if seen.testBit e.1 || seen.testBit e.2
    then seen ||| (2^e.1) ||| (2^e.2)
    else seen) s

def reach (es : List Edge) (v : Nat) : Nat :=
  (List.range 18).foldl (fun s _ => pass es s) (2^v)

def active (es : List Edge) : Nat :=
  es.foldl (fun s (u,v) => s ||| 2^u ||| 2^v) 0

def components (m : Nat) : Nat :=
  let es := selected m
  let activeMask := active es
  ((List.range 18).foldl (fun (seen,c) v =>
    if activeMask.testBit v && !seen.testBit v
    then (seen ||| reach es v,c+1)
    else (seen,c)) (0,0)).2

def count (m : Nat) : Nat := components ((2^27-1) ^^^ m)
def adjacent (a b : Nat) : Bool := components (a ^^^ b) == 1
def label (m : Nat) : Nat :=
  if m.testBit 24 then 0 else if m.testBit 25 then 1 else 2

def tours : List Nat :=
  [0x182d124,0x1835064,0x194a10c,0x195204c,
   0x250c30c,0x251424c,0x422c50c,0x423444c]

def tourEdges : List (Nat × Nat) :=
  [(0,1),(0,6),(1,7),(2,3),(2,4),(3,5),(4,5),(4,6),(5,7),(6,7)]

def indices : List (Nat × Nat) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).filter fun j => decide (i < j)).map fun j => (i,j)

def actualEdges : List (Nat × Nat) :=
  indices.filter fun p => adjacent (tours[p.1]!) (tours[p.2]!)

theorem matchingCensus : matchings.length = 32 := by decide +kernel

theorem tourCensus :
    ((matchings.filter fun m => count m == 1).length == 8 &&
      tours.all (fun m => matchings.contains m && count m == 1)) = true := by
  decide +kernel

theorem tourLabels :
    tours.map label = [0,0,0,0,1,1,2,2] := by decide +kernel

theorem tourGraph : actualEdges = tourEdges := by decide +kernel

theorem peakTwoWitness :
    ([0x250c30c,0x192c10c,0x422c50c].all
        (fun m => matchings.contains m) &&
      count 0x250c30c == 1 && count 0x192c10c == 2 &&
      count 0x422c50c == 1 &&
      label 0x250c30c == 1 && label 0x192c10c == 0 &&
      label 0x422c50c == 2 &&
      adjacent 0x250c30c 0x192c10c &&
      adjacent 0x192c10c 0x422c50c) = true := by decide +kernel

-- All seam-labelled states must omit exactly one edge, not merely the
-- first omitted edge.  Check that explicitly for tours and the witness.
def seamActive (m : Nat) : Bool :=
  (([24,25,26] : List Nat).filter fun i => m.testBit i).length == 1

theorem exactTours :
    ((matchings.filter fun m => count m == 1).all fun m => tours.contains m) = true ∧
    tours.eraseDups.length = 8 := by decide +kernel

theorem activeToursAndWitness :
    (tours ++ [0x192c10c]).all seamActive = true := by decide +kernel

def low (l : Nat) : List Nat :=
  matchings.filter fun m => seamActive m && label m == l && decide (count m ≤ 2)

def expand (vs seen : List Nat) : List Nat :=
  seen ++ vs.filter (fun v => !seen.contains v && seen.any (fun u => adjacent u v))
def reachesAll (vs : List Nat) : Bool :=
  match vs with
  | [] => false
  | r :: _ =>
    let seen := (List.range vs.length).foldl (fun s _ => expand vs s) [r]
    vs.all (fun v => seen.contains v)

theorem lowCounts : [0,1,2].map (fun l => (low l).length) = [12,5,5] := by
  decide +kernel
theorem lowConnected : ([0,1,2].all fun l => reachesAll (low l)) = true := by
  decide +kernel

#print axioms incidences_exact
#print axioms matchingCensus
#print axioms tourCensus
#print axioms tourLabels
#print axioms tourGraph
#print axioms peakTwoWitness
#print axioms exactTours
#print axioms activeToursAndWitness
#print axioms lowCounts
#print axioms lowConnected
end ThreePortPairMinima
