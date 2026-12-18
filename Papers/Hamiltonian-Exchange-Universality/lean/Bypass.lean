import Blocks

namespace Exchange.Bypass
open Blocks

/- Physical witness for t = s = 1 of Proposition 12. The first 44
vertices are option ports. Wire j uses vertices 44+6j through 49+6j. -/
def wires : Edges := [
  (9,12),(3,10),(11,6),(13,8),(7,14),(15,2),(25,28),(19,26),(27,22),(29,24),(23,30),
  (31,18),(1,4),(5,16),(17,20),(21,0),(33,32),(35,34),(37,36),(39,38),(41,40),(43,42)]

def x0 : Edges := [(0,1),(2,33),(3,32),(8,9),(10,35),(11,34),
  (16,19),(17,36),(18,37),(24,27),(25,26)]
def x1 : Edges := [(0,3),(1,2),(8,11),(9,32),(10,33),(16,17),
  (18,35),(19,34),(24,25),(26,37),(27,36)]
def y0 : Edges := [(4,7),(5,38),(6,39),(12,15),(13,40),(14,41),
  (20,21),(22,43),(23,42),(28,29),(30,31)]
def y1 : Edges := [(4,5),(6,7),(12,13),(14,39),(15,38),(20,23),
  (21,40),(22,41),(28,31),(29,42),(30,43)]
def splitX : Edges := [(0,3),(1,2),(8,11),(9,32),(10,33),(16,19),
  (17,36),(18,35),(19,34),(24,27),(25,26),(26,37)]

def openPath : Edges := [(0,3),(1,4),(2,3),(2,5),(4,5)]
def shut : Edges := [(0,3),(0,5),(1,2),(1,4),(2,3),(4,5)]

def install (full close : Bool) : Edges :=
  wires.zipIdx.flatMap fun ((a,b),j) =>
    let t := 44+6*j
    let inactive := close && j == 7
    let core := if full then block else if inactive then shut else openPath
    let connectors := if inactive then [] else [(a,t),(b,t+1)]
    connectors ++ core.map fun (u,v) => (t+u,t+v)

def graph := x0 ++ x1 ++ y0 ++ y1 ++ install true false
def start := x0 ++ y0 ++ install false false
def mixed := x1 ++ y0 ++ install false false
def goal := x1 ++ y1 ++ install false false
def j0 := splitX ++ y0 ++ install false true
def j1 := splitX ++ y1 ++ install false true

/- Use explicit cyclic orders instead of a quadratic flood in the kernel.
These are exact unbounded integers, not hashes. A bit represents the
ordered pair of endpoints. Incidence counts have ten bits per vertex;
there are only 528 incidences in the whole graph. -/
def bit (e : Edge) : Nat := 1 <<< (176*e.1+e.2)
def mask (es : Edges) := es.foldl (fun m e => m ||| bit e) 0
def tally (vs : List Nat) := vs.foldl (fun m v => m + (1 <<< (10*v))) 0

def pairs (vs : List Nat) := vs.zip (vs.tail ++ vs.take 1)
def ring (vs : List Nat) := (pairs vs).map fun (a,b) => (min a b,max a b)

/-- Expand the witness's wire indices to full vertex lists. -/
def route (js : List (Fin 22)) : List Nat :=
  js.flatMap fun j =>
    let (a,b) := wires.get j
    let t := 44 + 6*j.val
    [a,t,t+3,t+2,t+5,t+4,t+1,b]

def realizes (es : Edges) (full : List (List Nat)) (sizes : List Nat) : Bool :=
  let vs := full.flatten
  full.map List.length == sizes && sizes.all (· ≥ 3) &&
    vs.length == 176 && tally vs == tally (List.range 176) &&
    es.length == 176 && es.all (fun (a,b) => a < b && b < 176) &&
    (mask es &&& mask graph) == mask es && mask (full.flatMap ring) == mask es

def exchange (a b : Edges) (order : List Nat) : Prop :=
  order.Nodup ∧ 3 ≤ order.length ∧ order.all (· < 176) = true ∧
  (mask a ^^^ mask b) = mask (ring order)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The sum equals the union of edge bits exactly when no edge repeats. -/
theorem cubic : graph.length = 264 ∧
    graph.all (fun (a,b) => a < b && b < 176 && a%2 != b%2) = true ∧
    graph.foldl (fun m e => m + bit e) 0 = mask graph ∧
    tally (graph.flatMap fun (a,b) => [a,b]) = 3*tally (List.range 176) := by decide +kernel

theorem tours :
    realizes start [route [12,4,20,3,0,5,16,1,17,2,19,13,7,6,9,8,21,10,11,18,14,15]] [176] = true ∧
    realizes goal [route [1,16,0,3,2,4,19,5,12,13,14,10,21,9,6,11,17,7,18,8,20,15]] [176] = true :=
  by decide +kernel

theorem active_middle :
    realizes mixed [route [1,16,0,5,12,4,20,3,2,19,13,14,15],route [17,7,18,8,21,10,11],
      route [6,9]] [104,56,16] = true := by
  decide +kernel

theorem inactive_middle :
    realizes j0 [route [1,16,0,5,12,4,20,3,2,19,13] ++ [19] ++
      (route [6,9,8,21,10,11,17]).reverse ++ [26] ++ route [18,14,15],
      [86,89,88,87,90,91]] [170,6] = true ∧
    realizes j1 [route [1,16,0,3,2,4,19,5,12,13] ++ [19] ++
      (route [6,11,17]).reverse ++ [26] ++ route [18,14,10,21,9,8,20,15],
      [86,89,88,87,90,91]] [170,6] = true :=
  by decide +kernel

def xCycle := [0,1,2,33,10,35,18,37,26,25,24,27,36,17,16,19,34,11,8,9,32,3]
def yCycle := [4,5,38,15,12,13,40,21,20,23,42,29,28,31,30,43,22,41,14,39,6,7]

theorem bypass :
    exchange start j0 [0,1,2,33,10,35,18,37,26,87,88,91,86,19,34,11,8,9,32,3] ∧
    exchange j0 j1 yCycle ∧ exchange j1 goal [16,17,36,27,24,25,26,87,88,91,86,19] ∧
    exchange start mixed xCycle ∧ exchange mixed goal yCycle ∧ (xCycle ++ yCycle).Nodup := by
  unfold exchange; decide +kernel

#print axioms cubic
#print axioms tours
#print axioms active_middle
#print axioms inactive_middle
#print axioms bypass

end Exchange.Bypass
