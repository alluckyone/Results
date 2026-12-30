import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TwoHubAmplification

abbrev State := List Nat
abbrev Edge := Nat × Nat × Nat × Nat
def localStates : List State :=
  [[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,1,0],[3,0,1,2],[3,2,0,1]]
def labels (p : Nat) : List Nat := (List.range 4).filter (· != p)
def val (x : State) (u p : Nat) : Nat := (localStates[x[u]!]!)[p]!
def labelRank (p a : Nat) : Nat := ((labels p).filter (fun b => b < a)).length
def compatible (x : State) (e : Edge) : Bool :=
  match e with
  | (u,p,v,q) => labelRank p (val x u p) == labelRank q (val x v q)
def words : Nat → List State
  | 0 => [[]]
  | n+1 => (words n).flatMap (fun x => (List.range 6).map (fun s => x ++ [s]))
def configs (n : Nat) (es : List Edge) : List State :=
  (words n).filter (fun x => es.all (compatible x))
def localAdj (a b : Nat) : Bool :=
  a != b && ((List.range 4).filter (fun p => localStates[a]![p]! == localStates[b]![p]!)).length == 1
def changed (x y : State) (i p : Nat) : Bool := val x i p != val y i p
def cost (x y : State) (es : List Edge) (g : List Nat) (w : List (Nat × Nat × Nat)) : Nat :=
  let d := (List.range x.length).filter (fun i => x[i]! != y[i]!)
  let ce := es.filter (fun (u,p,_,_) => changed x y u p)
  if d.isEmpty || !(d.all (fun i => localAdj x[i]! y[i]!)) || ce.length + 1 != d.length then 1000
  else d.foldl (fun s i => s + 1 + (if changed x y i g[i]! then 1 else 0)) 0
       + w.foldl (fun s (i,p,k) => s + (if changed x y i p then k else 0)) 0
def closeStep (xs : List State) (c : State → State → Nat) (k : Nat) (r : List State) : List State :=
  xs.filter (fun x => r.any (fun y => x == y || c x y <= k))
def connected (xs : List State) (c : State → State → Nat) (k : Nat) : Bool :=
  match xs with
  | [] => false
  | x::_ => ((List.range xs.length).foldl (fun r _ => closeStep xs c k r) [x]).length == xs.length

def centralEdges : List Edge := [(0,0,1,0),(1,1,2,0)]
def centralCost (x y : State) : Nat :=
  cost x y centralEdges [3,2,3] [(0,1,4),(0,2,4),(2,1,4),(2,2,4)]
def sectorA : List State :=
  [[0,0,2],[0,0,3],[0,1,4],[1,0,2],[1,0,3],[1,1,4],
   [2,3,4],[3,3,4],[5,4,0],[5,4,1],[5,5,2],[5,5,3]]
def sectorB : List State :=
  [[0,1,5],[1,1,5],[2,2,0],[2,2,1],[2,3,5],[3,2,0],
   [3,2,1],[3,3,5],[4,4,0],[4,4,1],[4,5,2],[4,5,3]]
def centralCertificate : Bool :=
  let xs := configs 3 centralEdges
  xs.length == 24 &&
  xs.all (fun x => sectorA.contains x != sectorB.contains x) &&
  sectorA.all (fun x => xs.contains x) && sectorB.all (fun x => xs.contains x) &&
  sectorA.all (fun x => sectorB.all (fun y => centralCost x y > 9)) &&
  connected sectorA centralCost 8 && connected sectorB centralCost 8 &&
  centralCost [0,1,4] [0,1,5] == 10 &&
  connected xs centralCost 10 &&
  [sectorA,sectorB].all (fun c => (List.range 3).all (fun i =>
    (List.range 4).all (fun p => (labels p).all (fun a => c.any (fun x => val x i p == a)))))
theorem central_finite_certificate : centralCertificate = true := by decide


end TwoHubAmplification
#print axioms TwoHubAmplification.central_finite_certificate
