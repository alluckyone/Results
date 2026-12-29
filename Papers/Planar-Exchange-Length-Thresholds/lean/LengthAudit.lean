import Lean

/- Candidate arithmetic and finite prism witness certificates.
   These do not formalize the Kasteleyn, topological, or universal prism proofs. -/

namespace PlanarExchangeLength

theorem oddHalfOfPreservingExchange (a b k : Nat)
    (h : (a + b + k + 1) % 2 = 0)
    (heq : a % 2 = b % 2) : k % 2 = 1 := by omega

theorem preservingLength (a b k : Nat)
    (h : (a + b + k + 1) % 2 = 0)
    (heq : a % 2 = b % 2) : (2*k) % 4 = 2 := by omega

theorem facialHamiltonianSplit (b k : Nat)
    (h : 1+b = k+1) : b = k := by omega

theorem prismLengthThreshold (m r : Nat)
    (h : m = 2*r+2) : 2*m-2 = 4*r+2 := by omega

abbrev Edge := Nat × Nat

def e (u v : Nat) : Edge := (min u v, max u v)
def top (m i : Nat) : Edge := e i ((i+1)%m)
def bottom (m i : Nat) : Edge := e (m+i) (m+(i+1)%m)
def rung (m i : Nat) : Edge := e i (m+i)

def prism (m : Nat) : List Edge :=
  (List.range m).flatMap fun i => [top m i, bottom m i, rung m i]

def gap (m : Nat) : List Edge :=
  (List.range m).flatMap (fun i =>
    (if i == 0 then [] else [top m i,bottom m i]) ++
    (if i == 0 || i == 1 then [rung m i] else []))

def zig (m : Nat) : List Edge :=
  (List.range m).flatMap fun i =>
    [if i%2 == 0 then top m i else bottom m i, rung m i]

def diff (a b : List Edge) : List Edge :=
  (a.filter fun x => !(b.contains x)) ++
  (b.filter fun x => !(a.contains x))

def incident (v : Nat) (x : Edge) : Bool :=
  x.1 == v || x.2 == v

def degree (es : List Edge) (v : Nat) : Nat :=
  (es.filter (incident v)).length

def step (n : Nat) (es : List Edge) (vs : List Nat) : List Nat :=
  (List.range n).filter fun v =>
    vs.contains v || es.any (fun x =>
      (x.1 == v && vs.contains x.2) || (x.2 == v && vs.contains x.1))

def support (n : Nat) (es : List Edge) : List Nat :=
  (List.range n).filter fun v => es.any (incident v)

def connectedOnSupport (n : Nat) (es : List Edge) : Bool :=
  match support n es with
  | [] => false
  | v :: _ =>
    ((List.range n).foldl (fun vs _ => step n es vs) [v]).length ==
      (support n es).length

def isHam (n : Nat) (es : List Edge) : Bool :=
  (List.range n).all (fun v => degree es v == 2) &&
    connectedOnSupport n es

def witness (m : Nat) : Bool :=
  let a := gap m
  let b := zig m
  let d := diff a b
  isHam (2*m) a && isHam (2*m) b &&
    a.all (fun x => (prism m).contains x) &&
    b.all (fun x => (prism m).contains x) &&
    connectedOnSupport (2*m) d &&
    d.length == 2*m-2

theorem finitePrismWitnesses : ([4,6,8,10,12,14,16,18] : List Nat).all witness = true := by
  decide +kernel

end PlanarExchangeLength
#print axioms PlanarExchangeLength.oddHalfOfPreservingExchange
#print axioms PlanarExchangeLength.preservingLength
#print axioms PlanarExchangeLength.facialHamiltonianSplit
#print axioms PlanarExchangeLength.prismLengthThreshold
#print axioms PlanarExchangeLength.finitePrismWitnesses
