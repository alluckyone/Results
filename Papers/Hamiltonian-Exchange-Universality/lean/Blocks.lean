import Std

namespace Exchange.Blocks

abbrev Edge := Nat × Nat
abbrev Edges := List Edge

def subsets : Edges → List Edges
  | [] => [[]]
  | e::es => let t := subsets es; t ++ t.map (e :: ·)

theorem exhaustive {es g : Edges} (h : es.Sublist g) : es ∈ subsets g := by
  induction h with
  | slnil => simp [subsets]
  | cons e _ ih => exact List.mem_append_left _ ih
  | cons₂ e _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

def deg (es : Edges) (v : Nat) := (es.filter fun (x,y) => x == v || y == v).length

def diff (a b : Edges) := a.filter (!b.contains ·) ++ b.filter (!a.contains ·)

private def neighbors (es : Edges) (v : Nat) := es.filterMap fun (x,y) =>
  if v == x then some y else if v == y then some x else none

private def flood (es : Edges) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen | _+1, [], seen => seen
  | n+1, x::xs, seen =>
    if seen.contains x then flood es n xs seen
    else flood es n (neighbors es x ++ xs) (x::seen)

/-- At most one initial entry and one per oriented incidence are enqueued. -/
def components (es : Edges) (vertices : List Nat) : Nat :=
  (vertices.foldl (fun (p : List Nat × Nat) v =>
    if p.1.contains v then p else (flood es (2*es.length+1) [v] p.1, p.2+1)) ([],0)).2

def cycle (es : Edges) : Bool :=
  let vs := es.flatMap fun e => [e.1,e.2]
  components es vs == 1 && vs.all fun v => deg es v == 2

def block : Edges := [(0,3),(0,5),(1,2),(1,4),(2,3),(2,5),(3,4),(4,5)]

def patterns (es : Edges) (l r : Bool) : Bool :=
  deg es 0 + l.toNat == 2 && deg es 1 + r.toNat == 2 &&
    [2,3,4,5].all fun v => deg es v == 2

def table (l r : Bool) := (subsets block).filter (fun es => patterns es l r)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem ports : table false true = [] ∧ table true false = [] := by decide

theorem port_eq {es : Edges} {l r : Bool} (he : es.Sublist block) (ok : patterns es l r) :
    l = r := by
  have m : es ∈ table l r := List.mem_filter.mpr ⟨exhaustive he,ok⟩
  cases l <;> cases r <;> first | rfl | simp [ports.1,ports.2] at m

inductive Chain : Bool → List Edges → Bool → Prop where
  | nil {l} : Chain l [] l
  | cons {l r t es tail} : es.Sublist block → patterns es l r →
      Chain r tail t → Chain l (es::tail) t

theorem chain {l r : Bool} {ps : List Edges} (h : Chain l ps r) :
    l = r ∧ ∀ es ∈ ps, es ∈ table l l := by
  induction h with
  | nil => simp
  | cons sub ok _ ih =>
    obtain rfl := port_eq sub ok
    exact ⟨ih.1,List.forall_mem_cons.mpr ⟨List.mem_filter.mpr ⟨exhaustive sub,ok⟩,ih.2⟩⟩

theorem active :
    (table true true).length = 4 ∧ (table true true).Nodup ∧
    (table true true).all (fun es => components es (List.range 6) == 1) = true := by decide

theorem inactive : (table false false).length = 2 ∧
    (table false false).all cycle = true := by decide

theorem exchanges :
    (table true true).all (fun p => (table true true).all fun q =>
      p == q || (cycle (diff p q) && [4,6].contains (diff p q).length)) = true := by decide

/-- The selections in the one-inactive-wire construction (Proposition 12). -/
theorem bypass :
    let p : Edges := [(0,3),(1,4),(2,3),(2,5),(4,5)]
    let q : Edges := [(0,3),(0,5),(1,2),(1,4),(2,3),(4,5)]
    p ∈ table true true ∧ q ∈ table false false ∧ diff p q = [(2,5),(0,5),(1,2)] := by
  decide

/- Cube minus 01. Clean path or dirty path plus a detached square. -/
def cube : Edges := [(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]

def pad (es : Edges) (l r : Bool) : Bool :=
  patterns es l r && deg es 6 == 2 && deg es 7 == 2

set_option maxRecDepth 12000 in
theorem padPorts : (subsets cube).all (fun es =>
    !pad es false true && !pad es true false &&
      (!pad es true true || ((flood es (2*es.length+1) [0] []).contains 1 &&
        [1,2].contains (components es (List.range 8))))) = true := by decide

theorem pads :
    let clean : Edges := [(0,2),(2,6),(4,6),(4,5),(5,7),(3,7),(1,3)]
    let dirty : Edges := [(0,2),(2,3),(1,3),(4,5),(5,7),(6,7),(4,6)]
    clean.Nodup ∧ dirty.Nodup ∧ (clean ++ dirty).all cube.contains = true ∧
    pad clean true true = true ∧ pad dirty true true = true ∧
    components clean (List.range 8) = 1 ∧ components dirty (List.range 8) = 2 := by decide

/- G₀((x)), using the vertex IDs of build([(1,)], depth=0). -/
def wires : Edges := [(0,17),(1,16),(2,15),(3,12),(4,11),(5,10),(6,13),(7,14),
  (8,19),(9,18),(10,11),(12,13),(14,15),(16,17),(18,19)]
def zero : Edges := [(0,1),(2,9),(3,8),(4,5),(6,7)]
def one : Edges := [(0,3),(1,2),(4,7),(5,8),(6,9)]

theorem unitGraph :
    let g := wires ++ zero ++ one
    g.Nodup ∧ g.all (fun (x,y) => x < y && y < 20 && x % 2 != y % 2) = true ∧
    components g (List.range 20) = 1 ∧
    (List.range 20).all (fun v => deg g v == (if v < 10 then 3 else 2)) = true ∧
    wires.all (fun e => deg g e.2 == 2) = true ∧
    (List.range 10).all (fun v => deg wires v == 1) = true := by decide

theorem unitOptions :
    ((subsets (zero ++ one)).filter fun es => (List.range 10).all fun v => deg es v == 1)
      = [one,zero] := by decide

theorem unitFactors :
    let f := wires ++ zero
    let t := wires ++ one
    (List.range 20).all (fun v => deg f v == 2 && deg t v == 2) = true ∧
    components f (List.range 20) = 3 ∧ components t (List.range 20) = 1 ∧
    cycle (diff f t) = true ∧ (diff f t).length = 10 := by decide

#print axioms exhaustive
#print axioms ports
#print axioms chain
#print axioms active
#print axioms inactive
#print axioms exchanges
#print axioms bypass
#print axioms padPorts
#print axioms pads
#print axioms unitGraph
#print axioms unitOptions
#print axioms unitFactors

end Exchange.Blocks
