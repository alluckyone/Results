import Transfer
import BitMembership

namespace Exchange.FixedCeiling.Examples
open WordCNF

/- Both 00 and 11 are legal, but no first step between legal words
is possible. Check the negative answer without running the large search. -/
def eqH : Digraph 2 := (· == ·)
def locked : Source eqH := ⟨1,#v[0,0],#v[1,1],
  by unfold legal Words.Legal WordCNF.next eqH; decide,
  by unfold legal Words.Legal WordCNF.next eqH; decide⟩

private theorem stuck {u v : Word 1 2} {n} (w : Walk (legal eqH) One u v n) : u = v := by
  cases w with
  | nil => rfl
  | @cons u v _ _ a step t =>
    have c : u 0 = u 1 := beq_iff_eq.mp (a 0 1 rfl)
    have d : v 0 = v 1 := beq_iff_eq.mp (t.start 0 1 rfl)
    obtain ⟨i,ne,eq⟩ := step
    exfalso
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
    · exact ne (c.trans ((eq 1 (by decide)).trans d.symm))
    · exact ne (c.symm.trans ((eq 0 (by decide)).trans d))

theorem negative {k : Nat} (hk : 1 ≤ k) : solveBits k (locked.binary hk).out = some false := by
  obtain ⟨b,h,p⟩ := locked.binary_decision hk
  cases b with
  | false => exact h
  | true =>
    obtain ⟨_,w⟩ := p.mp rfl
    exact absurd (congrFun (stuck w) 0) (by decide)

#print axioms negative

/- Executable regression tests only, not premises of any proof. -/
private def H : Digraph 1 := fun _ _ => true
private def machine : Machine 1 :=
  ⟨2,0,0,fun i _ _ => if i = 0 then .step 1 .stay .stay (some (0,0)) else .halt false⟩
private def g : Generator 1 := ⟨machine,1,0⟩

def sample (k : Nat) (hk : 1 ≤ k) := do
  let p ← g.compile H hk []
  let I ← Codec.unpack p.out
  let valid := [I.start,I.goal,I.tour].all fun x =>
    x.length == I.graph.vs.length && I.graph.degree x
  let diff := I.graph.es.filter (Table.changed I.start I.goal)
  return (I.graph.vs.length,I.graph.es.length,valid,diff.length)

#guard (machine.emit 1 (machine.start [])).isNone
#guard (Source.parse (q := 1) (fun _ _ => false) [(0,0),(0,0)]).isNone
#guard sample 2 (by decide) == some (456,684,true,44)

private def a : Label := .port (.letter 2 3,.box 4 true) false
private def b : Label := .cable (.flag 1,.joint 1) 0 3
private def c : Label := .pad 0 5
private def tri : Table Label := ⟨[a,b,c],[(a,b),(b,c),(c,a)]⟩
private def input : Instance Label := ⟨tri,tri.es,tri.es.reverse,tri.es⟩
private def bits := Codec.packet.bits input

#guard solveBits 1 bits == some true
#guard solveBits 0 bits == some false
#guard solveBits 1 (Codec.packet.bits {input with goal := (a,a)::input.goal}) == some false
#guard (solveBits 1 bits.dropLast).isNone
#guard (solveBits 1 (bits ++ [false])).isNone
#guard (tri.indexed input.start input.goal 1 25).isNone

/- The triangle need not be cubic. A repeated vertex, however, is
invalid even though the degree tests alone still succeed. -/
private def duplicate := Codec.packet.bits {input with graph := {tri with vs := a :: tri.vs}}
#guard BitMachine.accept 1 (Codec.unpack bits)
#guard !BitMachine.accept 1 (Codec.unpack duplicate)
#guard !BitMachine.accept 1 (Codec.unpack (bits ++ [false]))

end Exchange.FixedCeiling.Examples
