import BitWires

namespace Exchange.FixedCeiling.BitMachine
open WordCNF
variable {q k m : Nat}

def node (A : Host m q k) (x : A.Node) := vertex (label A x)
def pairBits (A : Host m q k) (p : A.Pair) := pack (node A p.1) (node A p.2)
def outerBits (A : Host m q k) (p : A.net.Pair k) := pairBits A (A.outer p)

theorem node_inj (A : Host m q k) : Faithful (node A) :=
  fun {_ _} h => label_inj A _ _ (vertex_inj h)
theorem pair_inj (A : Host m q k) : Faithful (pairBits A) :=
  fun {_ _} h => Prod.ext (node_inj A (pack_inj h).1) (node_inj A (pack_inj h).2)
theorem outer_inj (A : Host m q k) : Faithful (outerBits A) :=
  fun {_ _} h => A.outer_inj (pair_inj A h)

def colours (s : WordCNF.Word m q) (sw : Option Selector.Switch) (x : Var m q) :=
  match sw with
  | none => [false,true]
  | some z => [encode (Words.initial s,z) x]

variable {I : Type} {n : I → Nat} {e : I → BitMachine.Word} {A : ∀ i, Host (n i) q k}
  {u : ∀ i, (A i).net.Socket} {s : ∀ i, Vector (Fin q) (n i+1)}

private def cable (a : BitMachine.Word) (j v : Nat) :=
  true::false::(a ++ (Codec.unary.bits j ++ Codec.unary.bits v))
private def port (a : BitMachine.Word) (b : Bool) := false::(a ++ [b])

private theorem cable_time {x : I → BitMachine.Word} (a : Time e x) (j v : Nat) :
    Time e (fun i => cable (x i) j v) :=
  ((a.cat (.const _ (Codec.unary.bits j ++ Codec.unary.bits v))).cons false).cons true

private theorem port_time {x : I → BitMachine.Word} (a : Time e x) (b : Bool) :
    Time e (fun i => port (x i) b) := (a.cat (.const _ [b])).cons false

namespace Live
variable (t : Live e (fun i => (A i).net) u)
include t

theorem connector (j : Network.Join k) :
    Time e (fun i => outerBits (A i) ((A i).net.connector (u i) j)) := by
  cases j using Fin.cases with
  | zero =>
    apply ((port_time t.src true).pair (cable_time t.src 0 0)).eq
    intro i
    rw [Network.first]; rfl
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      apply ((cable_time t.src (k-1) 1).pair (port_time t.dst false)).eq
      intro i
      rw [Fin.succ_last,Network.last]; rfl
    | cast j =>
      apply ((cable_time t.src j.val 1).pair (cable_time t.src (j.val+1) 0)).eq
      intro i
      rw [Network.middle]; rfl

private theorem optionEdge (c : Bool) :
    Time e (fun i => outerBits (A i) ((A i).net.optionEdge (u i).1 (u i).2 c)) :=
  (port_time t.src false).pair (port_time (t.option c) true)

private theorem options (w : Time e (fun i => letters (s i))) (sw : Option Selector.Switch) :
    Time e (fun i => rows (outerBits (A i)) ((colours (s i).get sw (u i).1).map
      ((A i).net.optionEdge (u i).1 (u i).2))) := by
  have l := t.optionEdge false
  have r := t.optionEdge true
  cases sw with
  | none => exact l.pair (r.pair (.const _ []))
  | some z =>
    have a := Time.initial z w t.name
    apply ((a.select r l).pair (.const _ [])).eq
    intro i
    simp only [colours,List.map_cons,List.map_nil,rows]
    cases encode (Words.initial (s i).get,z) (u i).1 <;> rfl

theorem chunk (w : Time e (fun i => letters (s i))) (sw : Option Selector.Switch)
    (core : Blocks.Edges) :
    Time e (fun i => rows (outerBits (A i))
      ((A i).net.chunk k (colours (s i).get sw) core (u i)).out) := by
  have cords := Time.fixedMap (indices (k-1+1+1)) (fun i => outerBits (A i))
    (fun i => (A i).net.connector (u i)) (fun j => t.connector j)
  have blocks := Time.fixedGather (indices (k-1+1)) (fun i => outerBits (A i))
    (fun i j => core.map ((A i).net.internal (u i,j)))
    (fun j => Time.fixedMap core _ _ (fun p =>
      (cable_time t.src j.val p.1).pair (cable_time t.src j.val p.2)))
  apply ((t.options w sw).append (cords.append blocks)).eq
  intro i
  simp only [Network.chunk,Work.join,Work.paint,Work.emit,Work.gather_out]

end Live

namespace Ready
variable (h : Ready e (fun i => (A i).net)) {p : ∀ i, (A i).net.Pos × Bool}
include h

private theorem pieces (a : Time e (fun i => visit (p i))) (w : Time e (fun i => letters (s i)))
    (sw : Option Selector.Switch) (core : Blocks.Edges) :
    Time e (fun i => rows (outerBits (A i)) (((A i).net.pinsOf ((A i).net.box (p i))).flatMap
      fun u => ((A i).net.chunk k (colours (s i).get sw) core u).out)) := by
  let F := fun i => (A i).net
  let b := fun i => (F i).box (p i)
  let chunks := fun i u => ((F i).chunk k (colours (s i).get sw) core u).out
  let last (i) := (b i).2.val < (F i).size (b i).1
  let extra (i) : List (F i).Socket :=
    if g : last i then [⟨(b i).1,.joint ⟨(b i).2.val,g⟩⟩] else []
  have box (side : Bool) := (h.boxPin side a).chunk (A := A) w sw core
  have name := h.name a
  have rank := h.rank a
  have test : Time e (fun i => truth (decide (last i))) := rank.lt (h.size name)
  have joint : Time e (fun i => rows (outerBits (A i)) ((extra i).flatMap (chunks i))) := by
    apply test.split
    · let D := {i // decide (last i) = true}
      let f := fun j : D => j.val
      let idx (j : D) : Fin ((F (f j)).size (b (f j)).1) :=
        ⟨(b (f j)).2.val,of_decide_eq_true j.property⟩
      have t := (h.pull f).jointPin (x := fun j => (b (f j)).1) (j := idx)
        (name.pull f) (rank.pull f)
      apply (t.chunk (A := fun j => A (f j)) (w.pull f) sw core).eq
      intro j
      simp only [extra,dif_pos (of_decide_eq_true j.property),List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
      rfl
    · exact (Time.const _ []).eq (fun i => by
        rw [show extra i.val = [] from dif_neg (of_decide_eq_false i.property)]; rfl)
  apply (((box false).append (box true)).append joint).eq
  intro i
  rw [Network.pinsOf,List.flatMap_append,List.flatMap_cons,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

/-- Traverse passes in the original order. Each contributes the
chunks of its two box pins and, unless last, its fusion pin. -/
theorem edgeList (w : Time e (fun i => letters (s i))) (sw : Option Selector.Switch)
    (core : Blocks.Edges) :
    Time e (fun i => rows (outerBits (A i))
      ((A i).net.edgeList k (colours (s i).get sw) core).out) := by
  let ps := fun i => (Network.passes (A i).net.m (A i).net.width).out
  let c := fun i => visit (w := (A i).net.width)
  let f := fun i p => ((A i).net.pinsOf ((A i).net.box p)).flatMap
    (fun u => ((A i).net.chunk k (colours (s i).get sw) core u).out)
  let J := (i : I) × (A i).net.Pos × Bool
  have part := Ready.pieces (I := J) (A := fun r => A r.1) (p := fun r => r.2)
    (s := fun r => s r.1) (h.lift c) (Time.arg e c) (w.lift c) sw core
  have all := Time.gather c (fun i => outerBits (A i)) ps f h.passes part
  exact all.eq (fun _ => by
    simp only [Network.edgeList,Network.pinList,Work.gather_out,Work.emit,List.flatMap_assoc,f,ps])

#print axioms Live.connector
#print axioms Live.chunk
#print axioms edgeList
end Ready
end Exchange.FixedCeiling.BitMachine
