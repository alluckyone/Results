import CyclicSites
import TableLayout
import Growth
import WrochnaRewrite

namespace Exchange.FixedCeiling
open WordCNF Rewriting
open scoped Splice
variable {n q k : Nat} {H : Digraph q} {t : Word n q}

namespace Layout

/- A column needs no site coordinate. Its remaining vertex names
range over this fixed finite catalogue, including the extra cubes. -/
private abbrev Name (q : Nat) := Option (Fin q) ⊕ Bool
private abbrev Pin (r : Nat) := (Fin r × Bool) ⊕ Fin r
private def ranks (q k : Nat) := 2*(3*groupLimit q k)
private abbrev Shape (q k : Nat) :=
  (Name q × Pin (ranks q k) × (Bool ⊕ Fin (k-1+1) × Fin 6)) ⊕ Fin (k-1) × Fin 8

def width (q k : Nat) := Book.size (Shape q k)

private def nameAt (i : Nat) : Name q → Key
  | .inl (some a) => .letter i a
  | .inl none => .flag i
  | .inr b => .switch b

private def pinAt {r : Nat} : Pin r → PinID
  | .inl (j,b) => .box j b
  | .inr j => .joint j

private def draw (i : Nat) : Shape q k → Label
  | .inl (x,u,.inl b) => .port (nameAt i x,pinAt u) b
  | .inl (x,u,.inr (j,a)) => .cable (nameAt i x,pinAt u) j a
  | .inr (j,a) => .pad j a

private theorem name (x : Var n q) : ∃ a : Name q, nameAt (home x).val a = key x := by
  rcases x with (⟨i,a⟩|i)|b
  · exact ⟨.inl (some a),rfl⟩
  · exact ⟨.inl none,rfl⟩
  · exact ⟨.inr b,rfl⟩

variable (A : Host n q k)

/-- Keep all ports of a variable together. Give every cable vertex
its source variable, including pads on the chosen cable. -/
def owner : A.Node → Var n q
  | .inl (.inl v) => v.1
  | .inl (.inr ((w,_),_)) => w.1
  | .inr _ => A.wire.1

def grade (v : A.Node) := column (owner A v)

variable (hk : 1 ≤ k) (e : A.net.formula = WordCNF.repeated k H t)

include e in
private theorem pin_name (i : Var n q) (u : Options.Pin (A.net.size i)) :
    ∃ p : Pin (ranks q k), pinAt p = pin u := by
  have cap : A.net.size i + 1 ≤ ranks q k := by
    rw [A.net.boxes_at,e]
    exact Nat.mul_le_mul_left 2 (occurrences H t k i)
  cases u with
  | box j b => exact ⟨.inl (⟨j.val,by omega⟩,b),rfl⟩
  | joint j => exact ⟨.inr ⟨j.val,by omega⟩,rfl⟩

include e in
private theorem represents (v) (h : A.vertex v) :
    ∃ s : Shape q k, draw (home (owner A v)).val s = label A v := by
  rcases v with (⟨i,u|u⟩|⟨⟨⟨i,u⟩,j⟩,a⟩)|⟨j,a⟩
  · obtain ⟨x,r⟩ := name i
    obtain ⟨p,s⟩ := pin_name A e i u
    exact ⟨.inl (x,p,.inl false),by rw [draw,owner,r,s]; rfl⟩
  · obtain ⟨x,r⟩ := name i
    obtain ⟨p,s⟩ := pin_name A e i u
    exact ⟨.inl (x,p,.inl true),by rw [draw,owner,r,s]; rfl⟩
  · obtain ⟨x,r⟩ := name i
    obtain ⟨p,s⟩ := pin_name A e i u
    change a < Blocks.order k at h
    have ha : a < 6 := by unfold Blocks.order at h; split at h <;> omega
    exact ⟨.inl (x,p,.inr (j,⟨a,ha⟩)),by rw [draw,owner,r,s]; rfl⟩
  · exact ⟨.inr (j,⟨a,h⟩),rfl⟩

include hk e

theorem stripe_size (i : Nat) : (A.graph.out.stripe (grade A) i).length ≤ width q k := by
  let xs := A.graph.out.stripe (grade A) i
  by_cases empty : xs = []
  · change xs.length ≤ _; rw [empty]; exact Nat.zero_le _
  obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil xs empty
  let site := (home (owner A u)).val
  have nd : xs.Nodup := List.filter_sublist.nodup (A.graph_well hk).1
  have inj := distinct_map (label_inj A) nd
  have sub (v) (h : v ∈ xs.map (label A)) :
      v ∈ (Book.all (α := Shape q k)).map (draw site) := by
    obtain ⟨z,a,rfl⟩ := List.mem_map.mp h
    have same : grade A u = grade A z := (of_decide_eq_true (List.mem_filter.mp m).2).trans
      (of_decide_eq_true (List.mem_filter.mp a).2).symm
    have eq : site = (home (owner A z)).val :=
      ((layout (home (owner A u)).isLt (home (owner A z)).isLt).2.1).mp same
    obtain ⟨s,r⟩ := represents A e z ((A.graph_vertices hk _).mp (List.mem_filter.mp a).1)
    exact List.mem_map.mpr ⟨s,Book.mem _,by rw [eq,r]⟩
  have bound := lower_card inj sub
  rw [List.length_map,List.length_map] at bound
  exact bound

theorem host_span (p) (h : A.host p) :
    grade A p.1 ≤ grade A p.2+6 ∧ grade A p.2 ≤ grade A p.1+6 := by
  rcases h with ⟨p,r,_,rfl⟩|⟨j,rfl⟩|⟨i,r,_,rfl⟩
  · rcases r with ⟨i,u,c,rfl⟩|⟨w,j,rfl⟩|⟨z,f,_,rfl⟩
    · exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
    · cases j using Fin.cases with
      | zero => rw [A.net.first]; exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
      | succ j =>
        cases j using Fin.lastCases with
        | last => rw [Fin.succ_last,A.net.last]; exact wire_span A.net hk e w
        | cast j => rw [A.net.middle]; exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
    · exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  · have left : grade A (A.link j).1 = column A.wire.1 := by
      cases j using Fin.cases
      · rw [A.start,Splice.cut,A.net.last]; rfl
      · rw [A.leave]; rfl
    rw [left]
    cases j using Fin.lastCases
    · rw [A.finish,Splice.cut,A.net.last]; exact wire_span A.net hk e A.wire
    · rw [A.enter]; exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  · exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem banded : A.graph.out.Banded (7 * width q k) :=
  A.graph.out.banded_of_stripes (grade A) (d := 6) (A.graph_well hk) (stripe_size A hk e)
    (fun p m => host_span A hk e p ((A.graph_edges _).mp m))

#print axioms stripe_size
#print axioms host_span
#print axioms banded
end Layout

theorem Source.banded (z : Source H) (hk : 1 ≤ k) :
    (z.reduce hk).out.graph.Banded (7 * Layout.width q k) := by
  let a := setup hk H z.target.get z.last
  let G := a.val.out
  exact G.graph.out.banded_rename (label G) (label_inj G) (Layout.banded G hk a.property.1)

#print axioms Source.banded
end Exchange.FixedCeiling
