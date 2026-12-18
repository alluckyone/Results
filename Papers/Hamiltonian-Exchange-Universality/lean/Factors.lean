import Representation
import Routes

namespace Exchange
namespace Blocks

/- Depth zero has one two-vertex block with a single internal edge.
At positive depth each of the s blocks is a copy of K₃,₃ minus 01. -/
abbrev Stage (s : Nat) := Fin (s-1+1)
def order (s : Nat) := if s = 0 then 2 else 6
def inside (s : Nat) (i : Fin 4) := if s = 0 then [(0,1)] else path i

def fits (s : Nat) (es : Edges) (a b : Bool) :=
  if s = 0 then es.Sublist [(0,1)] ∧ deg es 0 + a.toNat = 2 ∧ deg es 1 + b.toNat = 2
  else es.Sublist block ∧ patterns es a b = true

theorem plain {es : Edges} {a b : Bool} (h : fits 0 es a b) :
    es = [(0,1)] ∧ a = true ∧ b = true := by
  obtain ⟨sub,l,r⟩ := h
  simp only [List.sublist_cons_iff,List.sublist_nil] at sub
  rcases sub with rfl|⟨_,rfl,rfl⟩ <;> cases a <;> cases b <;> simp_all [deg]

theorem equal {s : Nat} {es : Edges} {a b : Bool} (h : fits s es a b) : a = b := by
  by_cases z : s = 0
  · subst s; exact (plain h).2.1.trans (plain h).2.2.symm
  · rw [fits,if_neg z] at h; exact port_eq h.1 h.2

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem table_paths : (∀ i, (path i).Sublist block ∧ patterns (path i) true true = true) ∧
    (∀ i j, path i = path j → i = j) := by decide

theorem placed (s : Nat) (i : Fin 4) : fits s (inside s i) true true := by
  by_cases z : s = 0
  · subst s; simp [inside,fits,deg]
  · simpa only [fits,inside,if_neg z] using table_paths.1 i

theorem index {s : Nat} {es : Edges} (h : fits s es true true) :
    ∃ i, es = inside s i := by
  by_cases z : s = 0
  · subst s; exact ⟨0,(plain h).1⟩
  · rw [fits,if_neg z] at h
    have m : es ∈ table true true := List.mem_filter.mpr ⟨exhaustive h.1,h.2⟩
    obtain ⟨i,e⟩ := List.get_of_mem m
    exact ⟨Fin.cast active.1 i,by rw [inside,if_neg z]; exact e.symm⟩

theorem unique {s : Nat} (pos : 0 < s) {i j : Fin 4} (e : inside s i = inside s j) : i = j := by
  simp only [inside,if_neg (Nat.ne_of_gt pos)] at e
  exact table_paths.2 i j e

private def linked (es : Edges) (v : Nat) : Nat → Bool
  | 0 => v == 0
  | n+1 => v == 0 || es.any fun (a,b) =>
      (v == a && linked es b n) || (v == b && linked es a n)

private theorem connected : ∀ i (v : Fin 6), linked (path i) v 5 = true := by decide

theorem constant {α : Type} {s : Nat} (i : Fin 4) (f : Nat → α)
    (mono : ∀ a b, (a,b) ∈ inside s i → f a = f b) (v : Nat) (valid : v < order s) :
    f v = f 0 := by
  by_cases z : s = 0
  · subst s
    change v < 2 at valid
    rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
    · rfl
    · exact (mono 0 1 (by simp [inside])).symm
  simp only [order,inside,if_neg z] at valid mono
  suffices ∀ n u, linked (path i) u n = true → f u = f 0 from this 5 v (connected i ⟨v,valid⟩)
  intro n
  induction n with
  | zero => simp [linked]
  | succ n ih =>
    intro u h
    simp only [linked,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at h
    rcases h with rfl|⟨⟨a,b⟩,he,⟨rfl,r⟩|⟨rfl,r⟩⟩
    · rfl
    · exact (mono _ _ he).trans (ih _ r)
    · exact (mono _ _ he).symm.trans (ih _ r)

#print axioms plain
#print axioms placed
#print axioms index
#print axioms unique
#print axioms constant

end Blocks
namespace Network
open Options Blocks

variable {ι : Type} (G : Network ι) {s : Nat}

abbrev Slot (s : Nat) := G.Socket × Stage s
abbrev Node (s : Nat) := G.Port ⊕ G.Slot s × Nat

def vertex : G.Node s → Prop
  | .inl _ => True
  | .inr (_,v) => v < order s

def inverseMate (i : ι) (c : Bool) (v : Pin (G.size i)) :=
  swap c (boxMap (G.sign i) c v)

@[simp] theorem inverse_mate (i : ι) (c : Bool) (u : Pin (G.size i)) :
    G.inverseMate i c (mate (G.sign i) c u) = u := by
  simp [inverseMate,mate,box_twice,swap_twice]

@[simp] theorem mate_inverse (i : ι) (c : Bool) (v : Pin (G.size i)) :
    mate (G.sign i) c (G.inverseMate i c v) = v := by
  simp [inverseMate,mate,box_twice,swap_twice]

/-- A subset of the options, a separate bit per connector, and a
sublist per block. The only restrictions are local degree-two tests. -/
@[ext] structure Factor (s : Nat) where
  take : (i : ι) → Pin (G.size i) → Bool → Bool
  cord : G.Socket → Fin (s-1+1+1) → Bool
  core : G.Slot s → Edges
  inputs : ∀ i u, (take i u false).toNat + (take i u true).toNat +
    (cord (G.source ⟨i,u⟩) (Fin.last _)).toNat = 2
  outputs : ∀ i v, (take i (G.inverseMate i false v) false).toNat +
    (take i (G.inverseMate i true v) true).toNat + (cord ⟨i,v⟩ 0).toNat = 2
  blocks : ∀ w j, fits s (core (w,j)) (cord w j.castSucc) (cord w j.succ)

def embed (s : Nat) (z : Active ι (G.Slot s)) : G.Factor s where
  take i _ c := z.1 i == c
  cord _ _ := true
  core v := inside s (z.2 v)
  inputs := by intro i u; cases z.1 i <;> rfl
  outputs := by intro i u; cases z.1 i <;> rfl
  blocks := fun _ _ => placed _ _

namespace Factor
variable {G} (F : G.Factor s)

def live (w : G.Socket) := F.cord w 0

theorem sync (w : G.Socket) (j) : F.cord w j = F.live w := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact (equal (F.blocks w j)).symm.trans ih

theorem plain_live (F : G.Factor 0) (w : G.Socket) : F.live w = true :=
  (plain (F.blocks w 0)).2.1

def options (u v : G.Port) := ∃ i p c, u = G.input ⟨i,p⟩ ∧
  v = G.output ⟨i,mate (G.sign i) c p⟩ ∧ F.take i p c = true

/-- Store each undirected edge once. The order is input to output for
options, output to input along wires, and increasing inside a block. -/
def edge : G.Node s → G.Node s → Prop
  | .inl u, .inl v => F.options u v
  | .inl u, .inr ((w,j),a) => u = G.output w ∧ j = 0 ∧ a = 0 ∧ F.cord w 0 = true
  | .inr ((w,j),a), .inl v =>
    v = G.input (G.wire w) ∧ j = Fin.last _ ∧ a = 1 ∧ F.cord w (Fin.last _) = true
  | .inr ((w,j),a), .inr ((v,k),b) =>
    ((w,j) = (v,k) ∧ (a,b) ∈ F.core (w,j)) ∨
    (w = v ∧ j.val+1 = k.val ∧ a = 1 ∧ b = 0 ∧ F.cord w j.succ = true)

def move (H : G.Factor s) := Piece fun u v => ¬(F.edge u v ↔ H.edge u v)

theorem selected (i : ι) (u : Pin (G.size i)) (c : Bool) :
    F.options (G.input ⟨i,u⟩) (G.output ⟨i,mate (G.sign i) c u⟩) ↔ F.take i u c = true := by
  constructor
  · rintro ⟨j,p,d,h,e,t⟩
    simp only [input] at h
    cases h
    have eq : c = d := by
      cases c <;> cases d <;>
        simp_all [output,distinct,Ne.symm (distinct (G.sign i) u)]
    exact eq.symm ▸ t
  · exact fun h => ⟨i,u,c,rfl,rfl,h⟩

#print axioms sync
#print axioms selected

end Factor

theorem faithful (s : Nat) (x y : Active ι (G.Slot s)) :
    G.embed s x = G.embed s y ↔ x.1 = y.1 ∧ (0 < s → x.2 = y.2) := by
  constructor
  · intro h
    constructor
    · funext i
      simpa [embed] using congrArg (fun F => F.take i (.box 0 false) true) h
    · intro pos; funext v
      exact unique pos (congrArg (fun F => F.core v) h)
  · rintro ⟨a,b⟩
    by_cases z : s = 0
    · apply Factor.ext <;> simp [embed,a,z,inside]
    · rw [Prod.ext a (b (by omega))]

theorem exchange_iff (s : Nat) (x y : Active ι (G.Slot s)) (fixed : s = 0 → x.2 = y.2) :
    (G.embed s x).move (G.embed s y) ↔ Cart One One x y := by
  have opt (z : Active ι (G.Slot s)) (u v) :
      (G.embed s z).options u v ↔ Options.selected G.sign z.1 u v := by
    simp [Factor.options,embed,Options.selected,input,output]
  have changed (v : G.Slot s) (a b : Nat) :
      (¬((a,b) ∈ inside s (x.2 v) ↔ (a,b) ∈ inside s (y.2 v))) ↔
      (a,b) ∈ changes (x.2 v) (y.2 v) := by
    by_cases z : s = 0
    · simp [fixed z,changes,diff,List.contains_iff_mem]
    · simp [inside,z,changes,diff,List.contains_iff_mem]
      by_cases h : (a,b) ∈ path (x.2 v) <;> simp [h]
  rw [← cartesian G.sign,exchange,Factor.move]
  apply iff_of_eq
  apply congrArg Piece
  funext u v
  apply propext
  rcases u with u|⟨⟨w,j⟩,a⟩ <;> rcases v with v|⟨⟨r,k⟩,b⟩
  · simp only [Factor.edge,opt,apart,Options.difference]
  · simp [Factor.edge,embed,apart]
  · simp [Factor.edge,embed,apart]
  · by_cases e : (w,j) = (r,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simpa [Factor.edge,apart,embed,cables] using changed (w,j) a b
    · simp only [Factor.edge,apart,embed,cables,e,false_and,false_or,iff_self,not_true]

#print axioms faithful
#print axioms exchange_iff

end Network
end Exchange
