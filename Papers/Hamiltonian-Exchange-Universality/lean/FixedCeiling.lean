import OptionCycles
import WordCNF

namespace Exchange
namespace Splice
variable {ι : Type} {s d p : Nat} (A : Splice ι s d)

theorem graph_order (v : Size ι p) (hs : 1 ≤ s) :
    Size {u : A.Node // A.vertex u} ((6*s+2)*(6*A.net.formula.vars.length-p)+d*8) := by
  have old := A.net.graph_order v s
  rw [if_neg (Nat.ne_of_gt hs)] at old
  refine (old.sum ((Size.fin d).prod (Size.fin 8))).map
    (fun u => match u with
      | .inl x => ⟨.inl x.val,x.property⟩
      | .inr (i,j) => ⟨.inr (i,j.val),j.isLt⟩)
    (fun u => match u with
      | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
      | ⟨.inr (i,j),h⟩ => .inr (i,⟨j,h⟩)) ?_ ?_
  · rintro (⟨_,_⟩|⟨i,⟨_,_⟩⟩) <;> rfl
  · rintro ⟨u|⟨i,j⟩,h⟩ <;> rfl

theorem connected [DecidableEq ι] {E} (tour : A.tour E) (u v) (a : A.vertex u) (b : A.vertex v) :
    Reach A.vertex (fun x y => A.host (x,y) ∨ A.host (y,x)) u v := by
  obtain ⟨n,w⟩ := tour.2 u v a b
  exact ⟨n,w.lift id (fun _ => id) (fun h => Or.imp (tour.1.1 _) (tour.1.1 _) h)⟩

#print axioms graph_order
#print axioms connected
end Splice

namespace FixedCeiling
open WordCNF Selector

variable {n q k : Nat}
abbrev Host (n q k : Nat) := Splice (Var n q) k (k-1)
variable (A : Host n q k)
abbrev Paths := A.net.Slot k → Fin 4

noncomputable def lift (b : Paths A) (z : State n q) := A.write (encode z,b) true
noncomputable def supplied (b : Paths A) (s : Word n q) :=
  A.write (encode (Words.initial s,off),b) false

variable {H : Digraph q} {s t : Word n q} (hk : 1 ≤ k) (e : A.net.formula = WordCNF.repeated k H t)
  (b : Paths A)

include e in
theorem satisfied {z} (h : good H t z) : A.net.formula.bad (encode z) = 0 := by
  rw [e,WordCNF.repeated,CNF.copies_bad,(evaluate _ _ _).mpr h,Nat.mul_zero]

include e hk in
theorem ceiling {z} (h : good H t z) : Minimum (fun m => A.permitted m (lift A b z)) k := by
  have a := A.exact (encode z,b) (satisfied A e h) true
  rwa [show 1 + (if true = true then k-1 else 0) = k by simp; omega] at a

include e hk in
theorem ends (hs : legal H s) :
    A.tour (supplied A b s) ∧
    Minimum (fun m => A.permitted m (lift A b (Words.initial s,off))) k ∧
    Minimum (fun m => A.permitted m (lift A b (Words.initial s,on))) k := by
  have a : good H t (Words.initial s,off) := Words.endpoint t hs _ (.inl rfl)
  have c : good H t (Words.initial s,on) := Words.endpoint t hs _ (.inr rfl)
  exact ⟨A.clean _ (satisfied A e a),ceiling A hk e b a,ceiling A hk e b c⟩

include hk in
theorem step (x y : State n q) (h : Words.Moves x y) :
    A.alternating (lift A b x) (lift A b y) :=
  (A.exchange hk _ _ _).mpr (.inl ⟨(moves x y).mpr h,rfl⟩)

include e hk in
theorem cycles (s : Word n q) :
    A.twoCycles (lift A b (Words.initial s,off)) (lift A b (Words.initial s,on))
      (24*((k+1)/2)-2) := by
  let x := encode (Words.initial s,off)
  let y := encode (Words.initial s,forbidden)
  let z := encode (Words.initial s,on)
  have u : ∀ j, j ≠ Sum.inr false → x j = y j := by
    rintro (i|(_|_)) h <;> first | rfl | exact (h rfl).elim
  have v : ∀ j, j ≠ Sum.inr true → y j = z j := by
    rintro (i|(_|_)) h <;> first | rfl | exact (h rfl).elim
  have ne : false ≠ true := by decide
  have p := A.flip x y b (.inr false) ne u true
  have r := A.flip y z b (.inr true) ne v true
  rw [e,WordCNF.repeated,CNF.copies_count,selectors,
    show 12*((k+1)/2*2)-2 = 24*((k+1)/2)-2 by omega] at p r
  exact A.split (i := .inr false) (j := .inr true) (by simp) (A.written (y,b) true)
    (step A hk b _ (Words.initial s,forbidden) (.inr ⟨rfl,.inl ⟨ne,rfl⟩⟩))
    (step A hk b (Words.initial s,forbidden) _ (.inr ⟨rfl,.inr ⟨rfl,ne⟩⟩)) p r

include e hk

/-- Only the endpoints have prescribed cube and cable choices. First
contract the chain, then erase arbitrary cable changes, then decode bits. -/
theorem project {x y : State n q} {m}
    (w : Walk (A.permitted k) A.alternating (lift A b x) (lift A b y) m) :
    Within (good H t) Words.Moves x y m := by
  obtain ⟨i,p,r⟩ := A.project_walk hk (Nat.le_refl _) w
  rw [lift,lift,A.down_write,A.down_write] at p
  have a := (A.net.cubic_sets hk (Nat.le_refl _)).walk (x := (encode x,b)) (y := (encode y,b)) |>.mp p
  obtain ⟨j,c,l⟩ := a.fst (P := fun u => (formula H t).bad u = 0)
    (fun z h => (budget hk H t z.1).mp (e ▸ h))
  exact ⟨j,(model H t).walk.mp c,Nat.le_trans l r⟩

theorem lift_walk {x y : State n q} {m} (p : Walk (good H t) Words.Moves x y m) :
    Walk (A.permitted k) A.alternating (lift A b x) (lift A b y) m :=
  p.lift (lift A b) (fun _ h => (ceiling A hk e b h).1) (step A hk b _ _)

theorem distance (s : Word n q) (m : Nat) :
    Within (A.permitted k) A.alternating (lift A b (Words.initial s,off))
      (lift A b (Words.initial s,on)) m ↔
    ∃ j, Walk (legal H) One s t j ∧ 4*j+2*(n+1)+2 ≤ m := by
  rw [← Words.prescribed]
  constructor
  · rintro ⟨_,w,h⟩
    obtain ⟨j,p,u⟩ := project A hk e b w
    exact ⟨j,p,Nat.le_trans u h⟩
  · rintro ⟨j,p,u⟩; exact ⟨j,lift_walk A hk e b p,u⟩

theorem project_source {m} (w : Walk (A.permitted k) A.alternating
    (lift A b (Words.initial s,off)) (lift A b (Words.initial s,on)) m) :
    ∃ j, Walk (legal H) One s t j ∧ 4*j+2*(n+1)+2 ≤ m :=
  (distance A hk e b s m).mp ⟨m,w,Nat.le_refl _⟩

theorem reach (s : Word n q) :
    Reach (A.permitted k) A.alternating (lift A b (Words.initial s,off))
      (lift A b (Words.initial s,on)) ↔ Reach (legal H) One s t := by
  constructor
  · rintro ⟨_,w⟩
    obtain ⟨j,p,_⟩ := project_source A hk e b w
    exact ⟨j,p⟩
  · rintro ⟨j,p⟩
    obtain ⟨m,w,_⟩ := (distance A hk e b s _).mpr ⟨j,p,Nat.le_refl _⟩
    exact ⟨m,w⟩

omit e A in
/-- The prescribed-target combinatorial reduction. The word length is
`n+1`, the depth is `k` and the number of inserted cubes is `k-1`. -/
theorem reduction (hs : legal H s) (ht : legal H t) :
    ∃ A : Host n q k, A.net.formula = WordCNF.repeated k H t ∧ ∀ b : Paths A,
      let F := lift A b (Words.initial s,off)
      let T := lift A b (Words.initial s,on)
      A.tour (supplied A b s) ∧ Minimum (fun m => A.permitted m F) k ∧
      Minimum (fun m => A.permitted m T) k ∧ A.twoCycles F T (24*((k+1)/2)-2) ∧
      (Reach (A.permitted k) A.alternating F T ↔ Reach (legal H) One s t) ∧
      ∀ m, (Within (A.permitted k) A.alternating F T m ↔
        ∃ j, Walk (legal H) One s t j ∧ 4*j+2*(n+1)+2 ≤ m) ∧
        (Within A.twoFactor A.alternating F T m ↔ 2 ≤ m) := by
  obtain ⟨G,φ⟩ := construct hk H t ht
  let A : Host n q k := ⟨G,G.point ⟨0,0⟩ false false⟩
  refine ⟨A,φ,fun b => ?_⟩
  obtain ⟨tour,a,c⟩ := ends A hk φ b hs
  have pair := cycles A hk φ b s
  exact ⟨tour,a,c,pair,reach A hk φ b s,fun m => ⟨distance A hk φ b s m,
    A.unrestricted a.1.1 c.1.1 pair m⟩⟩

#print axioms ends
#print axioms cycles
#print axioms project
#print axioms lift_walk
#print axioms distance
#print axioms project_source
#print axioms reach
#print axioms reduction
end FixedCeiling
end Exchange
