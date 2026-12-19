import ClockPeaks
import ClockParity

namespace Exchange.Seam.Clock
variable {X E : Type} {G : Graph E} {M : Space X}

/-- An undirected bit assignment with zero sum on triangles and squares. -/
structure Flat (V : X → Prop) (R : X → X → Prop) (f : X → X → Bool) : Prop where
  symm : ∀ {x y}, V x → V y → R x y → f x y = f y x
  triangle : ∀ {x y t}, V x → V y → V t → R x y → R x t → R y t →
    f x t = (f x y ^^ f y t)
  square : ∀ {x y u t}, V x → V y → V u → V t → R x y → R x u → R y t → R u t →
    (f x y ^^ f y t) = (f x u ^^ f u t)

def Exact (H : Graph E) (s : Mask E) (f : Mask E → Mask E → Bool) :=
  ∃ F : Mask E → Bool, ∀ x y, Reach (H.Tour []) H.move s x → H.Tour [] y → H.move x y →
    F x = (f x y ^^ F y)

/-- Up to vertex potentials, every locally flat edge assignment is
zero or the single marking detected by the shortest odd return. -/
def OneBit (H : Graph E) (s : Mask E) (W : Nat) :=
  ∃ red, Threshold H s W red ∧ ∀ f, Flat (H.Tour []) H.move f →
    Exact H s f ∨ Exact H s (fun x y => f x y ^^ decide (red x y = 1))

namespace Space
variable (M : Space X) (o : X) (f : X → X → Bool)

private def down (x y : X) := M.edge x y ∧ M.dist x o = M.dist y o+1

open Classical in
private noncomputable def potential (x : X) : Bool :=
  if h : ∃ y, down M o x y then f x h.choose ^^ potential h.choose else false
termination_by M.dist x o
decreasing_by have := h.choose_spec.2; omega

variable (a : M.Peaks) (flat : Flat (fun _ => True) M.edge f)
include a flat

private theorem decrease {x y} (c : M.same x o) (m : M.edge x y) (d : M.dist x o=M.dist y o+1) :
    potential M o f x = (f x y ^^ potential M o f y) := by
  generalize size : M.dist x o = n
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    have h : ∃ y, down M o x y := ⟨y,m,d⟩
    rw [potential,dif_pos h]
    by_cases e : h.choose = y
    · rw [e]
    obtain ⟨k,g⟩ := h.choose_spec
    obtain ⟨t,i,j,b⟩ := a.square c k m g d e
    rw [ih ((M.along k).mp c) i (by omega) (by omega),
      ih ((M.along m).mp c) j (by omega) (by omega),← Bool.xor_assoc,
      flat.square trivial trivial trivial trivial k m i j,Bool.xor_assoc]

theorem gradient : ∃ F : X → Bool, ∀ {x y}, M.same x o → M.edge x y → F x = (f x y ^^ F y) := by
  refine ⟨potential M o f,?_⟩
  intro x y c m
  have v := (M.along m).mp c
  have l := M.bound m c
  have r := M.bound (M.symm m) v
  by_cases h : M.dist x o = M.dist y o + 1
  · exact M.decrease o f a flat c m h
  by_cases k : M.dist y o = M.dist x o + 1
  · rw [M.decrease o f a flat v (M.symm m) k,← flat.symm trivial trivial m,
      ← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  obtain ⟨t,i,j,d⟩ := a.triangle c m (by omega)
  rw [M.decrease o f a flat c i d,M.decrease o f a flat v j (by omega),
    flat.triangle trivial trivial trivial m i j,Bool.xor_assoc]

#print axioms gradient
end Space

namespace Chart
variable (P : Chart G M) (o : X) {p : Port M} {w W : Nat}
  (turns : P.Turns p w W) (pos : 0 < w)
  {f : Mask E → Mask E → Bool} {F : X → Bool}
  (grad : ∀ {x y}, M.same x o → M.edge x y → F x = (f (P.tour x) (P.tour y) ^^ F y))

private theorem same_base {x y} (a : M.same x o) (b : M.same y o) : M.same x y :=
  (Space.lower ((M.attain a).append ((M.attain b).reverse M.symm))).1

include turns pos
private theorem unique {x y} (a : M.same x o) (b : M.same y o) (e : P.tour x=P.tour y)
    (s : p.val x=p.val y) : x=y := by
  have c := same_base o a b
  obtain ⟨k,u,v⟩ := turns.only x y c e
  have zero := Int.eq_of_mul_eq_mul_left (show 3*(w:Int) ≠ 0 by omega)
    (show 3*(w:Int)*k=3*(w:Int)*0 by omega)
  exact (M.zero c).mp (by simp [v,zero])

variable {u : X} (base : M.same o u) (wrap : P.tour o=P.tour u)
  (rise : p.val u - p.val o=3*(w:Int)) (period : F o=F u)
include grad base wrap rise period

/-- Transport equality on the chosen primitive return to every lift
in the same component by following a path back to the chosen origin. -/
private theorem unit {x y} (a : M.same x o) (b : M.same y o)
    (e : P.tour x=P.tour y) (s : p.val y - p.val x=3*(w:Int)) : F x=F y := by
  generalize size : M.dist x o = n
  induction n generalizing x y with
  | zero =>
    have atBase := (M.zero a).mp size
    subst x
    have v := (Space.lower ((M.attain base).reverse M.symm)).1
    have eq := P.unique o turns pos b v (e.symm.trans wrap) (by omega)
    rw [eq]; exact period
  | succ n ih =>
    obtain ⟨i,m,d⟩ := M.closer a fun h => by have := (M.zero a).mpr h; omega
    obtain ⟨j,k,g⟩ := P.lift (P.legal i) (x := y) (by rw [← e]; exact P.send m)
    have l := (M.along m).mp a
    have r := (M.along k).mp b
    obtain ⟨t,h,_⟩ := turns.only _ _ (same_base o l r) g.symm
    have eq := align _ _ _ _ _ (by omega) (p.speed m) (p.speed k) 1 t (by omega) h
    subst t
    have v := ih l r g.symm (by omega) (by omega)
    rw [grad a m,grad b k,e,g,v]

private theorem fibre {x y} (a : M.same x o) (b : M.same y o)
    (e : P.tour x=P.tour y) : F x=F y := by
  have ray (n : Nat) : ∀ {i j}, M.same i o → M.same j o → P.tour i=P.tour j →
      p.val j-p.val i=3*(w:Int)*(n:Int) → F i=F j := by
    induction n with
    | zero =>
      intro i j s t g h
      exact congrArg F (P.unique o turns pos s t g (by omega))
    | succ n ih =>
      intro i j s t g h
      obtain ⟨k,m,v,r,_⟩ := turns.all i 1
      have c := (Space.lower (((M.attain m).reverse M.symm).append (M.attain s))).1
      have first := P.unit o turns pos grad base wrap rise period s c v (by omega)
      rw [Int.natCast_add,Int.mul_add] at h
      exact first.trans (ih c t (v.symm.trans g) (by omega))
  obtain ⟨k,d,_⟩ := turns.only x y (same_base o a b) e
  rcases Int.natAbs_eq k with h|h
  · exact ray k.natAbs a b e (by rw [← h,d])
  · rw [h,Int.mul_neg] at d
    exact (ray k.natAbs b a e.symm (by omega)).symm

private theorem descend : Exact G (P.tour o) f := by
  classical
  let R := Reach (G.Tour []) G.move (P.tour o)
  have hit (t) (h : R t) : ∃ x, M.same x o ∧ P.tour x = t := by
    obtain ⟨_,path⟩ := h
    obtain ⟨x,w,e⟩ := P.lift_walk path (x := o) rfl
    exact ⟨x,(Space.lower (w.reverse M.symm)).1,e⟩
  let rep (t) := if h : R t then (hit t h).choose else o
  have valid (t) (h : R t) : M.same (rep t) o ∧ P.tour (rep t) = t := by
    simp only [rep,dif_pos h]; exact (hit t h).choose_spec
  refine ⟨F ∘ rep,?_⟩
  intro s t h k m
  obtain ⟨a,l⟩ := valid s h
  obtain ⟨b,r⟩ := valid t (h.trans ⟨1,.single (l ▸ P.legal _) m k⟩)
  obtain ⟨y,i,g⟩ := P.lift k (x := rep s) (by rw [l]; exact m)
  have eq := P.fibre o turns pos grad base wrap rise period ((M.along i).mp a) b (g.trans r.symm)
  simp only [Function.comp_apply,grad a i,l,g,eq]

omit grad base wrap rise period in
theorem one_bit (peaks : M.Peaks) {s} (a : G.Tour [] s) : OneBit G s W := by
  obtain ⟨x,rfl⟩ := P.onto _ a
  obtain ⟨u,c,e,d,_⟩ := turns.all x 1
  rw [Int.mul_one] at d
  refine ⟨_,P.detects x turns pos,?_⟩
  intro f h
  let g i j := f (P.tour i) (P.tour j)
  have flat : Flat (fun _ => True) M.edge g := by
    constructor
    · intro i j _ _ r
      exact h.symm (P.legal _) (P.legal _) (P.send r)
    · intro i j t _ _ _ r l k
      exact h.triangle (P.legal _) (P.legal _) (P.legal _) (P.send r) (P.send l) (P.send k)
    · intro i j y t _ _ _ _ r l k m
      exact h.square (P.legal _) (P.legal _) (P.legal _) (P.legal _)
        (P.send r) (P.send l) (P.send k) (P.send m)
  obtain ⟨F,v⟩ := M.gradient x g peaks flat
  by_cases eq : F x = F u
  · exact .inl (P.descend x turns pos (f := f) v c e d eq)
  obtain ⟨B,i,j⟩ := P.mark_potential x turns pos
  right
  apply P.descend x turns pos (F := fun y => F y ^^ B y) _ c e d
  · have xor : ∀ a b r s : Bool, a ≠ b → r ≠ s → (a ^^ r) = (b ^^ s) := by decide
    exact xor _ _ _ _ eq (j u d)
  · intro y z l m
    simp only [v l m,i l m,g,Bool.xor_assoc]
    rw [Bool.xor_left_comm (F z)]

#print axioms one_bit
end Chart
end Exchange.Seam.Clock
