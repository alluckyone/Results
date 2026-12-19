import ClockCircle

namespace Exchange.Seam.Clock
variable {X E : Type} {G : Graph E} {M : Space X}

/-- Sum the marks on actual undirected tour edges, with multiplicity. -/
inductive Count (H : Graph E) (red : Mask E → Mask E → Nat) :
    Mask E → Mask E → Nat → Nat → Prop where
  | nil {x} : H.Tour [] x → Count H red x x 0 0
  | cons {x y z n j} : H.Tour [] x → H.move x y → Count H red y z n j →
      Count H red x z (n+1) (red x y + j)

theorem Count.start {red s t n j} (h : Count G red s t n j) : G.Tour [] s := by
  cases h <;> assumption

/-- One symmetric binary edge marking for the component. At every
base point the shortest closed walk of odd mark sum has length W. -/
def Threshold (H : Graph E) (s : Mask E) (W : Nat) (red : Mask E → Mask E → Nat) :=
  (∀ x y, red x y ≤ 1 ∧ red x y = red y x) ∧
    ∀ t, Reach (H.Tour []) H.move s t →
      (∃ j, Count H red t t W j ∧ j%2=1) ∧
      ∀ n j, Count H red t t n j → j%2=1 → W ≤ n

namespace Chart
variable (P : Chart G M) (p : Port M) (w : Nat) (o : X)

private def level (x : X) := p.val x / (3 * (w:Int))

noncomputable def mark (s t : Mask E) : Nat := by
  classical
  exact if ∃ x y, M.same x o ∧ M.edge x y ∧ P.tour x = s ∧ P.tour y = t ∧
      (level p w x - level p w y)%2 = 1 then 1 else 0

private theorem undirected (s t) :
    mark P p w o s t ≤ 1 ∧ mark P p w o s t = mark P p w o t s := by
  have rev (a b) : mark P p w o a b ≤ mark P p w o b a := by
    unfold mark
    split
    · next h =>
      obtain ⟨x,y,c,m,e,f,g⟩ := h
      rw [if_pos ⟨y,x,(M.along m).mp c,M.symm m,f,e,by omega⟩]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  exact ⟨by unfold mark; split <;> omega,Nat.le_antisymm (rev _ _) (rev _ _)⟩

theorem align (x y a b m : Int) (g : 3 ≤ m) (h : delta x a ≤ 1)
    (i : delta y b ≤ 1) (k l : Int) (u : y-x=m*k) (v : b-a=m*l) : l=k := by
  unfold delta at h i
  have small : (m*(l-k)).natAbs ≤ 2 := by rw [Int.mul_sub]; omega
  rw [Int.natAbs_mul] at small
  by_cases t : l=k
  · exact t
  · have := Nat.le_mul_of_pos_right m.natAbs (show 0 < (l-k).natAbs by omega); omega

variable {p w} {W : Nat} (turns : P.Turns p w W) (pos : 0 < w)
include turns pos

/-- No choice of a different lift can change the mark of an edge. -/
private theorem exact_mark {x y} (c : M.same x o) (m : M.edge x y) :
    (mark P p w o (P.tour x) (P.tour y) : Int) = (level p w x-level p w y)%2 := by
  unfold mark
  split
  · next h =>
    obtain ⟨a,b,d,n,e,f,r⟩ := h
    have common {s t} (u : M.same s o) (v : M.same t o) : M.same s t :=
      (Space.lower ((M.attain u).append ((M.attain v).reverse M.symm))).1
    obtain ⟨k,i,_⟩ := turns.only x a (common c d) e.symm
    obtain ⟨l,j,_⟩ := turns.only y b (common ((M.along m).mp c) ((M.along n).mp d)) f.symm
    have eq := align _ _ _ _ _ (by omega) (p.speed m) (p.speed n) k l i j
    subst l
    unfold level at r ⊢
    rw [show p.val a = p.val x + 3*(w:Int)*k by omega,
      show p.val b = p.val y + 3*(w:Int)*k by omega,Int.add_mul_ediv_left _ _ (by omega),
      Int.add_mul_ediv_left _ _ (by omega)] at r
    omega
  · next h =>
    have ne : (level p w x-level p w y)%2 ≠ 1 := fun e => h ⟨x,y,c,m,rfl,rfl,e⟩
    omega

private theorem project_count {x y n} (c : M.same x o) (path : M.Path x y n) :
    ∃ j, Count G (mark P p w o) (P.tour x) (P.tour y) n j ∧
      (level p w x - level p w y - j)%2 = 0 := by
  induction path with
  | nil => exact ⟨0,.nil (P.legal _),by omega⟩
  | cons _ m _ ih =>
    obtain ⟨j,h,q⟩ := ih ((M.along m).mp c)
    have := P.exact_mark o turns pos c m
    exact ⟨_,.cons (P.legal _) (P.send m) h,by omega⟩

private theorem lift_count {s t n j} (h : Count G (mark P p w o) s t n j)
    {x} (c : M.same x o) (e : P.tour x = s) :
    ∃ y, M.Path x y n ∧ P.tour y = t ∧ (level p w x - level p w y - j)%2 = 0 := by
  induction h generalizing x with
  | nil => exact ⟨x,.nil trivial,e,by omega⟩
  | cons _ m tail ih =>
    obtain ⟨y,f,g⟩ := P.lift tail.start (e.symm ▸ m)
    obtain ⟨z,k,b,u⟩ := ih ((M.along f).mp c) g
    have eq := P.exact_mark o turns pos c f
    rw [e,g] at eq
    exact ⟨z,.cons trivial f k,b,by omega⟩

theorem detects : Threshold G (P.tour o) W (mark P p w o) := by
  refine ⟨undirected P p w o,?_⟩
  rintro t ⟨n,h⟩
  obtain ⟨x,l,rfl⟩ := P.lift_walk h (x := o) rfl
  have c := (Space.lower (l.reverse M.symm)).1
  constructor
  · obtain ⟨y,g,e,d,f⟩ := turns.all x 1
    have path := M.attain g
    rw [f,Int.natAbs_one,Nat.mul_one] at path
    obtain ⟨j,k,r⟩ := P.project_count o turns pos c path
    have jump : level p w y = level p w x + 1 := by
      unfold level
      rw [show p.val y = p.val x + 3*(w:Int)*1 by omega,Int.add_mul_ediv_left _ _ (by omega)]
    exact ⟨j,e.symm ▸ k,by omega⟩
  · intro i j u odd
    obtain ⟨y,v,e,f⟩ := P.lift_count o turns pos u c rfl
    have ne : x ≠ y := by rintro rfl; omega
    obtain ⟨g,z⟩ := Space.lower v
    exact Nat.le_trans ((P.separation turns _ _ g e.symm).resolve_left ne) z

theorem mark_potential :
    ∃ F : X → Bool, (∀ {x y}, M.same x o → M.edge x y →
      F x = (decide (mark P p w o (P.tour x) (P.tour y) = 1) ^^ F y)) ∧
      ∀ u, p.val u - p.val o = 3*(w:Int) → F o ≠ F u := by
  refine ⟨fun x => decide (level p w x % 2 = 1),?_,?_⟩
  · intro x y c m
    have xor : ∀ a b : Bool, (a ^^ b) = true ↔ ¬ (a=true ↔ b=true) := by decide
    have := P.exact_mark o turns pos c m
    rw [Bool.eq_iff_iff,xor]
    simp only [decide_eq_true_eq]; omega
  · intro u h e
    have jump : level p w u = level p w o + 1 := by
      unfold level
      rw [show p.val u = p.val o + 3*(w:Int)*1 by omega,Int.add_mul_ediv_left _ _ (by omega)]
    have := Bool.eq_iff_iff.mp e
    simp only [decide_eq_true_eq] at this
    omega

#print axioms detects
#print axioms mark_potential
end Chart
end Exchange.Seam.Clock
