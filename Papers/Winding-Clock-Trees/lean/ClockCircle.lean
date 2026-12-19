import ClockCover

namespace Exchange.Seam.Clock
variable {X E : Type} {G : Graph E} {M : Space X}

/-- The two copies of the base point occur at indices 0 and W. Distances
are in the full physical tour graph, not in a selected subgraph. -/
def Isometric (H : Graph E) (W : Nat) (f : Nat → Mask E) :=
  3 ≤ W ∧ f W = f 0 ∧
    ∀ i j, i ≤ j → j ≤ W → ∀ k, Within (H.Tour []) H.move (f i) (f j) k ↔
      min (j-i) (W-(j-i)) ≤ k

def Circle (H : Graph E) (s : Mask E) (W : Nat) :=
  ∃ f, f 0 = s ∧ Isometric H W f

private theorem segments {x y n} (w : M.Path x y n) :
    ∃ f : Nat → X, f 0 = x ∧ f n = y ∧
      ∀ i j, i ≤ j → j ≤ n → M.Path (f i) (f j) (j-i) := by
  induction w with
  | @nil x _ =>
    refine ⟨fun _ => x,rfl,rfl,?_⟩
    intro i j _ _
    rw [show j-i = 0 by omega]
    exact .nil trivial
  | @cons x y z n _ m _ ih =>
    obtain ⟨f,h,g,t⟩ := ih
    let u : Nat → X
      | 0 => x
      | k+1 => f k
    refine ⟨u,rfl,g,?_⟩
    rintro (_|i) (_|j) a b
    · exact .nil trivial
    · have v := t 0 j (by omega) (by omega)
      rw [h,Nat.sub_zero] at v
      exact .cons trivial m v
    · omega
    · rw [Nat.succ_sub_succ_eq_sub]
      exact t i j (by omega) (by omega)

namespace Chart
variable (P : Chart G M)

/-- A geodesic between closest distinct representatives projects to an
isometric cycle. The shortcut need not lift to the expected endpoint. -/
theorem circle {W : Nat} (large : 3 ≤ W)
    (sep : ∀ i j, M.same i j → P.tour i = P.tour j → i = j ∨ W ≤ M.dist i j)
    (f : Nat → X) (h : ∀ i j, i ≤ j → j ≤ W → M.Path (f i) (f j) (j-i))
    (e : P.tour (f W) = P.tour (f 0)) (ne : f 0 ≠ f W) :
    Isometric G W (P.tour ∘ f) := by
  have c := (Space.lower (h 0 W (by omega) (by omega))).1
  have d := (sep _ _ c e.symm).resolve_left ne
  refine ⟨large,e,?_⟩
  intro i j a b k
  have u := h 0 i (by omega) (by omega)
  have v := h i j a b
  have r := h j W b (by omega)
  rw [Nat.sub_zero] at u
  constructor
  · rintro ⟨n,g,l⟩
    obtain ⟨z,p,o⟩ := P.lift_walk g (x := f i) rfl
    obtain ⟨m,floor⟩ := Space.lower ((v.reverse M.symm).append p)
    rcases sep _ _ m o.symm with eq|big
    · subst z
      have := (Space.lower ((u.append p).append r)).2
      omega
    · omega
  · intro limit
    by_cases short : j-i ≤ k
    · exact ⟨_,P.project v,short⟩
    have tail := P.project r
    rw [e] at tail
    exact ⟨_,((P.project u).reverse Graph.reverse).append (tail.reverse Graph.reverse),by omega⟩

/-- All possible within-component returns, including all signs of
the winding, with simultaneous attainment of rank shift and distance. -/
structure Turns (p : Port M) (winding W : Nat) : Prop where
  only : ∀ x y, M.same x y → P.tour x = P.tour y →
    ∃ k : Int, p.val y - p.val x = 3 * (winding : Int) * k ∧ M.dist x y = W * k.natAbs
  all : ∀ x (k : Int), ∃ y, M.same x y ∧ P.tour x = P.tour y ∧
    p.val y - p.val x = 3 * (winding : Int) * k ∧ M.dist x y = W * k.natAbs

theorem separation {p w W} (turns : P.Turns p w W) (i j) (g : M.same i j)
   (v : P.tour i = P.tour j) : i = j ∨ W ≤ M.dist i j := by
  obtain ⟨k,_,cost⟩ := turns.only i j g v
  by_cases z : k = 0
  · exact .inl ((M.zero g).mp (by simp [cost,z]))
  · exact .inr (cost.symm ▸ Nat.le_mul_of_pos_right W (Int.natAbs_pos.mpr z))

theorem through {p w W} (turns : P.Turns p w W) (large : 3 ≤ W) {s} (a : G.Tour [] s) :
   Circle G s W := by
 obtain ⟨x,rfl⟩ := P.onto _ a
 obtain ⟨y,c,e,_,d⟩ := turns.all x 1
 have u := M.attain c
 simp only [Int.natAbs_one,Nat.mul_one] at d
 rw [d] at u
 obtain ⟨f,s,t,h⟩ := segments u
 refine ⟨P.tour ∘ f,congrArg P.tour s,P.circle large (P.separation turns) f h ?_ ?_⟩
 · rw [s,t,e]
 · rw [s,t]
   intro eq
   have := (M.zero c).mpr eq
   omega

theorem antipodes {p w n} (turns : P.Turns p w (2*n)) (large : 3 ≤ 2*n)
   {x y z} (u : M.Path x y n) (v : M.Path y z n) (eq : P.tour x = P.tour z) (ne : x ≠ z) :
   ∃ f, f 0 = P.tour x ∧ f n = P.tour y ∧ Isometric G (2*n) f := by
 obtain ⟨l,a,b,h⟩ := segments u
 obtain ⟨r,d,e,g⟩ := segments v
 let f (i : Nat) := if i < n then l i else r (i-n)
 have left (i) (t : i ≤ n) : f i = l i := by
   by_cases s : i < n
   · exact if_pos s
   · obtain rfl : i = n := by omega
     simp [f,d,b]
 have right (i) (t : n ≤ i) : f i = r (i-n) := if_neg (by omega)
 have first : f 0 = x := (left _ (by omega)).trans a
 have last : f (2*n) = z := by rw [right _ (by omega),show 2*n-n = n by omega,e]
 refine ⟨P.tour ∘ f,congrArg P.tour first,congrArg P.tour ((left _ (by omega)).trans b),
   P.circle large (P.separation turns) f ?_ (by rw [first,last,eq]) (by rwa [first,last])⟩
 intro i j ij jn
 by_cases s : j ≤ n
 · rw [left i (by omega),left j s]
   exact h _ _ ij s
 by_cases t : n ≤ i
 · rw [right i t,right j (by omega),show j-i = j-n-(i-n) by omega]
   exact g _ _ (by omega) (by omega)
 have lft := h i n (by omega) (by omega)
 have rgt := g 0 (j-n) (by omega) (by omega)
 rw [b] at lft
 rw [d,Nat.sub_zero] at rgt
 rw [left i (by omega),right j (by omega),show j-i = n-i+(j-n) by omega]
 exact lft.append rgt

#print axioms circle
#print axioms through
#print axioms antipodes
end Chart
end Exchange.Seam.Clock
