import ClockRotor

namespace Exchange.Seam.Clock
variable {X Y : Type} {M : Space X} {N : Space Y}

/-- Equal levels bound a downhill triangle. Two distinct descents
from one point complete a downhill square. -/
structure Peaks (R : X → X → Prop) (d : X → X → Nat)
    (C : X → X → Prop := fun _ _ => True) : Prop where
  triangle : ∀ {x y z}, C x z → R x y → d x z = d y z →
    ∃ t, R x t ∧ R y t ∧ d x z = d t z + 1
  square : ∀ {x y u z}, C x z → R x y → R x u → d x z = d y z + 1 →
    d x z = d u z + 1 → y ≠ u → ∃ t, R y t ∧ R u t ∧ d x z = d t z + 2

abbrev Space.Peaks (D : Space X) := Clock.Peaks D.edge D.dist D.same

private theorem cart {R : X → X → Prop} {S : Y → Y → Prop}
    {d : X → X → Nat} {f : Y → Y → Nat} (a : Peaks R d) (b : Peaks S f) :
    Peaks (Cart R S) (fun x y => d x.1 y.1 + f x.2 y.2) where
  triangle := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ _ e h
    simp only [Cart] at e h ⊢
    rcases e with ⟨m,rfl⟩|⟨rfl,m⟩
    · obtain ⟨w,u,v,g⟩ := a.triangle (z := z) trivial m (by omega)
      exact ⟨(w,i),.inl ⟨u,rfl⟩,.inl ⟨v,rfl⟩,by simp only; omega⟩
    · obtain ⟨w,u,v,g⟩ := b.triangle (z := k) trivial m (by omega)
      exact ⟨(x,w),.inr ⟨rfl,u⟩,.inr ⟨rfl,v⟩,by simp only; omega⟩
  square := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨u,l⟩ ⟨z,k⟩ _ e g h t ne
    simp only [Cart] at e g h t ⊢
    rcases e with ⟨m,rfl⟩|⟨rfl,m⟩ <;> rcases g with ⟨n,rfl⟩|⟨rfl,n⟩
    · obtain ⟨w,p,q,r⟩ := a.square (z := z) trivial m n (by omega) (by omega)
        (fun e => ne (by rw [e]))
      exact ⟨(w,i),.inl ⟨p,rfl⟩,.inl ⟨q,rfl⟩,by simp only; omega⟩
    · exact ⟨(y,l),.inr ⟨rfl,n⟩,.inl ⟨m,rfl⟩,by simp only; omega⟩
    · exact ⟨(u,j),.inl ⟨n,rfl⟩,.inr ⟨rfl,m⟩,by simp only; omega⟩
    · obtain ⟨w,p,q,r⟩ := b.square (z := k) trivial m n (by omega) (by omega)
        (fun e => ne (by rw [e]))
      exact ⟨(x,w),.inr ⟨rfl,p⟩,.inr ⟨rfl,q⟩,by simp only; omega⟩

private theorem cables (b : Box) : Peaks b.edge b.dist := by
  induction b with
  | point => exact ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩
  | four =>
    constructor
    · intro x y z _ h e
      simp only [Box.edge,Box.dist] at h e ⊢
      have a : x ≠ z := by intro g; rw [g,if_pos rfl,if_neg (fun i => h (g.trans i.symm))] at e; omega
      rw [if_neg a] at e
      have b : y ≠ z := by intro g; rw [if_pos g] at e; omega
      exact ⟨z,a,b,by rw [if_neg a,if_pos rfl]⟩
    · intro x y u z _ _ _ e f ne
      simp only [Box.dist] at e f
      have a : y=z := by split at e <;> split at e <;> first | assumption | omega
      have b : u=z := by split at f <;> split at f <;> first | assumption | omega
      exact (ne (a.trans b.symm)).elim
  | prod a b l r => exact cart l r

theorem line_peaks (b : Box) : (line b).Peaks := by
  have points : Peaks near delta := by
    constructor
    · intro x y z _ e h
      unfold near at e; unfold delta at h; omega
    · intro x y u z _ e f h t ne
      unfold near at e f; unfold delta at h t; omega
  exact cart points (cables b)

/-- Fixing the next integer value determines a port-changing step. -/
def Port.Rigid (p : Port M) :=
  ∀ {x y u}, M.edge x y → M.edge x u → p.val x ≠ p.val y → p.val y = p.val u → y = u

theorem dial_rigid {b r s} : (dial b r s).Rigid := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨u,k⟩ e f h a
  simp only [line,Cart,near,dial] at e f h a
  rcases e with ⟨m,rfl⟩|⟨rfl,_⟩
  · rcases f with ⟨n,rfl⟩|⟨rfl,_⟩
    · have := s x y
      have := s y x
      have := s x u
      have := s u x
      exact Prod.ext (by simp only; omega) rfl
    · exact (h a.symm).elim
  · exact (h rfl).elim

#print axioms line_peaks
#print axioms dial_rigid

namespace Pair
variable {p : Port M} {q : Port N} {x y u z : Pair p q}

def swap (i : Pair p q) : Pair q p := ⟨i.r,i.l,i.agree.symm⟩

private theorem flip (m : x.edge y) : x.swap.edge y.swap := by
  rcases m with ⟨e,h⟩|⟨h,e⟩|⟨e,f,h⟩
  · exact .inr (.inl ⟨h,e⟩)
  · exact .inl ⟨e,h⟩
  · exact .inr (.inr ⟨f,e,by simp only [swap,← x.agree,← y.agree]; exact h⟩)

private theorem mirror (c : x.same z) : x.swap.same z.swap := by
  refine ⟨c.2.1,c.1,?_⟩
  have := c.2.2
  simp only [offset,swap] at this ⊢
  omega

private theorem reflected (c : x.same z) : x.swap.dist z.swap = x.dist z := by
  simp only [dist,swap,(account c).2,Nat.add_comm]

private theorem held (m : x.edge y) (h : x.r=y.r) : p.val x.l = p.val y.l := by
  have := lock m
  unfold offset at this; rw [h] at this; omega

private theorem determined (b : q.Rigid) (m : x.edge y) (n : x.edge u)
    (d : x.l ≠ y.l) (e : y.l = u.l) : y = u := by
  have a := lock m
  have f := lock n
  unfold offset at a f
  rw [← e] at f
  have active {v : Pair p q} (h : x.edge v) (g : x.l ≠ v.l) (k : x.r ≠ v.r) :
      N.edge x.r v.r ∧ p.val x.l ≠ p.val v.l := by
    rcases h with ⟨_,s⟩|⟨s,_⟩|⟨_,t,w⟩
    · exact (k s).elim
    · exact (g s).elim
    · exact ⟨t,fun z => w (congrArg hue z)⟩
  by_cases h : x.r = y.r
  · by_cases k : x.r = u.r
    · exact ext e (h.symm.trans k)
    · exact ((active n (by rwa [← e]) k).2 ((held m h).trans (congrArg p.val e))).elim
  obtain ⟨r,g⟩ := active m d h
  by_cases k : x.r = u.r
  · exact (g ((held n k).trans (congrArg p.val e.symm))).elim
  exact ext e (b r (active n (by rwa [← e]) k).1 (by omega) (by omega))

theorem rigid_right {a : Port N} (l : p.Rigid) (r : a.Rigid) :
    (right p q a).Rigid := by
  intro x y u m n h e
  change a.val x.r ≠ a.val y.r at h
  change a.val y.r = a.val u.r at e
  have active {v : Pair p q} (b : x.edge v) (d : a.val x.r ≠ a.val v.r) : N.edge x.r v.r := by
    rcases b with ⟨_,k⟩|⟨_,k⟩|⟨_,k,_⟩
    · exact (d (congrArg a.val k)).elim
    · exact k
    · exact k
  have g := r (active m h) (active n (by rwa [← e])) h e
  exact congrArg swap (determined l (flip m) (flip n) (fun f => h (congrArg a.val f)) g)

private theorem quiet {a b t : X} (r : p.Rigid) (m : M.edge a t) (n : M.edge b t)
    (ne : a ≠ b) (agree : p.val a = p.val b) : p.val t = p.val a := by
  apply Classical.byContradiction
  exact fun d => ne (r (M.symm m) (M.symm n) d agree)

private theorem triangle (a : M.Peaks) (r : p.Rigid) (c : x.same z)
    (e : x.edge y) (d : x.dist z=y.dist z) (m : M.edge x.l y.l) :
    ∃ t, x.edge t ∧ y.edge t ∧ x.dist z=t.dist z+1 := by
  have pay := (payments e c).1 m
  have same : M.dist x.l z.l = M.dist y.l z.l := by omega
  have eq : p.val x.l=p.val y.l := by
    apply Classical.byContradiction; intro h
    have i := p.signed m c.1 h
    have j := p.speed m
    unfold delta at i j; omega
  have right : x.r=y.r := by
    rcases e with ⟨_,h⟩|⟨h,_⟩|⟨_,_,h⟩
    · exact h
    · exact (M.ne m h).elim
    · exact (h (congrArg hue eq)).elim
  obtain ⟨w,i,j,g⟩ := a.triangle c.1 m same
  have h := quiet r i j (M.ne m) eq
  let t : Pair p q := ⟨w,x.r,(congrArg hue h).trans x.agree⟩
  have l : x.edge t := .inl ⟨i,rfl⟩
  have v : x.dist z + M.dist w z.l = t.dist z + M.dist x.l z.l := (payments l c).1 i
  exact ⟨t,l,.inl ⟨j,right.symm⟩,by omega⟩

/-- At most one of two distinct descents can cross the seam. In the
case below the descent to u is private on the left. -/
private theorem private_square (a : M.Peaks) (l : p.Rigid) (r : q.Rigid) (c : x.same z)
    (e : x.edge y) (f : x.edge u) (d : x.dist z=y.dist z+1) (g : x.dist z=u.dist z+1)
    (ne : y ≠ u) (n : M.edge x.l u.l) (stay : x.r=u.r) :
    ∃ t, y.edge t ∧ u.edge t ∧ x.dist z=t.dist z+2 := by
  have pay := (payments f c).1 n
  have up : M.dist x.l z.l = M.dist u.l z.l + 1 := by omega
  have eq := held f stay
  by_cases h : x.l = y.l
  · have b : N.edge x.r y.r := by
      rcases e with ⟨m,_⟩|⟨_,k⟩|⟨_,k,_⟩
      · exact (M.ne m h).elim
      · exact k
      · exact k
    let t : Pair p q := ⟨u.l,y.r,(congrArg hue (eq.symm.trans (congrArg p.val h))).trans y.agree⟩
    have move : M.edge y.l u.l := h ▸ n
    have k : y.edge t := .inl ⟨move,rfl⟩
    have v : y.dist z + M.dist u.l z.l = t.dist z + M.dist y.l z.l :=
      (payments k ((along e).mp c)).1 move
    rw [← h] at v
    exact ⟨t,k,.inr (.inl ⟨rfl,stay ▸ b⟩),by omega⟩
  have m : M.edge x.l y.l := by
    rcases e with ⟨m,_⟩|⟨k,_⟩|⟨m,_,_⟩
    · exact m
    · exact (h k).elim
    · exact m
  have diff : y.l ≠ u.l := fun k => ne (determined r e f h k)
  have bill := (payments e c).1 m
  have down : M.dist x.l z.l=M.dist y.l z.l+1 := by omega
  obtain ⟨w,i,j,b⟩ := a.square c.1 m n down up diff
  have obs : p.val w = p.val y.l := by
    by_cases change : p.val x.l = p.val y.l
    · exact quiet l i j diff (change.symm.trans eq)
    by_cases s : p.val y.l = p.val w
    · exact s.symm
    have v := p.toward m c.1 down change
    have w' := p.toward i ((M.along m).mp c.1) (by omega) s
    have bound := p.speed j
    unfold delta at v w' bound
    omega
  let t : Pair p q := ⟨w,y.r,(congrArg hue obs).trans y.agree⟩
  have k : y.edge t := .inl ⟨i,rfl⟩
  have v : y.dist z + M.dist w z.l = t.dist z + M.dist y.l z.l :=
    (payments k ((along e).mp c)).1 i
  refine ⟨t,k,?_,by omega⟩
  rcases e with ⟨_,g'⟩|⟨g',_⟩|⟨_,g',ch⟩
  · exact .inl ⟨j,stay.symm.trans g'⟩
  · exact (h g').elim
  · exact .inr (.inr ⟨j,stay ▸ g',by change hue (p.val u.l) ≠ hue (p.val w); rwa [← eq,obs]⟩)

private theorem square (a : M.Peaks) (b : N.Peaks) (l : p.Rigid) (r : q.Rigid)
    (c : x.same z) (e : x.edge y) (f : x.edge u)
    (d : x.dist z=y.dist z+1) (g : x.dist z=u.dist z+1) (ne : y ≠ u)
    (solo : x.r=u.r ∨ x.l=u.l) :
    ∃ t, y.edge t ∧ u.edge t ∧ x.dist z=t.dist z+2 := by
  rcases solo with stay|stay
  · apply private_square a l r c e f d g ne _ stay
    rcases f with ⟨m,_⟩|⟨_,n⟩|⟨m,_,_⟩
    · exact m
    · exact (N.ne n stay).elim
    · exact m
  · have n : N.edge x.r u.r := by
      rcases f with ⟨m,_⟩|⟨_,n⟩|⟨_,n,_⟩
      · exact (M.ne m stay).elim
      · exact n
      · exact n
    have v := (along e).mp c
    obtain ⟨t,i,j,k⟩ := private_square b r l (mirror c) (flip e) (flip f)
      (by rwa [reflected c,reflected v]) (by rwa [reflected c,reflected ((along f).mp c)])
      (fun h => ne (congrArg swap h)) n stay
    have h := reflected ((along i).mp (mirror v))
    change t.swap.dist z = _ at h
    exact ⟨t.swap,flip i,flip j,by rwa [h,← reflected c]⟩

theorem peaks (a : M.Peaks) (b : N.Peaks) (l : p.Rigid) (r : q.Rigid) :
    (space p q).Peaks where
  triangle := by
    intro x y z c e d
    change x.same z at c
    change x.dist z=y.dist z at d
    change x.edge y at e
    by_cases eq : x.r=y.r
    · apply triangle a l c e d
      rcases e with ⟨m,_⟩|⟨_,n⟩|⟨m,_,_⟩
      · exact m
      · exact (N.ne n eq).elim
      · exact m
    have n : N.edge x.r y.r := by
      rcases e with ⟨_,h⟩|⟨_,n⟩|⟨_,n,_⟩
      · exact (eq h).elim
      · exact n
      · exact n
    obtain ⟨t,i,j,k⟩ := triangle b r (mirror c) (flip e)
      (by rwa [reflected c,reflected ((along e).mp c)]) n
    have h := reflected ((along i).mp (mirror c))
    change t.swap.dist z = _ at h
    exact ⟨t.swap,flip i,flip j,show x.dist z=t.swap.dist z+1 by rwa [h,← reflected c]⟩
  square := by
    intro x y u z c e f d g ne
    change x.same z at c
    change x.dist z=y.dist z+1 at d
    change x.dist z=u.dist z+1 at g
    change x.edge y at e
    change x.edge u at f
    by_cases h : x.r=u.r ∨ x.l=u.l
    · exact square a b l r c e f d g ne h
    by_cases s : x.r=y.r ∨ x.l=y.l
    · obtain ⟨t,i,j,k⟩ := square a b l r c f e g d (Ne.symm ne) s
      exact ⟨t,j,i,k⟩
    have force {v : Pair p q} (m : x.edge v) (f' : x.dist z=v.dist z+1)
        (t : ¬ (x.r=v.r ∨ x.l=v.l)) :
        M.edge x.l v.l ∧ p.val x.l ≠ p.val v.l ∧
        delta (p.val x.l) (p.val z.l) = delta (p.val v.l) (p.val z.l) + 1 := by
      have pay := payments m c
      rcases m with ⟨_,k⟩|⟨k,_⟩|⟨i,_,k⟩
      · exact (t (.inl k)).elim
      · exact (t (.inr k)).elim
      · have change : p.val x.l ≠ p.val v.l := fun eq => k (congrArg hue eq)
        have := pay.1 i
        exact ⟨i,change,p.toward i c.1 (by omega) change⟩
    obtain ⟨i,delta1,u1⟩ := force e d s
    obtain ⟨j,_,u2⟩ := force f g h
    have v := p.speed i
    have w := p.speed j
    unfold delta at u1 u2 v w
    exact (ne (determined r e f (M.ne i) (l i j delta1 (by omega)))).elim

#print axioms rigid_right
#print axioms peaks

end Pair
end Exchange.Seam.Clock
