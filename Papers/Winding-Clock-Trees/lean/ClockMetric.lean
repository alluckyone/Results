import SeamRoutes

namespace Exchange.Seam.Clock

def hue (t : Int) : Label := ⟨(t % 3).toNat,by omega⟩
def delta (a b : Int) := (a-b).natAbs

/-- The invariant and distance refer to the lift, not to its finite image. -/
structure Space (X : Type) where
  edge : X → X → Prop
  same : X → X → Prop
  dist : X → X → Nat
  symm : ∀ {x y}, edge x y → edge y x
  ne : ∀ {x y}, edge x y → x ≠ y
  refl : ∀ x, same x x
  along : ∀ {x y z}, edge x y → (same x z ↔ same y z)
  zero : ∀ {x z}, same x z → (dist x z = 0 ↔ x = z)
  bound : ∀ {x y z}, edge x y → same x z → dist x z ≤ dist y z + 1
  closer : ∀ {x z}, same x z → x ≠ z → ∃ y, edge x y ∧ dist x z = dist y z + 1

variable {X Y : Type} {M : Space X} {N : Space Y}

namespace Space

abbrev Path (D : Space X) := Walk (fun _ => True) D.edge

theorem lower {x z n} (w : M.Path x z n) : M.same x z ∧ M.dist x z ≤ n := by
  induction w with
  | nil => exact ⟨M.refl _,Nat.le_of_eq ((M.zero (M.refl _)).mpr rfl)⟩
  | cons _ m _ ih =>
    have c := (M.along m).mpr ih.1
    exact ⟨c,Nat.le_trans (M.bound m c) (Nat.succ_le_succ ih.2)⟩

theorem attain {x z} (c : M.same x z) : M.Path x z (M.dist x z) := by
  generalize e : M.dist x z = n
  induction n generalizing x with
  | zero => rw [(M.zero c).mp e]; exact .nil trivial
  | succ n ih =>
    obtain ⟨y,m,d⟩ := M.closer c fun h => by have := (M.zero c).mpr h; omega
    exact .cons trivial m (ih ((M.along m).mp c) (by omega))

#print axioms lower
#print axioms attain
end Space

/-- A change at the port accounts for the full signed change of distance
to any target in the component. Several ports may change together. -/
structure Port (D : Space X) where
  val : X → Int
  speed : ∀ {x y}, D.edge x y → delta (val x) (val y) ≤ 1
  signed : ∀ {x y z}, D.edge x y → D.same x z → val x ≠ val y →
    D.dist x z + delta (val y) (val z) = D.dist y z + delta (val x) (val z)

namespace Port
variable (p : Port M)

theorem gap_le {x z} (c : M.same x z) : delta (p.val x) (p.val z) ≤ M.dist x z := by
  suffices ∀ {i j n}, M.Path i j n → delta (p.val i) (p.val j) ≤ n from this (M.attain c)
  intro i j n w
  induction w with
  | nil => simp [delta]
  | cons _ m _ ih =>
    have := p.speed m
    unfold delta at *
    omega

theorem toward {x y z} (e : M.edge x y) (c : M.same x z)
    (d : M.dist x z = M.dist y z + 1) (h : p.val x ≠ p.val y) :
    delta (p.val x) (p.val z) = delta (p.val y) (p.val z) + 1 := by
  have := p.signed e c h
  omega

def orient (reverse : Bool) (k : Int) : Port M where
  val x := if reverse then k - p.val x else k + p.val x
  speed := by
    intro x y m
    have := p.speed m
    unfold delta at *
    cases reverse <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  signed := by
    intro x y z m c h
    have ne : p.val x ≠ p.val y := fun e => h (by rw [e])
    have := p.signed m c ne
    unfold delta at *
    cases reverse <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

#print axioms gap_le
#print axioms orient
end Port

structure Pair (p : Port M) (q : Port N) where
  l : X
  r : Y
  agree : hue (p.val l) = hue (q.val r)

namespace Pair
variable {p : Port M} {q : Port N} {x y z : Pair p q}

theorem ext (l : x.l = y.l) (r : x.r = y.r) : x = y := by
  cases x; cases y; cases l; cases r; rfl

def edge (u v : Pair p q) :=
  Sync (M.edge u.l v.l) (N.edge u.r v.r) (u.l = v.l) (u.r = v.r)
    (hue (p.val u.l) ≠ hue (p.val v.l))

def offset (u : Pair p q) := p.val u.l - q.val u.r
def same (u v : Pair p q) := M.same u.l v.l ∧ N.same u.r v.r ∧ u.offset = v.offset
def dist (u v : Pair p q) :=
  M.dist u.l v.l + N.dist u.r v.r - delta (p.val u.l) (p.val v.l)

theorem lock (e : x.edge y) : x.offset = y.offset := by
  have s := x.agree
  have t := y.agree
  simp only [hue,Fin.ext_iff] at s t
  unfold offset
  rcases e with ⟨m,r⟩ | ⟨l,n⟩ | ⟨m,n,_⟩
  · have := p.speed m; unfold delta at this; rw [r] at s ⊢; omega
  · have := q.speed n; unfold delta at this; rw [l] at s ⊢; omega
  · have a := p.speed m
    have b := q.speed n
    unfold delta at a b
    omega

theorem along (e : x.edge y) : x.same z ↔ y.same z := by
  unfold same
  rw [lock e]
  rcases e with ⟨m,r⟩ | ⟨l,n⟩ | ⟨m,n,_⟩
  · rw [r,M.along m]
  · rw [l,N.along n]
  · rw [M.along m,N.along n]

theorem account (c : x.same z) :
    x.dist z + delta (p.val x.l) (p.val z.l) = M.dist x.l z.l + N.dist x.r z.r ∧
    delta (p.val x.l) (p.val z.l) = delta (q.val x.r) (q.val z.r) := by
  have a := p.gap_le c.1
  have b := c.2.2
  unfold offset at b
  constructor
  · unfold dist; omega
  · unfold delta; omega

theorem zero (c : x.same z) : x.dist z = 0 ↔ x = z := by
  obtain ⟨a,b⟩ := account c
  have l := p.gap_le c.1
  have r := q.gap_le c.2.1
  constructor
  · intro h
    exact ext ((M.zero c.1).mp (by omega)) ((N.zero c.2.1).mp (by omega))
  · intro h
    have u := (M.zero c.1).mpr (congrArg Pair.l h)
    have v := (N.zero c.2.1).mpr (congrArg Pair.r h)
    omega

/-- For either active child, the other child's contribution cancels
the seam correction, even when the move crosses several cuts. -/
theorem payments (e : x.edge y) (c : x.same z) :
    (M.edge x.l y.l → x.dist z + M.dist y.l z.l = y.dist z + M.dist x.l z.l) ∧
    (N.edge x.r y.r → x.dist z + N.dist y.r z.r = y.dist z + N.dist x.r z.r) := by
  obtain ⟨a,b⟩ := account c
  obtain ⟨f,g⟩ := account ((along e).mp c)
  rcases e with ⟨_,r⟩ | ⟨l,_⟩ | ⟨m,n,h⟩
  · rw [r] at a b
    exact ⟨fun _ => by omega,fun k => (N.ne k r).elim⟩
  · rw [l] at a b
    exact ⟨fun k => (M.ne k l).elim,fun _ => by omega⟩
  · have l := p.signed m c.1 fun i => h (congrArg hue i)
    have r := q.signed n c.2.1 fun i => h (x.agree.trans ((congrArg hue i).trans y.agree.symm))
    exact ⟨fun _ => by omega,fun _ => by omega⟩

theorem bound (e : x.edge y) (c : x.same z) : x.dist z ≤ y.dist z + 1 := by
  obtain ⟨u,v⟩ := payments e c
  rcases e with ⟨m,_⟩ | ⟨_,n⟩ | ⟨m,_⟩
  · have := M.bound m c.1; specialize u m; omega
  · have := N.bound n c.2.1; specialize v n; omega
  · have := M.bound m c.1; specialize u m; omega

private def Next (u v : Pair p q) :=
  ∃ w, u.edge w ∧ u.dist v = w.dist v + 1

private theorem soloL {u} (c : x.same z) (m : M.edge x.l u)
    (d : M.dist x.l z.l = M.dist u z.l + 1) (h : p.val x.l = p.val u) : Next x z := by
  let w : Pair p q := ⟨u,x.r,(congrArg hue h.symm).trans x.agree⟩
  have e : x.edge w := .inl ⟨m,rfl⟩
  have a : x.dist z + M.dist u z.l = w.dist z + M.dist x.l z.l := (payments e c).1 m
  exact ⟨w,e,by omega⟩

private theorem soloR {v} (c : x.same z) (n : N.edge x.r v)
    (d : N.dist x.r z.r = N.dist v z.r + 1) (h : q.val x.r = q.val v) : Next x z := by
  let w : Pair p q := ⟨x.l,v,x.agree.trans (congrArg hue h)⟩
  have e : x.edge w := .inr (.inl ⟨rfl,n⟩)
  have a : x.dist z + N.dist v z.r = w.dist z + N.dist x.r z.r := (payments e c).2 n
  exact ⟨w,e,by omega⟩

private theorem together {u v} (c : x.same z) (m : M.edge x.l u) (n : N.edge x.r v)
    (d : M.dist x.l z.l = M.dist u z.l + 1) (f : N.dist x.r z.r = N.dist v z.r + 1)
    (l : p.val x.l ≠ p.val u) (r : q.val x.r ≠ q.val v) : Next x z := by
  have i := p.toward m c.1 d l
  have j := q.toward n c.2.1 f r
  have a := p.speed m
  have b := q.speed n
  have o := c.2.2
  unfold offset at o
  unfold delta at i j a b
  have eq : p.val u - p.val x.l = q.val v - q.val x.r := by omega
  have ok : hue (p.val u) = hue (q.val v) := by
    have := x.agree
    simp only [Fin.ext_iff,hue] at this ⊢
    omega
  let w : Pair p q := ⟨u,v,ok⟩
  have e : x.edge w := .inr (.inr ⟨m,n,show hue (p.val x.l) ≠ hue (p.val u) by
    simp only [Ne,Fin.ext_iff,hue]; omega⟩)
  have g : x.dist z + M.dist u z.l = w.dist z + M.dist x.l z.l := (payments e c).1 m
  exact ⟨w,e,by omega⟩

theorem closer (c : x.same z) (ne : x ≠ z) : ∃ y, x.edge y ∧ x.dist z = y.dist z + 1 := by
  by_cases eq : x.l = z.l
  · obtain ⟨v,n,f⟩ := N.closer c.2.1 fun h => ne (ext eq h)
    apply soloR c n f
    apply Classical.byContradiction
    intro h
    have := q.toward n c.2.1 f h
    have o := c.2.2
    unfold offset at o
    rw [eq] at o
    unfold delta at this
    omega
  obtain ⟨u,m,d⟩ := M.closer c.1 eq
  by_cases l : p.val x.l = p.val u
  · exact soloL c m d l
  have ne' : x.r ≠ z.r := by
    intro h
    have := p.toward m c.1 d l
    have o := c.2.2
    unfold offset at o
    rw [h] at o
    unfold delta at this
    omega
  obtain ⟨v,n,f⟩ := N.closer c.2.1 ne'
  by_cases r : q.val x.r = q.val v
  · exact soloR c n f r
  exact together c m n d f l r

def space (p : Port M) (q : Port N) : Space (Pair p q) where
  edge := edge
  same := same
  dist := dist
  symm := by
    rintro i j (⟨m,r⟩ | ⟨l,n⟩ | ⟨m,n,h⟩)
    · exact .inl ⟨M.symm m,r.symm⟩
    · exact .inr (.inl ⟨l.symm,N.symm n⟩)
    · exact .inr (.inr ⟨M.symm m,N.symm n,Ne.symm h⟩)
  ne := by
    rintro i j e rfl
    rcases e with ⟨m,_⟩ | ⟨_,n⟩ | ⟨m,_⟩
    · exact M.ne m rfl
    · exact N.ne n rfl
    · exact M.ne m rfl
  refl _ := ⟨M.refl _,N.refl _,rfl⟩
  along := along
  zero := zero
  bound := bound
  closer := closer

def left (p : Port M) (q : Port N) (a : Port M) : Port (space p q) where
  val i := a.val i.l
  speed := by
    rintro i j (⟨m,_⟩ | ⟨e,_⟩ | ⟨m,_⟩)
    · exact a.speed m
    · simp [e,delta]
    · exact a.speed m
  signed := by
    intro i j k e c h
    have m : M.edge i.l j.l := by
      rcases e with ⟨m,_⟩ | ⟨l,_⟩ | ⟨m,_⟩
      · exact m
      · exact (h (congrArg a.val l)).elim
      · exact m
    have u := (payments e c).1 m
    have v := a.signed m c.1 h
    change i.dist k + _ = j.dist k + _
    omega

def right (p : Port M) (q : Port N) (b : Port N) : Port (space p q) where
  val i := b.val i.r
  speed := by
    rintro i j (⟨_,e⟩ | ⟨_,n⟩ | ⟨_,n,_⟩)
    · simp [e,delta]
    · exact b.speed n
    · exact b.speed n
  signed := by
    intro i j k e c h
    have n : N.edge i.r j.r := by
      rcases e with ⟨_,r⟩ | ⟨_,n⟩ | ⟨_,n,_⟩
      · exact (h (congrArg b.val r)).elim
      · exact n
      · exact n
    have u := (payments e c).2 n
    have v := b.signed n c.2.1 h
    change i.dist k + _ = j.dist k + _
    omega

#print axioms lock
#print axioms payments
#print axioms space
#print axioms left
#print axioms right
end Pair
end Exchange.Seam.Clock
