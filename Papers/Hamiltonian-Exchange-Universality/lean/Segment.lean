import Walk

namespace Exchange

/-- A rank isomorphism from the induced graph of legal states to
the integer interval [0,len], including both directions of adjacency. -/
structure Segment (α : Type) where
  ok : α → Prop
  edge : α → α → Prop
  len : Nat
  rank : α → Nat
  start : α
  stop : α
  first : ok start ∧ rank start = 0
  last : ok stop ∧ rank stop = len
  bound : ∀ x, ok x → rank x ≤ len
  inj : ∀ x y, ok x → ok y → rank x = rank y → x = y
  hits : ∀ i, i ≤ len → ∃ x, ok x ∧ rank x = i
  step : ∀ x y, ok x → ok y → (edge x y ↔ Near (rank x) (rank y))

/-- A level uses phases 0..4; the selector uses just 1..3 (`trim = 1`). -/
structure Digit (β : Type) where
  trim : Nat
  small : trim ≤ 1
  ok : β → Prop
  edge : β → β → Prop
  num : β → Nat
  read : Nat → β
  encode : ∀ x, ok x → trim ≤ num x ∧ num x + trim ≤ 4 ∧ read (num x) = x
  decode : ∀ j, trim ≤ j → j + trim ≤ 4 → ok (read j) ∧ num (read j) = j
  step : ∀ x y, ok x → ok y → (edge x y ↔ Near (num x) (num y))

namespace Segment

variable {α β : Type}

/- Phase 1 traverses the old path forwards; phase 3 traverses it
backwards. The other phases are single vertices. -/
private def slice (d x z : Nat) :=
  x ≤ d ∧ z ≤ 4 ∧ ((z = 0 ∨ z = 4) → x = 0) ∧ (z = 2 → x = d)

private def pos (d x z : Nat) : Nat :=
  if z = 0 then 0 else if z = 1 then x+1 else if z = 2 then d+2
  else if z = 3 then 2*d+3-x else 2*d+4

private def chart (d x z i : Nat) :=
  (z = 0 ∧ x = 0 ∧ i = 0) ∨
  (z = 1 ∧ x ≤ d ∧ i = x+1) ∨
  (z = 2 ∧ x = d ∧ i = d+2) ∨
  (z = 3 ∧ x ≤ d ∧ i+x = 2*d+3) ∨
  (z = 4 ∧ x = 0 ∧ i = 2*d+4)

private theorem position {d x z : Nat} (h : slice d x z) : chart d x z (pos d x z) := by
  unfold slice at h
  unfold pos chart
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

private theorem interval {d x z i m : Nat} (small : m ≤ 1) (a : chart d x z i) :
    m ≤ z ∧ z+m ≤ 4 ↔ m ≤ i ∧ i+m ≤ 2*d+4 := by
  unfold chart at a
  omega

set_option maxHeartbeats 1000000 in
private theorem interfaces {d x y z w i j : Nat} (a : chart d x z i) (b : chart d y w j) :
    (i = j ↔ x = y ∧ z = w) ∧
    (Near i j ↔ (Near x y ∧ z = w) ∨ (x = y ∧ Near z w)) := by
  unfold Near
  rcases a with a|a|a|a|a <;> rcases b with b|b|b|b|b <;> omega

private theorem inverse {d i : Nat} (h : i ≤ 2*d+4) :
    ∃ x z, slice d x z ∧ pos d x z = i := by
  by_cases a : i = 0
  · exact ⟨0,0,by simp [slice],by simp [pos,a]⟩
  by_cases b : i ≤ d+1
  · exact ⟨i-1,1,by simp [slice]; omega,by simp [pos]; omega⟩
  by_cases c : i = d+2
  · exact ⟨d,2,by simp [slice],by simp [pos,c]⟩
  by_cases e : i ≤ 2*d+3
  · exact ⟨2*d+3-i,3,by simp [slice]; omega,by simp [pos]; omega⟩
  exact ⟨0,4,by simp [slice],by simp [pos]; omega⟩

variable (A : Segment α) (B : Digit β)

def Legal (p : α × β) := A.ok p.1 ∧ B.ok p.2 ∧
  ((B.num p.2 = 0 ∨ B.num p.2 = 4) → p.1 = A.start) ∧
  (B.num p.2 = 2 → p.1 = A.stop)

private def index (p : α × β) := pos A.len (A.rank p.1) (B.num p.2) - B.trim

private theorem data {p : α × β} (h : A.Legal B p) :
    chart A.len (A.rank p.1) (B.num p.2) (A.index B p + B.trim) ∧
    A.index B p ≤ 2*A.len+4-2*B.trim := by
  obtain ⟨l,r,_⟩ := B.encode p.2 h.2.1
  have a := position (d := A.len) (x := A.rank p.1) (z := B.num p.2)
    ⟨A.bound _ h.1,by omega,fun e => by rw [h.2.2.1 e,A.first.2],
      fun e => by rw [h.2.2.2 e,A.last.2]⟩
  have c := (interval B.small a).mp ⟨l,r⟩
  unfold index
  rw [Nat.sub_add_cancel c.1]
  exact ⟨a,by omega⟩

private theorem cover (i : Nat) (hi : i ≤ 2*A.len+4-2*B.trim) :
    ∃ p, A.Legal B p ∧ A.index B p = i := by
  have := B.small
  obtain ⟨x,z,h,e⟩ := inverse (d := A.len) (i := i+B.trim) (by omega)
  have span := (interval B.small (position h)).mpr ⟨by omega,by omega⟩
  obtain ⟨a,ha,ea⟩ := A.hits x h.1
  obtain ⟨hb,eb⟩ := B.decode z span.1 span.2
  refine ⟨(a,B.read z),⟨ha,hb,?_,?_⟩,by simp [index,ea,eb,e]⟩
  · intro f
    apply A.inj _ _ ha A.first.1
    rw [ea,A.first.2]
    exact h.2.2.1 (by simpa [eb] using f)
  · intro f
    apply A.inj _ _ ha A.last.1
    rw [ea,A.last.2]
    exact h.2.2.2 (by simpa [eb] using f)

private theorem relation (p q : α × β) (hp : A.Legal B p) (hq : A.Legal B q) :
    (A.index B p = A.index B q → p = q) ∧
    (Cart A.edge B.edge p q ↔ Near (A.index B p) (A.index B q)) := by
  obtain ⟨eq,adj⟩ := interfaces (A.data B hp).1 (A.data B hq).1
  have low : A.rank p.1 = A.rank q.1 ↔ p.1 = q.1 :=
    ⟨A.inj _ _ hp.1 hq.1,congrArg _⟩
  have high : B.num p.2 = B.num q.2 ↔ p.2 = q.2 := by
    refine ⟨fun e => ?_,congrArg _⟩
    exact (B.encode _ hp.2.1).2.2.symm.trans
      ((congrArg B.read e).trans (B.encode _ hq.2.1).2.2)
  rw [low,high] at eq adj
  refine ⟨fun e => Prod.ext_iff.mpr (eq.mp (by rw [e])),?_⟩
  unfold Cart
  rw [A.step _ _ hp.1 hq.1,B.step _ _ hp.2.1 hq.2.1,← adj]
  unfold Near
  omega

def grow : Segment (α × β) where
  ok := A.Legal B
  edge := Cart A.edge B.edge
  len := 2*A.len+4-2*B.trim
  rank := A.index B
  start := (A.start,B.read B.trim)
  stop := (A.start,B.read (4-B.trim))
  first := by
    have := B.small
    obtain ⟨h,e⟩ := B.decode B.trim (Nat.le_refl _) (by omega)
    refine ⟨⟨A.first.1,h,fun _ => rfl,?_⟩,?_⟩
    · simp only [e]; omega
    · simp only [index,e,A.first.2]
      rcases (show B.trim = 0 ∨ B.trim = 1 by omega) with t|t <;> simp [t,pos]
  last := by
    have := B.small
    obtain ⟨h,e⟩ := B.decode (4-B.trim) (by omega) (by omega)
    refine ⟨⟨A.first.1,h,fun _ => rfl,?_⟩,?_⟩
    · simp only [e]; omega
    · simp only [index,e,A.first.2]
      rcases (show B.trim = 0 ∨ B.trim = 1 by omega) with t|t <;> simp [t,pos] <;> omega
  bound := fun _ h => (A.data B h).2
  inj := fun p q h g => (A.relation B p q h g).1
  hits := A.cover B
  step := fun p q h g => (A.relation B p q h g).2

theorem along {x : α} (h : A.ok x) {i : Nat} (e : A.rank x = i) :
    Walk A.ok A.edge A.start x i := by
  induction i generalizing x with
  | zero =>
    have := A.inj x _ h A.first.1 (e.trans A.first.2.symm)
    rw [this]; exact .nil A.first.1
  | succ i ih =>
    obtain ⟨y,g,r⟩ := A.hits i (by have := A.bound x h; omega)
    exact (ih g r).append (.single g ((A.step y x g h).mpr (.inl (by omega))) h)

variable {S : β → β → Prop}

theorem speed {x y : α × β} {i : Nat}
    (w : Walk (fun p => A.ok p.1) (Cart A.edge S) x y i) :
    A.rank y.1 ≤ A.rank x.1+i ∧ (A.rank y.1 = A.rank x.1+i → x.2 = y.2) := by
  induction w with
  | nil => simp
  | @cons x y z n h r t ih =>
    rcases r with ⟨a,e⟩ | ⟨e,_⟩
    · have b := (A.step _ _ h t.start).mp a
      unfold Near at b
      exact ⟨by omega,fun g => e.trans (ih.2 (by omega))⟩
    · rw [e]; exact ⟨by omega,fun _ => by omega⟩

theorem distance (b : β) (m : Nat) :
    Within (fun p => A.ok p.1) (Cart A.edge S) (A.start,b) (A.stop,b) m ↔ A.len ≤ m := by
  constructor
  · rintro ⟨i,w,h⟩
    have u := (A.speed w).1
    simp only [A.first.2,A.last.2] at u
    omega
  · intro h
    exact ⟨_,(A.along A.last.1 A.last.2).fix b (fun _ g => g),h⟩

/-- Every geodesic has the same vertex at every time: `inj` fixes the
first coordinate from its rank, and no block coordinate has changed. -/
theorem rigid {b : β} {x : α × β} {i j : Nat}
    (p : Walk (fun a => A.ok a.1) (Cart A.edge S) (A.start,b) x i)
    (q : Walk (fun a => A.ok a.1) (Cart A.edge S) x (A.stop,b) j)
    (e : i+j = A.len) : A.rank x.1 = i ∧ x.2 = b := by
  have f := A.speed p
  have g := (A.speed q).1
  simp only [A.first.2,A.last.2,Nat.zero_add] at f g
  exact ⟨by omega,(f.2 (by omega)).symm⟩

#print axioms grow
#print axioms distance
#print axioms rigid

end Segment
end Exchange
