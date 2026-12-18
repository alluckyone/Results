import Walk

namespace Exchange

variable {ι κ V α β : Type}

/-- Nonempty support with no cut separating two edges. Vertices not
incident with a difference edge play no role. -/
def Piece (D : V → V → Prop) :=
  (∃ u v, D u v) ∧ ∀ U : V → Prop, (∀ u v, D u v → (U u ↔ U v)) →
    ∀ a b c d, D a b → D c d → (U a ↔ U c)

def part (D : V → V → Prop) (zone : V → ι) (i : ι) (u v : V) := D u v ∧ zone u = i

/-- If all changed coordinates give disjoint connected edge differences,
then connectedness of the full difference detects a single change. -/
theorem one_piece (D : V → V → Prop) (zone : V → ι) (x y : ι → α)
    (inside : ∀ u v, D u v → zone u = zone v)
    (used : ∀ i, x i ≠ y i ↔ ∃ u v, part D zone i u v)
    (connected : ∀ i, x i ≠ y i → Piece (part D zone i)) :
    Piece D ↔ One x y := by
  constructor
  · rintro ⟨⟨a,b,h⟩,mono⟩
    refine ⟨zone a,(used _).mpr ⟨a,b,h,rfl⟩,fun j hj => ?_⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨c,d,r,e⟩ := (used j).mp ne
    have same := mono (fun u => zone u = zone a) (fun u v p => by simp only [inside u v p]) a b c d h r
    exact hj (e.symm.trans (same.mp rfl))
  · rintro ⟨i,d,rest⟩
    have eq : D = part D zone i := by
      funext u v
      apply propext
      refine ⟨fun h => ⟨h,?_⟩,And.left⟩
      apply Classical.byContradiction
      intro n
      exact (used _).mpr ⟨u,v,h,rfl⟩ (rest _ n)
    exact eq.symm ▸ connected i d

def pack (x : (ι → α) × (κ → β)) : ι ⊕ κ → α ⊕ β
  | .inl i => .inl (x.1 i)
  | .inr j => .inr (x.2 j)

theorem coordinates (x y : (ι → α) × (κ → β)) :
    One (pack x) (pack y) ↔ Cart One One x y := by
  constructor
  · rintro ⟨i,d,e⟩
    cases i with
    | inl i =>
      left
      refine ⟨⟨i,by simpa [pack] using d,fun j hj => ?_⟩,funext fun j => ?_⟩
      · exact Sum.inl.inj (e (.inl j) (by simp [hj]))
      · exact Sum.inr.inj (e (.inr j) (by simp))
    | inr i =>
      right
      refine ⟨funext fun j => ?_,⟨i,by simpa [pack] using d,fun j hj => ?_⟩⟩
      · exact Sum.inl.inj (e (.inl j) (by simp))
      · exact Sum.inr.inj (e (.inr j) (by simp [hj]))
  · rintro (⟨⟨i,d,e⟩,a⟩ | ⟨a,⟨i,d,e⟩⟩)
    · refine ⟨.inl i,by simpa [pack] using d,fun j hj => ?_⟩
      cases j <;> simp_all [pack]
    · refine ⟨.inr i,by simpa [pack] using d,fun j hj => ?_⟩
      cases j <;> simp_all [pack]

/-- The auxiliary states need not be cliques or even freely available:
projection must be legal and the chosen fixed fibre must be available. -/
theorem isometry {P : α → Prop} {R : α → α → Prop} {S : β → β → Prop}
    {A : α × β → Prop} {x y : α} {b : β} {m : Nat}
    (proj : ∀ a, A a → P a.1) (keep : ∀ a, P a → A (a,b)) :
    Within A (Cart R S) (x,b) (y,b) m ↔ Within P R x y m := by
  constructor
  · rintro ⟨_,w,h⟩
    obtain ⟨j,p,q⟩ := w.fst proj
    exact ⟨j,p,Nat.le_trans q h⟩
  · rintro ⟨n,w,h⟩
    exact ⟨n,w.fix b keep,h⟩

theorem threshold {k b : Nat} (hk : 1 ≤ k) : 1+2*b ≤ k ↔ b ≤ (k-1)/2 := by omega

theorem repeated {k b p : Nat} (h : 1+2*((k+1)/2)*b+p ≤ k) : b = 0 := by
  apply Classical.byContradiction
  intro ne
  have := Nat.mul_le_mul_left (2*((k+1)/2)) (show 1 ≤ b by omega)
  omega

/-- `p` is the number of detached cycles contributed by arbitrary pads.
The fixed endpoint choice contributes k-1 of them. -/
theorem padded (bad : α → Nat) (p : β → Nat) (R : α → α → Prop) (S : β → β → Prop)
    (k : Nat) (b : β) (dirty : 1 + p b = k) (x y : α) (m : Nat) :
    Within (fun z => 1 + 2*((k+1)/2)*bad z.1 + p z.2 ≤ k) (Cart R S) (x,b) (y,b) m ↔
      Within (fun a => bad a = 0) R x y m := by
  apply isometry
  · exact fun _ h => repeated h
  · intro a h
    simp [h,dirty]

/-- Zero-based positions in the order 0, m-1, 1, m-2, ... . -/
def slot (m i : Nat) := if 2*i < m then 2*i else 2*(m-1-i)+1

theorem layout {m i j : Nat} (hi : i < m) (hj : j < m) :
    slot m i < m ∧ (slot m i = slot m j ↔ i = j) ∧
    (i = j ∨ Near i j ∨ (i = 0 ∧ j+1 = m) ∨ (j = 0 ∧ i+1 = m) →
      slot m i ≤ slot m j+2) := by
  unfold slot Near
  split <;> split <;> omega

/-- Apply in both orientations. Groups of at most w vertices can use
intervals of w slots; deleting unused positions only shortens edges. -/
theorem bandwidth {m i j w u v : Nat} (hi : i < m) (hj : j < m) (hu : u < w)
    (locality : i = j ∨ Near i j ∨ (i = 0 ∧ j+1 = m) ∨ (j = 0 ∧ i+1 = m)) :
    slot m i*w+u < slot m j*w+v+3*w := by
  have b := Nat.mul_le_mul_right w ((layout hi hj).2.2 locality)
  rw [Nat.add_mul] at b
  omega

#print axioms one_piece
#print axioms coordinates
#print axioms isometry
#print axioms threshold
#print axioms padded
#print axioms layout
#print axioms bandwidth

end Exchange
