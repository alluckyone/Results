import Walk

namespace Exchange.Selector

abbrev Switch := Bool × Bool
abbrev off : Switch := (false,false)
abbrev gate : Switch := (false,true)
abbrev forbidden : Switch := (true,false)
abbrev on : Switch := (true,true)
abbrev Flip : Switch → Switch → Prop := Cart Ne Ne

def Allowed (ready : Prop) (s : Switch) :=
  (s.1 = true → s.2 = true) ∧ (s.1 = false → s.2 = true → ready)

variable {α : Type} {P : α → Prop} {R : α → α → Prop}
  {A : α × Switch → Prop} {x t : α} {y : α × Switch} {m n : Nat}

def Guard (P : α → Prop) (t : α) (z : α × Switch) :=
  P z.1 ∧ Allowed (z.1 = t) z.2

theorem flip_symm {s t : Switch} : Flip s t → Flip t s := Cart.symm Ne.symm Ne.symm

/-- First exit, also for walks allowed to pay for violating a clause. -/
theorem leave (w : Walk A (Cart R Flip) (x,off) y n) (hy : y.2 ≠ off) :
    ∃ z s i j, (s = gate ∨ s = forbidden) ∧
      Walk A (Cart R Flip) (x,off) (z,off) i ∧ Walk A (Cart R Flip) (z,s) y j ∧ i+1+j = n := by
  obtain ⟨⟨a,u⟩,⟨b,v⟩,i,j,p,ha,r,hb,q,e⟩ := w.exit (fun z => z.2 = off) rfl hy
  change u = off at ha
  change v ≠ off at hb
  subst u
  rcases r with ⟨_,h⟩ | ⟨h,d⟩
  · exact False.elim (hb h.symm)
  change a = b at h
  subst b
  refine ⟨a,v,i,j,?_,p,q,e⟩
  rcases v with ⟨u,v⟩
  cases u <;> cases v <;> simp_all [Flip,Cart,off,gate,forbidden]

theorem crossing (w : Walk (Guard P t) (Cart R Flip) (x,off) y n) (hy : y.2 ≠ off) :
    ∃ i j, Walk P R x t i ∧ Walk (Guard P t) (Cart R Flip) (t,gate) y j ∧ i+1+j ≤ n := by
  obtain ⟨z,s,a,b,c,p,q,e⟩ := leave w hy
  have ok := q.start.2
  rcases c with rfl | rfl
  · have eq : z = t := ok.2 rfl rfl
    subst z
    obtain ⟨i,u,h⟩ := p.fst (P := P) (fun _ ha => ha.1)
    exact ⟨i,b,u,q,by omega⟩
  · exact Bool.noConfusion (ok.1 rfl)

theorem enter (w : Walk P R x t n) :
    Walk (Guard P t) (Cart R Flip) (x,off) (t,gate) (n+1) := by
  have valid (z : α) (h : P z) : Guard P t (z,off) := ⟨h,by simp [Allowed,off]⟩
  exact (w.fix off valid).append (.single (valid _ w.finish)
    (.inr ⟨rfl,by simp [Flip,Cart,off,gate]⟩) ⟨w.finish,by simp [Allowed,gate]⟩)

theorem nearest :
    (∃ y, y.2.2 = true ∧ Within (Guard P t) (Cart R Flip) (x,off) y m) ↔
      ∃ d, Walk P R x t d ∧ d+1 ≤ m := by
  constructor
  · rintro ⟨y,v,n,w,h⟩
    have ne : y.2 ≠ off := fun e => by simp [e,off] at v
    obtain ⟨i,_,p,_,b⟩ := crossing w ne
    exact ⟨i,p,by omega⟩
  · rintro ⟨d,p,h⟩
    exact ⟨(t,gate),rfl,d+1,enter p,h⟩

theorem roundTrip (sym : ∀ {a b}, R a b → R b a) :
    Within (Guard P t) (Cart R Flip) (x,off) (x,on) m ↔
      ∃ d, Walk P R x t d ∧ 2*d+2 ≤ m := by
  constructor
  · rintro ⟨n,w,h⟩
    obtain ⟨i,j,p,q,b⟩ := crossing w (by simp [on,off])
    obtain ⟨k,r,c⟩ := q.project Prod.fst (fun z => if z.2 = on then 1 else 0)
      (Q := P) (S := R) (fun _ ha => ha.1) (by
        rintro a b _ _ (⟨d,e⟩ | ⟨e,_⟩)
        · right; exact ⟨d,by simp [e]⟩
        · left; exact ⟨e,by simp only; split <;> omega⟩)
    simp [gate,on] at c
    by_cases small : i ≤ k
    · exact ⟨i,p,by omega⟩
    · exact ⟨k,r.reverse sym,by omega⟩
  · rintro ⟨d,p,h⟩
    have valid (z : α) (hz : P z) : Guard P t (z,on) := ⟨hz,by simp [Allowed,on]⟩
    have back : Walk (Guard P t) (Cart R Flip) (t,gate) (x,on) (d+1) :=
      .cons (y := (t,on)) (enter p).finish (.inr ⟨rfl,by simp [Flip,Cart,gate,on]⟩)
        ((p.reverse sym).fix on valid)
    exact ⟨_,(enter p).append back,by omega⟩

#print axioms leave
#print axioms nearest
#print axioms roundTrip

end Exchange.Selector
