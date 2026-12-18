import Guards
import Ladder
import Peak

namespace Exchange
open Selector

theorem Walk.zero {α : Type} {P : α → Prop} {R : α → α → Prop} {a b : α}
    (w : Walk P R a b 0) : a = b := by cases w; rfl

theorem Walk.one {α : Type} {P : α → Prop} {R : α → α → Prop} {a b : α}
    (w : Walk P R a b 1) : R a b := by
  cases w with
  | cons _ r t => exact t.zero ▸ r

/-- Both selectors have to change. Allowing 10 over the starting
assignment suffices, independently of the other permitted states. -/
theorem two {α : Type} {A : α × Switch → Prop} (R : α → α → Prop) {x : α}
    (a : A (x,off)) (b : A (x,forbidden)) (c : A (x,on)) (m : Nat) :
    Within A (Cart R Flip) (x,off) (x,on) m ↔ 2 ≤ m := by
  constructor
  · rintro ⟨n,w,h⟩
    obtain ⟨z,s,i,j,e,_,q,k⟩ := leave w (by simp [on,off])
    cases j with
    | zero =>
      have eq : s = on := congrArg Prod.snd q.zero
      rcases e with rfl|rfl <;> simp [gate,forbidden,on] at eq
    | succ => omega
  · intro h
    exact ⟨2,.cons (y := (x,forbidden)) a (.inr ⟨rfl,by simp [Flip,Cart,off,forbidden]⟩)
      (.single b (.inr ⟨rfl,by simp [Flip,Cart,on,forbidden]⟩) c),h⟩

/-- At most one of the two selector clauses can fail. Keep every
other ladder clause true even on the short route. -/
theorem Ladder.shortcut (h m : Nat) :
    Within (fun z => Ladder.satisfies h z.1) (Cart (Ladder.bit h) Flip)
      (Ladder.zeros h,off) (Ladder.zeros h,on) m ↔ 2 ≤ m := by
  have start : Ladder.satisfies h (Ladder.zeros h) := by
    have ok := (Ladder.path h).first.1
    rw [(Ladder.endpoints h).1] at ok
    rw [← Ladder.base_model]
    exact ok.1
  exact two _ start start start _

namespace Words

variable {n : Nat} {σ β : Type} [DecidableEq σ] {P : (Fin n → σ) → Prop} {s t : Fin n → σ}

abbrev Guarded (P : (Fin n → σ) → Prop) (t : Fin n → σ) := Guard (Flagged P t) (target t)

theorem endpoint (t : Fin n → σ) (h : P s) (v : Switch) (e : v = off ∨ v = on) :
    Guarded P t (initial s,v) := by
  refine ⟨⟨singleton h,by simp [initial,Sequential],by simp [initial]⟩,?_⟩
  rcases e with rfl|rfl <;> simp [off,on,Allowed]

/-- A one-step path to *any* solution with v=1 would have to perform
the 00 to 01 move with all flags still off. -/
theorem unrestricted_nearest (hn : 0 < n) (h : P s) (t : Fin n → σ) (m : Nat) :
    (∃ y, Guarded P t y ∧ y.2.2 = true ∧ Within (fun _ => True) Moves (initial s,off) y m) ↔
    2 ≤ m := by
  constructor
  · rintro ⟨y,g,v,k,w,b⟩
    obtain ⟨z,a,i,j,e,p,q,l⟩ := leave w (by intro d; simp [d,off] at v)
    by_cases long : 2 ≤ m
    · exact long
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    have eq : initial s = z := congrArg Prod.fst p.zero
    rw [← q.zero,← eq] at g
    rcases e with rfl|rfl
    · have r : initial s = target t := g.2.2 rfl rfl
      have f := congrArg (fun u : Base n σ => u.2 ⟨0,hn⟩) r
      exact Bool.noConfusion f
    · exact Bool.noConfusion (g.2.1 rfl)
  · intro b
    exact ⟨(initial s,on),endpoint t h _ (.inr rfl),rfl,
      (two (A := fun _ => True) _ trivial trivial trivial m).mpr b⟩

variable (bad : Base n σ × Switch → Nat) (zero : ∀ z, bad z = 0 ↔ Guarded P t z)

include zero in
theorem fixed_ceiling (pads : β → Nat) (S : β → β → Prop) (k : Nat)
    (b : β) (dirty : 1 + pads b = k) (m : Nat) :
    Within (fun z => 1 + 2*((k+1)/2)*bad z.1 + pads z.2 ≤ k) (Cart Moves S)
        ((initial s,off),b) ((initial s,on),b) m ↔
      ∃ d, Walk P One s t d ∧ 4*d+2*n+2 ≤ m := by
  rw [padded bad pads Moves S k b dirty]
  simpa only [zero,Guarded] using (prescribed (P := P) (s := s) (t := t) m)

include zero in
theorem fixed_gap (r : Nat) (h : P s) (single : bad (initial s,forbidden) = 1) :
    let peak := Feasible (fun z => 1+2*r*bad z) Moves (initial s,off) (initial s,on)
    (Reach P One s t → Minimum peak 1) ∧ (¬Reach P One s t → Minimum peak (1+2*r)) := by
  have path : Reach (Guarded P t) Moves (initial s,off) (initial s,on) ↔ Reach P One s t := by
    constructor
    · rintro ⟨d,w⟩
      obtain ⟨i,p,_⟩ := (prescribed d).mp ⟨d,w,Nat.le_refl _⟩
      exact ⟨i,p⟩
    · rintro ⟨i,w⟩
      obtain ⟨j,p,_⟩ := (prescribed (4*i+2*n+2)).mpr ⟨i,w,Nat.le_refl _⟩
      exact ⟨j,p⟩
  constructor
  · intro e
    obtain ⟨i,w⟩ := path.mpr e
    refine ⟨⟨i,w.lift id ?_ (fun u => u)⟩,?_⟩
    · intro a g; simp [(zero a).mpr g]
    · rintro k ⟨j,p⟩
      have b : 1+2*r*bad (initial s,off) ≤ k := p.start
      omega
  · intro e
    constructor
    · have a := (zero _).mpr (endpoint t h _ (.inl rfl))
      have c := (zero _).mpr (endpoint t h _ (.inr rfl))
      obtain ⟨i,w,_⟩ := (two (A := fun z => 1+2*r*bad z ≤ 1+2*r)
        (x := initial s) (Cart One One) (by simp [a]) (by simp [single]) (by simp [c]) 2).mpr
        (by decide)
      exact ⟨i,w⟩
    · rintro k ⟨i,w⟩
      apply Nat.le_of_not_gt
      intro smaller
      apply e
      apply path.mp
      refine ⟨i,w.lift id ?_ (fun u => u)⟩
      intro z h
      apply (zero z).mp
      by_cases b : bad z = 0
      · exact b
      have := Nat.mul_le_mul_left (2*r) (show 1 ≤ bad z by omega)
      change 1+2*r*bad z ≤ k at h
      omega

#print axioms Exchange.Ladder.shortcut
#print axioms unrestricted_nearest
#print axioms fixed_ceiling
#print axioms fixed_gap

end Words
end Exchange
