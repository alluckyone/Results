import Std

namespace Exchange

variable {α β ι : Type} {P : α → Prop} {R : α → α → Prop}
  {Q : β → Prop} {S : β → β → Prop} {x y z : α} {m n : Nat}

/-- A walk with exactly `n` edges. The validity condition includes both ends. -/
inductive Walk (P : α → Prop) (R : α → α → Prop) : α → α → Nat → Prop where
  | nil {x} : P x → Walk P R x x 0
  | cons {x y z n} : P x → R x y → Walk P R y z n → Walk P R x z (n+1)

def Reach (P : α → Prop) (R : α → α → Prop) (x y : α) := ∃ n, Walk P R x y n

def Within (P : α → Prop) (R : α → α → Prop) (x y : α) (limit : Nat) :=
  ∃ n, Walk P R x y n ∧ n ≤ limit

theorem Walk.start (w : Walk P R x y n) : P x := by cases w <;> assumption

theorem Walk.finish (w : Walk P R x y n) : P y := by induction w <;> assumption

theorem Walk.single (hx : P x) (r : R x y) (hy : P y) : Walk P R x y 1 :=
  .cons hx r (.nil hy)

theorem Walk.append (u : Walk P R x y m) (v : Walk P R y z n) : Walk P R x z (m+n) := by
  induction u with
  | nil => simpa using v
  | cons h r _ ih => rw [Nat.succ_add]; exact .cons h r (ih v)

theorem Walk.reverse (w : Walk P R x y n) (sym : ∀ {a b}, R a b → R b a) :
    Walk P R y x n := by
  induction w with
  | nil h => exact .nil h
  | cons h r t ih => exact ih.append (.single t.start (sym r) h)

theorem Walk.lift (w : Walk P R x y n) (f : α → β)
    (valid : ∀ a, P a → Q (f a)) (step : ∀ {a b}, R a b → S (f a) (f b)) :
    Walk Q S (f x) (f y) n := by
  induction w with
  | nil h => exact .nil (valid _ h)
  | cons h r _ ih => exact .cons (valid _ h) (step r) ih

/-- Pay for changes of `f` and increases in `cost` out of the same move budget. -/
theorem Walk.project (w : Walk P R x y n) (f : α → β) (cost : α → Nat)
    (valid : ∀ a, P a → Q (f a))
    (step : ∀ {a b}, P a → P b → R a b →
      (f a = f b ∧ cost b ≤ cost a + 1) ∨ (S (f a) (f b) ∧ cost b ≤ cost a)) :
    ∃ j, Walk Q S (f x) (f y) j ∧ j + cost y ≤ n + cost x := by
  induction w with
  | nil h => exact ⟨0, .nil (valid _ h), Nat.le_refl _⟩
  | cons h r t ih =>
    obtain ⟨j,p,b⟩ := ih
    rcases step h t.start r with ⟨e,_⟩ | ⟨a,_⟩
    · rw [e]; exact ⟨j,p,by omega⟩
    · exact ⟨j+1,.cons (valid _ h) a p,by omega⟩

theorem Walk.exit (w : Walk P R x y n) (U : α → Prop) (hx : U x) (hy : ¬ U y) :
    ∃ a b i j, Walk P R x a i ∧ U a ∧ R a b ∧ ¬ U b ∧ Walk P R b y j ∧ i+1+j=n := by
  induction w with
  | nil => contradiction
  | @cons x y z k h r t ih =>
    by_cases h' : U y
    · obtain ⟨a,b,i,j,p,u,s,v,q,e⟩ := ih h' hy
      exact ⟨a,b,i+1,j,.cons h r p,u,s,v,q,by omega⟩
    · exact ⟨x,y,0,k,.nil h,hx,r,h',t,by omega⟩

theorem Reach.trans (u : Reach P R x y) (v : Reach P R y z) : Reach P R x z := by
  obtain ⟨_,p⟩ := u
  obtain ⟨_,q⟩ := v
  exact ⟨_,p.append q⟩

/-- Exactly one coordinate changes; equality is not a step. -/
def One (f g : ι → α) := ∃ i, f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j

theorem One.symm {f g : ι → α} (h : One f g) : One g f := by
  obtain ⟨i,d,e⟩ := h
  exact ⟨i,Ne.symm d,fun j n => (e j n).symm⟩

theorem One.or_eq {f g : ι → α} (i : ι) (h : ∀ j, j ≠ i → f j = g j) :
    f = g ∨ One f g := by
  by_cases e : f i = g i
  · left; funext j; by_cases hj : j = i
    · exact hj ▸ e
    · exact h j hj
  · exact .inr ⟨i,e,h⟩

def Near (i j : Nat) := i + 1 = j ∨ j + 1 = i

theorem Near.symm {i j : Nat} (h : Near i j) : Near j i := Or.symm h

def Cart (R : α → α → Prop) (S : β → β → Prop) (u v : α × β) :=
  (R u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ S u.2 v.2)

theorem Cart.symm (r : ∀ {a b}, R a b → R b a) (s : ∀ {a b}, S a b → S b a)
    {u v : α × β} (h : Cart R S u v) : Cart R S v u := by
  rcases h with ⟨a,e⟩ | ⟨e,b⟩
  · exact .inl ⟨r a,e.symm⟩
  · exact .inr ⟨e.symm,s b⟩

theorem Walk.fst {u v : α × β} {A : α × β → Prop} (w : Walk A (Cart R S) u v n)
    (valid : ∀ a, A a → P a.1) : Within P R u.1 v.1 n := by
  apply w.project Prod.fst (fun _ => 0) valid
  rintro a b _ _ (⟨r,_⟩ | ⟨e,_⟩)
  · exact .inr ⟨r,Nat.le_refl _⟩
  · exact .inl ⟨e,Nat.zero_le _⟩

theorem Walk.fix (w : Walk P R x y n) (b : β) {A : α × β → Prop}
    (valid : ∀ a, P a → A (a,b)) : Walk A (Cart R S) (x,b) (y,b) n :=
  w.lift (fun a => (a,b)) valid (fun r => .inl ⟨r,rfl⟩)

#print axioms Walk.project
#print axioms Walk.exit

end Exchange
