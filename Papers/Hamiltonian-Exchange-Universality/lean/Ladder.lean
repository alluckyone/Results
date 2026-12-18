import Segment
import Selector

namespace Exchange.Ladder
open Selector

abbrev Level := Switch × Switch

def ordered (x : Level) :=
  (x.1.2 = true → x.1.1 = true) ∧ (x.2.1 = true → x.1.2 = true) ∧
  (x.2.2 = true → x.2.1 = true)

def clauses (x y : Level) :=
  (y.1.1 = true ∨ x.1.1 = false) ∧ (y.2.2 = false ∨ x.1.1 = false) ∧
  (y.1.2 = false ∨ y.2.1 = true ∨ x.2.2 = true)

def Tower : Nat → Type
  | 0 => Unit
  | n+1 => Tower n × Level

def satisfies : (h : Nat) → Tower h → Prop
  | 0, _ => True
  | 1, (_,y) => ordered y
  | n+2, (x,y) => satisfies (n+1) x ∧ ordered y ∧ clauses x.2 y

def bit : (h : Nat) → Tower h → Tower h → Prop
  | 0 => fun _ _ => False
  | n+1 => Cart (bit n) (Cart Flip Flip)

def zeros : (h : Nat) → Tower h
  | 0 => ()
  | n+1 => (zeros n,(off,off))

/-- Parameter `n` counts the levels *below* the highest one. -/
def formula (n : Nat) (z : Tower (n+1) × Switch) :=
  satisfies (n+1) z.1 ∧ Allowed (z.1.2.2.2 = true) z.2

def phase (x : Level) := x.1.1.toNat + x.1.2.toNat + x.2.1.toNat + x.2.2.toNat

def level : Digit Level where
  trim := 0
  small := by decide
  ok := ordered
  edge := Cart Flip Flip
  num := phase
  read j := ((decide (1 ≤ j),decide (2 ≤ j)),(decide (3 ≤ j),decide (4 ≤ j)))
  encode := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    unfold ordered
    decide +revert
  decode := by
    intro j _ h
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> unfold ordered <;> decide
  step := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
    unfold ordered Flip Cart Near
    decide +revert

def selectors : Digit Switch where
  trim := 1
  small := by decide
  ok s := s ≠ forbidden
  edge := Flip
  num s := 1 + s.1.toNat + s.2.toNat
  read j := (decide (3 ≤ j),decide (2 ≤ j))
  encode := by rintro ⟨a,b⟩; decide +revert
  decode := by
    intro j l r
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  step := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    unfold Flip Cart Near
    decide +revert

def point : Segment Unit where
  ok := fun _ => True
  edge := fun _ _ => False
  len := 0
  rank := fun _ => 0
  start := ()
  stop := ()
  first := ⟨trivial,rfl⟩
  last := ⟨trivial,rfl⟩
  bound := by simp
  inj := by simp
  hits := by simp
  step := by simp [Near]

def base : (h : Nat) → Segment (Tower h)
  | 0 => point
  | n+1 => (base n).grow level

def path (h : Nat) := (base h).grow selectors

private theorem extremes (y : Level) (h : ordered y) :
    (phase y = 0 ↔ y.1.1 = false) ∧ (phase y = 4 ↔ y.2.2 = true) := by
  rcases y with ⟨⟨a,b⟩,⟨c,d⟩⟩
  unfold ordered at h
  decide +revert

private theorem ends {α : Type} (s : Segment α) (z : α × Level)
    (h : (s.grow level).ok z) :
    (z = (s.grow level).start ↔ z.2.1.1 = false) ∧
    (z = (s.grow level).stop ↔ z.2.2.2 = true) := by
  obtain ⟨a,b⟩ := extremes z.2 h.2.1
  have inv : level.read (phase z.2) = z.2 := (level.encode _ h.2.1).2.2
  constructor
  · constructor
    · intro e; rw [e]; rfl
    · intro e
      rw [a.mpr e] at inv
      exact Prod.ext (h.2.2.1 (.inl (a.mpr e))) inv.symm
  · constructor
    · intro e; rw [e]; rfl
    · intro e
      rw [b.mpr e] at inv
      exact Prod.ext (h.2.2.1 (.inr (b.mpr e))) inv.symm

private theorem bridge (x y : Level) (h : ordered y) :
    (((phase y = 0 ∨ phase y = 4) → x.1.1 = false) ∧
      (phase y = 2 → x.2.2 = true)) ↔ clauses x y := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨e,f⟩,⟨g,i⟩⟩
  unfold ordered at h
  unfold clauses
  decide +revert

theorem base_model (h : Nat) : (base h).ok = satisfies h := by
  induction h with
  | zero => rfl
  | succ n ih =>
    funext ⟨x,y⟩
    apply propext
    change ((base n).ok x ∧ ordered y ∧
      ((phase y = 0 ∨ phase y = 4) → x = (base n).start) ∧
      (phase y = 2 → x = (base n).stop)) ↔ _
    cases n with
    | zero => cases x; simp [base,point,satisfies]
    | succ n =>
      by_cases l : (base (n+1)).ok x
      · have e : (x = (base (n+1)).start ↔ x.2.1.1 = false) ∧
            (x = (base (n+1)).stop ↔ x.2.2.2 = true) := ends (base n) x l
        simp only [satisfies,← ih,l,e.1,e.2,true_and]
        exact and_congr_right (bridge x.2 y)
      · simp only [satisfies,← ih,l,false_and]

theorem model (n : Nat) : (path (n+1)).ok = formula n := by
  funext ⟨x,s⟩
  apply propext
  change ((base (n+1)).ok x ∧ selectors.ok s ∧
    ((selectors.num s = 0 ∨ selectors.num s = 4) → x = (base (n+1)).start) ∧
    (selectors.num s = 2 → x = (base (n+1)).stop)) ↔
      (satisfies (n+1) x ∧ Allowed (x.2.2.2 = true) s)
  rw [← base_model]
  apply and_congr_right
  intro h
  have e : x = (base (n+1)).stop ↔ x.2.2.2 = true := (ends (base n) x h).2
  rw [e]
  rcases s with ⟨u,v⟩
  cases u <;> cases v <;> simp [selectors,forbidden,Allowed]

theorem moves (h : Nat) : (path h).edge = Cart (bit h) Flip := by
  have p : (base h).edge = bit h := by
    induction h with
    | zero => rfl
    | succ n ih =>
      change Cart (base n).edge (Cart Flip Flip) = Cart (bit n) (Cart Flip Flip)
      rw [ih]
  change Cart (base h).edge Flip = _
  rw [p]

theorem endpoints (h : Nat) :
    (path h).start = (zeros h,off) ∧ (path h).stop = (zeros h,on) := by
  have p : (base h).start = zeros h := by
    induction h with
    | zero => rfl
    | succ n ih =>
      change ((base n).start,(off,off)) = (zeros n,(off,off))
      rw [ih]
  change ((base h).start,off) = _ ∧ ((base h).start,on) = _
  rw [p]; exact ⟨rfl,rfl⟩

theorem length (h : Nat) : (path h).len = 8*2^h-6 := by
  have e : (base h).len + 4 = 4 * 2^h := by
    induction h with
    | zero => rfl
    | succ n ih =>
      change 2*(base n).len+4+4 = _
      rw [Nat.pow_succ]; omega
  change 2*(base h).len+4-2 = _
  omega

theorem distance {β : Type} (S : β → β → Prop) (b : β) (n m : Nat) :
    Within (fun p => formula n p.1) (Cart (Cart (bit (n+1)) Flip) S)
      ((zeros (n+1),off),b) ((zeros (n+1),on),b) m ↔ 8*2^(n+1)-6 ≤ m := by
  have e := (path (n+1)).distance (S := S) b m
  rw [model,moves,(endpoints _).1,(endpoints _).2,length] at e
  exact e

#print axioms model
#print axioms moves
#print axioms endpoints
#print axioms length
#print axioms distance

end Exchange.Ladder
