import Words
import Selector
import Product

namespace Exchange.Words
open Selector

variable {n : Nat} {σ : Type} {P : (Fin n → σ) → Prop} {s t : Fin n → σ}
abbrev Flags (n : Nat) := Fin n → Bool
abbrev Base (n : Nat) (σ : Type) := Bits (Fin n) σ × Flags n

def Sequential (g : Flags n) :=
  ∀ i j : Fin n, i.val + 1 = j.val → g j = true → g i = true

def Flagged (P : (Fin n → σ) → Prop) (t : Fin n → σ) (z : Base n σ) :=
  Valid P z.1 ∧ Sequential z.2 ∧
  ∀ i, z.2 i = true → ∀ a, z.1 (i,a) = true → a = t i

theorem earlier {g : Flags n} (h : Sequential g) (i j : Fin n)
    (le : i.val ≤ j.val) (on : g j = true) : g i = true := by
  suffices ∀ k (hk : k < n), i.val ≤ k → g ⟨k,hk⟩ = true → g i = true from
    this j.val j.isLt le on
  intro k
  induction k with
  | zero =>
    intro hk e a
    rwa [show i = ⟨0,hk⟩ from Fin.ext (show i.val = 0 by omega)]
  | succ k ih =>
    intro hk e a
    by_cases d : i.val = k+1
    · rwa [show i = ⟨k+1,hk⟩ from Fin.ext d]
    · exact ih (by omega) (by omega) (h _ ⟨k+1,hk⟩ rfl a)

private def weight (g : Flags n) := (List.ofFn g).count true

private theorem head_weight (g : Flags (n+1)) :
    weight g = weight (fun i : Fin n => g i.succ) + (if g 0 then 1 else 0) := by
  simp [weight,List.ofFn_succ,List.count_cons]

private theorem weight_step {g f : Flags n} (r : One g f) : weight f ≤ weight g + 1 := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    obtain ⟨i,d,a⟩ := r
    rw [head_weight,head_weight g]
    cases i using Fin.cases with
    | zero =>
      have eq : (fun j : Fin n => g j.succ) = fun j => f j.succ :=
        funext fun j => a _ (by simp [Fin.ext_iff])
      rw [eq]; split <;> omega
    | succ i =>
      have r : One (fun j : Fin n => g j.succ) (fun j => f j.succ) :=
        ⟨i,d,fun j e => a _ (by simp [e])⟩
      have := ih r
      rw [a 0 (by simp [Fin.ext_iff])]
      omega

private theorem weights (n : Nat) :
    weight (fun _ : Fin n => false) = 0 ∧ weight (fun _ : Fin n => true) = n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => simp only [head_weight]; simp [ih]

variable [DecidableEq σ]

def initial (s : Fin n → σ) : Base n σ := (hat s,fun _ => false)
def target (t : Fin n → σ) : Base n σ := (hat t,fun _ => true)

/-- On a valid base the two selector clauses read exactly the last flag. -/
theorem last_flag (last : Fin n) (hl : last.val + 1 = n) (z : Base n σ × Switch) :
    Guard (Flagged P t) (target t) z ↔
      Flagged P t z.1 ∧ Allowed (z.1.2 last = true) z.2 := by
  have ready (h : Flagged P t z.1) : z.1 = target t ↔ z.1.2 last = true := by
    constructor
    · intro e; rw [e]; rfl
    · intro a
      have allOn (i : Fin n) := earlier h.2.1 i last (by omega) a
      apply Prod.ext _ (funext allOn)
      funext ⟨i,b⟩
      apply Bool.eq_iff_iff.mpr
      simp only [target,hat,decide_eq_true_eq]
      refine ⟨h.2.2 _ (allOn i) b,fun e => ?_⟩
      obtain ⟨x,hx⟩ := h.1.1 i
      rw [e,← h.2.2 _ (allOn i) x hx]
      exact hx
  constructor
  · rintro ⟨h,g⟩; exact ⟨h,by rwa [← ready h]⟩
  · rintro ⟨h,g⟩; exact ⟨h,by rwa [ready h]⟩

def flags (n j : Nat) : Flags n := fun i => decide (i.val < j)

theorem set_flags (h : P t) (j : Nat) (le : j ≤ n) :
    Walk (Flagged P t) (Cart One One) (initial t) (hat t,flags n j) j := by
  have ok (k : Nat) : Flagged P t (hat t,flags n k) := by
    refine ⟨singleton h,?_,by simp [hat]⟩
    intro i l d
    simp [flags]
    omega
  induction j with
  | zero =>
    have eq : flags n 0 = fun _ => false := by funext i; simp [flags]
    simpa [initial,eq] using
      (Walk.nil (R := Cart One One) (ok 0))
  | succ j ih =>
    have change : One (flags n j) (flags n (j+1)) := by
      refine ⟨⟨j,le⟩,by simp [flags],?_⟩
      intro i d
      have : i.val ≠ j := fun e => d (Fin.ext e)
      simp only [flags,decide_eq_decide]; omega
    exact (ih (by omega)).append (.single (ok j) (.inr ⟨rfl,change⟩) (ok (j+1)))

theorem forward {k : Nat} (w : Walk P One s t k) :
    Walk (Flagged P t) (Cart One One) (initial s) (target t) (2*k+n) := by
  have ok (b : Bits (Fin n) σ) (h : Valid P b) :
      Flagged P t (b,fun _ => false) := ⟨h,by simp [Sequential],by simp⟩
  have full : flags n n = fun _ => true := by funext i; simp [flags]
  have endWalk := set_flags w.finish n (Nat.le_refl _)
  rw [full] at endWalk
  exact ((twice w).fix _ ok).append endWalk

theorem backward {k : Nat} (w : Walk (Flagged P t) (Cart One One) (initial s) (target t) k) :
    ∃ j, Walk P One s t j ∧ 2*j+n ≤ k := by
  obtain ⟨i,p,b⟩ := w.project Prod.fst (fun z => weight z.2) (Q := Valid P) (S := One)
    (fun _ h => h.1) (by
      rintro a b _ _ (⟨r,e⟩ | ⟨e,r⟩)
      · exact .inr ⟨r,by simp [e]⟩
      · exact .inl ⟨e,weight_step r⟩)
  simp only [initial,target,(weights n).1,(weights n).2] at b
  obtain ⟨j,q,c⟩ := project (s := s) (t := t) p
  exact ⟨j,q,by omega⟩

abbrev Moves : Base n σ × Switch → Base n σ × Switch → Prop := Cart (Cart One One) Flip

theorem prescribed (m : Nat) :
    Within (Guard (Flagged P t) (target t)) Moves (initial s,off) (initial s,on) m ↔
      ∃ d, Walk P One s t d ∧ 4*d+2*n+2 ≤ m := by
  rw [roundTrip (R := fun a b : Base n σ => Cart One One a b) (fun r => Cart.symm One.symm One.symm r)]
  constructor
  · rintro ⟨_,w,b⟩
    obtain ⟨d,p,c⟩ := backward w
    exact ⟨d,p,by omega⟩
  · rintro ⟨_,w,b⟩; exact ⟨_,forward w,by omega⟩

theorem any_tour (m : Nat) :
    (∃ y, y.2.2 = true ∧
      Within (Guard (Flagged P t) (target t)) Moves (initial s,off) y m) ↔
      ∃ d, Walk P One s t d ∧ 2*d+n+1 ≤ m := by
  rw [nearest]
  constructor
  · rintro ⟨_,w,b⟩
    obtain ⟨d,p,c⟩ := backward w
    exact ⟨d,p,by omega⟩
  · rintro ⟨_,w,b⟩; exact ⟨_,forward w,by omega⟩

theorem marker_ceiling (v : Bool) (b k : Nat) (hk : 2 ≤ k) :
    let c := 1+2*((k+1)/2)*b + (if v then 0 else 1)
    (c ≤ k ↔ b = 0) ∧ (c = 1 ↔ b = 0 ∧ v = true) := by
  dsimp
  have f : 1+2*((k+1)/2)*b + (if v then 0 else 1) ≤ k → b = 0 := repeated
  by_cases hb : b = 0
  · cases v <;> simp [hb] <;> omega
  · have z := mt f hb
    exact ⟨iff_of_false z hb,iff_of_false (fun h => z (by omega)) (fun h => hb h.1)⟩

#print axioms last_flag
#print axioms prescribed
#print axioms any_tour
#print axioms marker_ceiling

end Exchange.Words
