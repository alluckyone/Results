import BitScan

namespace Exchange.FixedCeiling.BitMachine

variable {I : Type} {e x y : I → Word} {A : I → Type} {c : ∀ i, A i → Word}
  {xs : ∀ i, List (A i)} {r : ∀ i, Option (A i)}

def tag {α : Type} (f : α → Word) : Option α → Word
  | none => []
  | some a => true::f a

namespace Time
theorem extend {J : Type} (g : J → I) (sur : ∀ i, ∃ j, g j = i)
    (h : Time (fun j => e (g j)) (fun j => y (g j))) : Time e y := by
  obtain ⟨p,q,a⟩ := h.poly
  refine ⟨p,_,(Small.input e).bind q,fun i l => ?_⟩
  obtain ⟨j,rfl⟩ := sur i
  exact a j l

theorem option (c : ∀ i, A i → Word) (r : ∀ i, Option (A i))
    (h : Time e (fun i => tag (c i) (r i)))
    (nil : ∀ {J : Type} (g : J → I), (∀ j, r (g j) = none) →
      Time (fun j => e (g j)) (fun j => y (g j)))
    (some : ∀ {J : Type} (g : J → I) (a : ∀ j, A (g j)), (∀ j, r (g j) = .some (a j)) →
      Time (fun j => e (g j)) (fun j => c (g j) (a j)) →
      Time (fun j => e (g j)) (fun j => y (g j))) :
    Time e y := by
  have test : Time e (fun i => truth (r i).isSome) :=
    h.nonempty.eq (fun i => by cases r i <;> rfl)
  apply test.split
  · let a := fun j : {i // (r i).isSome = true} => (r j.val).get j.property
    have ha (j) : r j.val = .some (a j) := (Option.some_get _).symm
    exact some Subtype.val a ha ((h.pull Subtype.val).tail.eq (fun j => by rw [ha]; rfl))
  · apply nil Subtype.val
    intro j
    have := j.property
    cases h : r j.val <;> simp [h] at *

theorem list (c : ∀ i, A i → Word) (xs : ∀ i, List (A i))
    (h : Time e (fun i => rows (c i) (xs i)))
    (nil : ∀ {J : Type} (g : J → I), (∀ j, xs (g j) = []) →
      Time (fun j => e (g j)) (fun j => y (g j)))
    (cons : ∀ {J : Type} (g : J → I) (a : ∀ j, A (g j)) (t : ∀ j, List (A (g j))),
      (∀ j, xs (g j) = a j :: t j) →
      Time (fun j => e (g j)) (fun j => c (g j) (a j)) →
      Time (fun j => e (g j)) (fun j => rows (c (g j)) (t j)) →
      Time (fun j => e (g j)) (fun j => y (g j))) :
    Time e y := by
  have test := h.nonempty.not.eq (y := fun i => truth (xs i).isEmpty)
    (fun i => by simp [rows.empty])
  apply test.split
  · exact nil Subtype.val (fun i => List.isEmpty_iff.mp i.property)
  · let K := {i // (xs i).isEmpty = false}
    have ne (j : K) : xs j.val ≠ [] := List.isEmpty_eq_false_iff.mp j.property
    let a (j : K) := (xs j.val).head (ne j)
    let t (j : K) := (xs j.val).tail
    have part {α : Type} (ys : List α) (h : ys ≠ []) : ys = ys.head h :: ys.tail := by
      cases ys with
      | nil => contradiction
      | cons => rfl
    have eq (j : K) : xs j.val = a j :: t j := part _ (ne j)
    have code : Time (fun j : K => e j.val) (fun j =>
        pack (c j.val (a j)) (rows (c j.val) (t j))) :=
      (h.pull Subtype.val).eq (fun j => by rw [eq]; rfl)
    exact cons Subtype.val a t eq code.fst code.snd

theorem word (h : Time e x)
    (nil : ∀ {J : Type} (g : J → I), (∀ j, x (g j) = []) →
      Time (fun j => e (g j)) (fun j => y (g j)))
    (cons : ∀ (b : Bool) {J : Type} (g : J → I) (t : J → Word),
      (∀ j, x (g j) = b :: t j) →
      Time (fun j => e (g j)) t → Time (fun j => e (g j)) (fun j => y (g j))) :
    Time e y := by
  apply h.nonempty.not.split
  · exact nil Subtype.val (fun i => List.isEmpty_iff.mp (by simpa using i.property))
  · let K := {i // (!!(x i).isEmpty) = false}
    have ne (j : K) : x j.val ≠ [] := List.isEmpty_eq_false_iff.mp (by simpa using j.property)
    have parts (j : K) : x j.val = BitMachine.lead (x j.val) :: (x j.val).tail := by
      cases eq : x j.val with
      | nil => exact absurd eq (ne j)
      | cons => rfl
    have l := h.pull (fun j : K => j.val)
    apply l.lead.split
    · exact cons true (fun j : {i : K // BitMachine.lead (x i.val) = true} => j.val.val) _
        (fun j => (parts j.val).trans
        (congrArg (· :: (x j.val.val).tail) j.property)) (l.tail.pull Subtype.val)
    · exact cons false (fun j : {i : K // BitMachine.lead (x i.val) = false} => j.val.val) _
        (fun j => (parts j.val).trans
        (congrArg (· :: (x j.val.val).tail) j.property)) (l.tail.pull Subtype.val)

theorem iterate {J : Type} {start stop : I → Word} {a d : J → Word} {bound length : I → Nat}
    (input : Time e start) (step : Time a d) (size : Small e bound) (count : Small e length)
    (runs : ∀ i, ∃ t, t ≤ length i ∧ Passes a d (bound i) (start i) (stop i) t)
    (last : ∀ i, BitMachine.lead (stop i) = false) : Time e stop := by
  have h (i) := Classical.choose_spec (runs i)
  exact input.loop step size (count.le (fun i => (h i).1)) (fun i => (h i).2) last

end Time
end Exchange.FixedCeiling.BitMachine
