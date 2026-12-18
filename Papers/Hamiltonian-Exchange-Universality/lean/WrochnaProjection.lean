import WrochnaGates

namespace Exchange.Rewriting.Gates

variable {α : Type} {R : Rules α}

def payload : Letter α → Option α
  | .inl s => val s
  | .inr _ => none

def erase (x : List (Letter α)) := x.filterMap payload

private def Pinned (x : List (Letter α)) :=
  x.head? = some (dot none) ∧ x.getLast? = some (dot none) ∧ 2 ≤ x.length

private theorem pins (x : List α) : Pinned (write x) := by
  have h (l : Option α) : (row l x).getLast? = some (dot none) := by
    induction x generalizing l with
    | nil => rfl
    | cons a x ih => simp [row,List.getLast?_cons,ih]
  refine ⟨rfl,?_,by rw [length]; omega⟩
  simp [write,List.getLast?_cons,h]

theorem erase_write (x : List α) : erase (write x) = x := by
  have h (l : Option α) : erase (row l x) = x := by
    induction x generalizing l with
    | nil => rfl
    | cons a x ih => exact congrArg (a :: ·) (ih (some a))
  exact h none

private theorem unsnoc {β : Type} {p : List β} (h : p ≠ []) : ∃ q a, p = q ++ [a] := by
  cases e : p.getLast? with
  | none => exact (h (List.getLast?_eq_none_iff.mp e)).elim
  | some a =>
    obtain ⟨q,f⟩ := List.getLast?_eq_some_iff.mp e
    exact ⟨q,a,f⟩

private theorem fixed_left {a g : Letter α} (h : arc R (dot none) g) (t : arc R a g) :
    a = dot none := by
  rcases g with z|g
  · contradiction
  rcases a with (_|⟨a,i⟩)|u
  · rfl
  · cases g <;> simp [arc,dot,before,val] at h t <;> simp [← h] at t
  · contradiction

private theorem fixed_right {a g : Letter α} (h : arc R g (dot none)) (t : arc R g a) :
    a = dot none := by
  rcases g with z|g
  · contradiction
  rcases a with (_|⟨a,i⟩)|u
  · rfl
  · cases g <;> simp [arc,dot,after,val] at h t <;> simp [← h] at t
  · contradiction

/- A genuine data change can use neither a lock nor the loose gate
on the consulted side. The remaining gate also certifies the guard. -/
private theorem right_guard {g : Gate α} {a : α} {t u : Site α}
    (o : before R (some (a,false)) g) (n : before R t g) (e : after R u g)
    (ne : some a ≠ val t) :
    ∃ b c, val u = some b ∧ val t = some c ∧ (R a b c b ∨ R c b a b) := by
  cases g with
  | looseL => simp [before] at o
  | testL x b y =>
    simp only [before,Option.some.injEq,Prod.mk.injEq,and_true] at o
    obtain ⟨h,f|f⟩ := o <;> subst a
    · rcases n.2 with rfl|rfl
      · exact (ne rfl).elim
      · exact ⟨b,y,e,rfl,.inl h⟩
    · rcases n.2 with rfl|rfl
      · exact ⟨b,x,e,rfl,.inr h⟩
      · exact (ne rfl).elim
  | _ => exact (ne (o.trans n.symm)).elim

private theorem left_guard {g : Gate α} {b : α} {t u : Site α}
    (o : after R (some (b,true)) g) (n : after R t g) (e : before R u g)
    (ne : some b ≠ val t) :
    ∃ a d, val u = some a ∧ val t = some d ∧ (R a b a d ∨ R a d a b) := by
  cases g with
  | looseR => simp [after] at o
  | testR a x y =>
    simp only [after,Option.some.injEq,Prod.mk.injEq,and_true] at o
    obtain ⟨h,f|f⟩ := o <;> subst b
    · rcases n.2 with rfl|rfl
      · exact (ne rfl).elim
      · exact ⟨a,y,e,rfl,.inl h⟩
    · rcases n.2 with rfl|rfl
      · exact ⟨a,x,e,rfl,.inr h⟩
      · exact (ne rfl).elim
  | _ => exact (ne (o.trans n.symm)).elim

private theorem consult_right {p s : List (Letter α)} {a : α} {t : Site α} {g : Gate α}
    (fixed : Pinned (p ++ .inl (some (a,false)) :: .inr g :: s))
    (h : Chain (arc R) (p ++ .inl (some (a,false)) :: .inr g :: s))
    (n : before R t g) (ne : some a ≠ val t) :
    Derive R (erase (p ++ .inl (some (a,false)) :: .inr g :: s))
      (erase (p ++ .inl t :: .inr g :: s)) := by
  cases s with
  | nil =>
    have := fixed.2.1
    simp [dot,List.getLast?_append] at this
  | cons z s =>
    have e : arc R (.inr g) z :=
      Chain.at_pair (p := p ++ [.inl (some (a,false))]) (s := s) (by simpa using h)
    rcases z with u|v
    · obtain ⟨b,c,f,j,k⟩ := right_guard h.at_pair n e ne
      simp only [erase,List.filterMap_append,List.filterMap_cons,payload,
        show val (some (a,false)) = some a from rfl,f,j]
      exact k.elim (.step _ _) (fun r => (Derive.step _ _ r).symm)
    · contradiction

private theorem consult_left {p s : List (Letter α)} {b : α} {t : Site α} {g : Gate α}
    (fixed : Pinned (p ++ .inr g :: .inl (some (b,true)) :: s))
    (h : Chain (arc R) (p ++ .inr g :: .inl (some (b,true)) :: s))
    (n : after R t g) (ne : some b ≠ val t) :
    Derive R (erase (p ++ .inr g :: .inl (some (b,true)) :: s))
      (erase (p ++ .inr g :: .inl t :: s)) := by
  have pn : p ≠ [] := by
    intro e; subst p
    have := fixed.1
    simp [dot] at this
  obtain ⟨p,z,rfl⟩ := unsnoc pn
  have e : arc R z (.inr g) :=
    Chain.at_pair (p := p) (s := .inl (some (b,true)) :: s) (by simpa using h)
  rcases z with u|v
  · obtain ⟨a,d,f,j,k⟩ := left_guard h.at_pair n e ne
    simp only [List.append_assoc,List.singleton_append,erase,List.filterMap_append,
      List.filterMap_cons,payload,show val (some (b,true)) = some b from rfl,f,j]
    exact k.elim (.step _ _) (fun r => (Derive.step _ _ r).symm)
  · contradiction

private theorem interior {p s : List (Letter α)} {a b : Letter α}
    (fixed : Pinned (p ++ a :: s)) (h : Chain (arc R) (p ++ a :: s))
    (k : Chain (arc R) (p ++ b :: s)) (ne : a ≠ b) : p ≠ [] ∧ s ≠ [] := by
  constructor
  · intro e; subst p
    have eq : a = dot none := Option.some.inj fixed.1
    subst a
    cases s with
    | nil => exact absurd fixed.2.2 (by simp)
    | cons z s =>
      exact ne (fixed_left (chain_cons.mp h).1 (chain_cons.mp k).1).symm
  · intro e; subst s
    have eq : a = dot none := by simpa [List.getLast?_append] using fixed.2.1
    subst a
    have pn : p ≠ [] := by intro e; subst p; exact absurd fixed.2.2 (by simp)
    obtain ⟨q,z,rfl⟩ := unsnoc pn
    simp only [List.append_assoc,List.singleton_append] at h k
    exact ne (fixed_right h.at_pair k.at_pair).symm

private theorem project_step {x y : List (Letter α)}
    (fixed : Pinned x) (h : Chain (arc R) x) (k : Chain (arc R) y) (e : Change x y) :
    Pinned y ∧ Derive R (erase x) (erase y) := by
  obtain ⟨p,s,a,b,rfl,rfl⟩ := e
  by_cases eq : a = b
  · subst b; exact ⟨fixed,.refl _⟩
  obtain ⟨pn,sn⟩ := interior fixed h k eq
  constructor
  · cases p <;> cases s <;> first | contradiction |
      simpa [Pinned,List.getLast?_append,List.getLast?_cons] using fixed
  by_cases same : payload a = payload b
  · simp only [erase,List.filterMap_append,List.filterMap_cons,same]
    exact .refl _
  obtain ⟨p,z,rfl⟩ := unsnoc pn
  cases s with
  | nil => contradiction
  | cons w s =>
    have r := h.at_pair
    have r' := k.at_pair
    have l : arc R z a := Chain.at_pair (p := p) (s := w::s) (by simpa using h)
    have l' : arc R z b := Chain.at_pair (p := p) (s := w::s) (by simpa using k)
    rcases a with (_|⟨a,m⟩)|g
    · exact (eq (fixed_left r r').symm).elim
    · rcases b with t|u
      · cases m with
        | false =>
          rcases w with _|g
          · contradiction
          · exact consult_right fixed h r' same
        | true =>
          rcases z with _|g
          · contradiction
          · simp only [List.append_assoc,List.singleton_append] at fixed h ⊢
            exact consult_left fixed h l' same
      · cases w <;> contradiction
    · cases b <;> cases w <;> first | contradiction | exact (same rfl).elim

/-- No assumptions on the intermediate gate settings of the walk. -/
theorem project {u v : List α} (h : Reach (Chain (arc R)) Change (write u) (write v)) :
    Derive R u v := by
  have path {x y n} (w : Walk (Chain (arc R)) Change x y n) (f : Pinned x) :
      Derive R (erase x) (erase y) := by
    induction w with
    | nil => exact .refl _
    | cons a e t ih =>
      obtain ⟨g,p⟩ := project_step f a t.start e
      exact p.trans (ih g)
  obtain ⟨_,w⟩ := h
  simpa only [erase_write] using path w (pins u)

theorem guarded_words (one : Guarded R) (u v : List α) :
    Reach (Chain (arc R)) Change (write u) (write v) ↔ Derive R u v :=
  ⟨project,fun h => (lift one h).reach (valid _ _)⟩

#print axioms project
#print axioms guarded_words
end Exchange.Rewriting.Gates
