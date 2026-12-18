import WrochnaMachine

namespace Exchange.Rewriting.Tape
open FixedCeiling Machine

variable {M : Machine 0} {k : Nat}

private theorem slide (u : List (Letter M)) : Derive (rules M) (none :: u) (u ++ [none]) := by
  induction u with
  | nil => exact .refl _
  | cons a u ih =>
    exact (Derive.step [] u (.slide a)).trans (by simpa using ih.context [a] [])

private theorem collapse (u : List (Letter M)) (room : u.length ≤ k) :
    Derive (rules M) (u ++ List.replicate (k-u.length) none) (pack k (u.filterMap id)) := by
  induction u generalizing k with
  | nil => exact .refl _
  | cons a u ih =>
    rw [List.length_cons] at room
    cases a with
    | none =>
      have e := (slide u).context [] (List.replicate (k-(u.length+1)) none)
      have z : k-u.length = k-(u.length+1)+1 := by omega
      apply Derive.trans (by simpa using e)
      simpa only [z,List.replicate_succ,List.filterMap_cons,id] using
        ih (k := k) (by omega)
    | some a =>
      have e := (ih (k := k-1) (by omega)).context [some a] []
      simpa [pack,List.filterMap_cons,Nat.sub_sub,Nat.add_comm] using e

private theorem erase_pair (p s : List (Mark M)) (a b : Letter M) :
    (p.map some ++ a :: b :: s.map some).filterMap id =
      p ++ a.toList ++ b.toList ++ s := by
  cases a <;> cases b <;> simp [List.filterMap_append,List.filterMap_map,List.filterMap_cons,
    Function.comp_def]

/-- A local rule still works in packed form. Blanks can move to or
from its two positions without altering any other nonblank symbol. -/
private theorem touch {a b c d : Letter M} (p s : List (Mark M)) (e : rules M a b c d)
    (room : p.length+s.length+2 ≤ k) :
    Derive (rules M) (pack k (p ++ a.toList ++ b.toList ++ s))
      (pack k (p ++ c.toList ++ d.toList ++ s)) := by
  have x := collapse (k := k) (p.map some ++ a :: b :: s.map some) (by simp; omega)
  have y := collapse (k := k) (p.map some ++ c :: d :: s.map some) (by simp; omega)
  rw [erase_pair] at x y
  apply x.symm.trans
  refine Derive.trans ?_ y
  simp only [List.length_append,List.length_map,List.length_cons,List.append_assoc,List.cons_append]
  exact .step _ _ e

@[simp] theorem stack_length (l : List (Sym M)) : (stack (M := M) l).length = l.length+1 := by
  simp [stack,cells]

private theorem top (l : List (Sym M)) :
    ∃ s, stack (M := M) l = Sum.inl l.head? :: s ∧ s.length = l.length := by
  cases l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a l => exact ⟨stack l,rfl,stack_length _⟩

private theorem fetch (u : M.Config) (room : u.left.length+u.right.length+3 ≤ k) :
    Derive (rules M) (input k u)
      (pack k (layout (dispatch M u.pc u.left.head? u.right.head?) u.left u.right)) := by
  obtain ⟨p,hp,ep⟩ := top u.left
  obtain ⟨s,hs,es⟩ := top u.right
  have a : Derive (rules M) (input k u)
      (pack k (layout (.seen u.pc u.left.head?) u.left u.right)) := by
    simp only [input,layout,hp,List.reverse_cons]
    simpa [cell,head] using touch (k := k) p.reverse (stack u.right) (.seeL u.pc u.left.head?)
      (by simp [ep]; omega)
  apply a.trans
  simp only [layout,hs]
  simpa [cell,head] using touch (k := k) (stack u.left).reverse s
    (.seeR u.pc u.left.head? u.right.head?) (by simp [es]; omega)

private theorem patch (x : Edit (Sym M)) (l : List (Sym M)) :
    ∃ u v s, Patch x u v ∧ stack (M := M) l = (lane u).toList ++ s ∧
      stack (x.apply l) = (lane v).toList ++ s ∧ s.length ≤ l.length+1 := by
  cases x with
  | stay =>
    obtain ⟨s,e,f⟩ := top l
    exact ⟨_,_,s,.stay l.head?,e,e,by omega⟩
  | pop =>
    cases l with
    | nil => exact ⟨_,_,[],.empty,rfl,rfl,by simp⟩
    | cons a l => exact ⟨_,_,stack l,.pop a,rfl,rfl,by simp⟩
  | push a => exact ⟨_,_,stack l,.push a,rfl,rfl,by simp⟩

private theorem rev {α : Type} (a : Option α) : a.toList.reverse = a.toList := by
  cases a <;> rfl

private theorem execute {i a b j x y w} (d : M.code i a b = .step j x y w)
    (l r : List (Sym M)) (room : l.length+r.length+5 ≤ k) :
    Derive (rules M) (pack k (layout (.first i a b) l r))
      (pack k (layout (.fetch j) (x.apply l) (y.apply r))) := by
  obtain ⟨u,v,p,e,h,f,len⟩ := patch x l
  have left : Derive (rules M) (pack k (layout (.first i a b) l r))
      (pack k (layout (.second i a b) (x.apply l) r)) := by
    simp only [layout,h,f,List.reverse_append,rev]
    simpa [head] using touch (k := k) p.reverse (stack r) (.actL d e)
      (by simp; omega)
  apply left.trans
  have size : (x.apply l).length ≤ l.length+1 := by
    cases x <;> simp [Edit.apply] <;> omega
  obtain ⟨u',v',s,e',h',f',len'⟩ := patch y r
  simp only [layout,h',f']
  simpa [head] using touch (k := k) (stack (x.apply l)).reverse s (.actR d e')
    (by simp; omega)

private theorem right_clear (p : List (Mark M)) (s : List (Option (Sym M)))
    (room : p.length+s.length+1 ≤ k) :
    Derive (rules M) (pack k (p ++ Sum.inr (.finish true) :: s.map Sum.inl))
      (pack k (p ++ [Sum.inr (.finish true)])) := by
  induction s with
  | nil => exact .refl _
  | cons a s ih =>
    rw [List.length_cons] at room
    refine Derive.trans ?_ (ih (by omega))
    simpa [cell,head] using touch (k := k) p (s.map Sum.inl) (.clearR a) (by simp; omega)

private theorem left_clear (p : List (Option (Sym M))) (room : p.length+1 ≤ k) :
    Derive (rules M) (pack k ((p.map Sum.inl).reverse ++ [Sum.inr (.finish true)]))
      (goal M k) := by
  induction p with
  | nil => exact .refl _
  | cons a p ih =>
    rw [List.length_cons] at room
    refine Derive.trans ?_ (ih (by omega))
    simpa [cell,head] using touch (M := M) (k := k) (p.map Sum.inl).reverse []
      (.clearL a) (by simp; omega)

private theorem clear (l r : List (Sym M)) (room : l.length+r.length+3 ≤ k) :
    Derive (rules M) (pack k (layout (.finish true) l r)) (goal M k) := by
  exact (right_clear (stack l).reverse (cells r) (by simp [cells]; omega)).trans
    (left_clear (cells l) (by simp [cells]; omega))

/-- Two bottoms, one control and up to two spare slots for intermediate
edits suffice. The halting run has no time bound. -/
theorem complete {B : Nat} {u : M.Config} {b : Bool} (h : M.Halts B u b)
    (yes : b = true) (room : B+5 ≤ k) : Derive (rules M) (input k u) (goal M k) := by
  induction h with
  | @done u b size h =>
    apply (fetch u (by omega)).trans
    rw [Machine.step] at h
    cases d : M.code u.pc u.left.head? u.right.head? with
    | halt ans =>
      rw [d] at h
      have e : ans = true := (Sum.inl.inj h).trans yes
      rw [dispatch,d,e]
      exact clear _ _ (by omega)
    | step => rw [d] at h; contradiction
  | @more u v w b size h _ ih =>
    apply (fetch u (by omega)).trans
    rw [Machine.step] at h
    cases d : M.code u.pc u.left.head? u.right.head? with
    | halt => rw [d] at h; contradiction
    | step j x y write =>
      rw [d] at h
      cases h
      rw [dispatch,d]
      exact (execute d _ _ (by omega)).trans (ih yes)

theorem run_iff {B : Nat} {u : M.Config} {b : Bool}
    (h : M.Halts B u b) (room : B+5 ≤ k) :
    Derive (rules M) (input k u) (goal M k) ↔ b = true :=
  ⟨fun w => (accepts_iff h).mp (sound w),fun e => complete h e room⟩

#print axioms complete
#print axioms run_iff
end Exchange.Rewriting.Tape
