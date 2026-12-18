import WrochnaRewrite

namespace Exchange.Rewriting
open WordCNF

variable {α β : Type} {E : α → α → Prop} {x y : List α}

def Chain (E : α → α → Prop) (x : List α) :=
  ∀ i (h : i+1 < x.length), E x[i] x[i+1]

@[simp] theorem chain_one (E : α → α → Prop) (a : α) : Chain E [a] := by
  intro i h; simp at h

@[simp] theorem chain_cons {a b : α} {s : List α} :
    Chain E (a :: b :: s) ↔ E a b ∧ Chain E (b :: s) := by
  constructor
  · intro h
    exact ⟨h 0 (by simp),fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨e,h⟩ (_|i) hi
    · exact e
    · exact h i (Nat.lt_of_succ_lt_succ hi)

theorem Chain.at_pair {p s : List α} {a b : α}
    (h : Chain E (p ++ a :: b :: s)) : E a b := by
  induction p with
  | nil => exact (chain_cons.mp h).1
  | cons z p ih => exact ih fun i k => h (i+1) (Nat.succ_lt_succ k)

theorem Chain.map {F : β → β → Prop} (h : Chain E x) (f : α → β)
    (e : ∀ a b, E a b → F (f a) (f b)) : Chain F (x.map f) := by
  intro i k; rw [List.length_map] at k
  simp only [List.getElem_map]; exact e _ _ (h i k)

/-- List version of changing at most one letter. In particular this
relation survives an alphabet map that is not injective. -/
def Change (x y : List α) := ∃ p s a b, x = p ++ a :: s ∧ y = p ++ b :: s

theorem Change.length (h : Change x y) : x.length = y.length := by
  obtain ⟨p,s,a,b,rfl,rfl⟩ := h
  simp

theorem Change.map (h : Change x y) (f : α → β) : Change (x.map f) (y.map f) := by
  obtain ⟨p,s,a,b,rfl,rfl⟩ := h
  exact ⟨p.map f,s.map f,f a,f b,by simp,by simp⟩

/-- A convenient local proof language for constructing walks. An
interior replacement must pass the four incident arc tests. -/
inductive Paint (E : α → α → Prop) : List α → List α → Prop where
  | refl (u) : Paint E u u
  | put {a b c d} (p s) : E a b → E b d → E a c → E c d →
      Paint E (p ++ a :: b :: d :: s) (p ++ a :: c :: d :: s)
  | trans {u v w} : Paint E u v → Paint E v w → Paint E u w

theorem Paint.symm (h : Paint E x y) : Paint E y x := by
  induction h with
  | refl => exact .refl _
  | put p s e f g h => exact .put p s g h e f
  | trans _ _ e f => exact f.trans e

theorem Paint.context (h : Paint E x y) (p s : List α) :
    Paint E (p ++ x ++ s) (p ++ y ++ s) := by
  induction h with
  | refl => exact .refl _
  | put l r a b c d => simpa using Paint.put (p ++ l) (r ++ s) a b c d
  | trans _ _ e f => exact e.trans f

private theorem replace {p s : List α} {a b c d : α}
    (h : Chain E (p ++ a :: b :: d :: s)) (l : E a c) (r : E c d) :
    Chain E (p ++ a :: c :: d :: s) := by
  induction p with
  | nil => exact chain_cons.mpr ⟨l,chain_cons.mpr ⟨r,(chain_cons.mp (chain_cons.mp h).2).2⟩⟩
  | cons z p ih =>
    have t := ih (fun i k => h (i+1) (Nat.succ_lt_succ k))
    cases p <;> exact chain_cons.mpr ⟨(chain_cons.mp h).1,t⟩

theorem Paint.reach (h : Paint E x y) (hx : Chain E x) : Reach (Chain E) Change x y := by
  induction h with
  | refl => exact ⟨0,.nil hx⟩
  | @put a b c d p s _ _ l r =>
    exact ⟨1,.single hx ⟨p ++ [a],d::s,b,c,by simp,by simp⟩ (replace hx l r)⟩
  | trans _ _ e f =>
    obtain ⟨i,w⟩ := e hx
    exact Reach.trans ⟨i,w⟩ (f w.finish)

variable {n q : Nat} {H : Digraph q}

theorem legal_list (H : Digraph q) (x : Word n q) :
    legal H x ↔ Chain (fun a b => H a b = true) (List.ofFn x) := by
  constructor
  · intro h i k
    simp only [List.getElem_ofFn]
    exact h _ _ rfl
  · intro h i j e
    unfold WordCNF.next at e
    have g := h i.val (by simp; omega)
    simp only [List.getElem_ofFn] at g
    exact (show (⟨i.val+1,by omega⟩ : Fin (n+1)) = j from Fin.ext e) ▸ g

private theorem one_change {f g : Word n q} (h : One f g) :
    Change (List.ofFn f) (List.ofFn g) := by
  obtain ⟨i,_,same⟩ := h
  have split (x : Word n q) :
      List.ofFn x = (List.ofFn x).take i.val ++ x i :: (List.ofFn x).drop (i.val+1) := by
    have k : i.val < (List.ofFn x).length := by simp
    have e := List.take_append_drop i.val (List.ofFn x)
    rw [List.drop_eq_getElem_cons k,List.getElem_ofFn] at e
    exact e.symm
  refine ⟨_,_,_,g i,split f,?_⟩
  have l : (List.ofFn g).take i.val = (List.ofFn f).take i.val := by
    apply List.ext_getElem (by simp)
    intro j a b
    simp only [List.getElem_take,List.getElem_ofFn]
    simp only [List.length_take,List.length_ofFn] at a
    exact (same _ (Fin.ne_of_val_ne (by simp; omega))).symm
  have r : (List.ofFn g).drop (i.val+1) = (List.ofFn f).drop (i.val+1) := by
    apply List.ext_getElem (by simp)
    intro j a b
    simp only [List.getElem_drop,List.getElem_ofFn]
    exact (same _ (Fin.ne_of_val_ne (by simp; omega))).symm
  exact (split g).trans (by rw [l,r])

private theorem change_one {f g : Word n q} (h : Change (List.ofFn f) (List.ofFn g)) :
    f = g ∨ One f g := by
  obtain ⟨p,s,a,b,u,v⟩ := h
  have len := congrArg List.length u
  simp only [List.length_ofFn,List.length_append,List.length_cons] at len
  apply One.or_eq (⟨p.length,by omega⟩ : Fin (n+1))
  intro j ne
  have dif : j.val ≠ p.length := fun e => ne (Fin.ext e)
  have eq : (List.ofFn f)[j.val]? = (List.ofFn g)[j.val]? := by
    rw [u,v]
    by_cases lt : j.val < p.length
    · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
    · have le : p.length ≤ j.val := by omega
      rw [List.getElem?_append_right le,List.getElem?_append_right le,
        show j.val - p.length = (j.val - p.length - 1) + 1 by omega]
      rfl
  simpa only [List.getElem?_ofFn,dif_pos j.isLt,Option.some.injEq] using eq

private theorem of_list {x : List (Fin q)} (len : x.length = n+1) :
    ∃ f : Word n q, List.ofFn f = x := by
  refine ⟨fun i => x[i.val]'(by omega),List.ext_getElem (by simp [len]) ?_⟩
  intro i h k; rw [List.getElem_ofFn]

private theorem to_word {x y : List (Fin q)} {m : Nat}
    (h : Walk (Chain (fun a b => H a b = true)) Change x y m)
    {f g : Word n q} (u : List.ofFn f = x) (v : List.ofFn g = y) :
    Reach (legal H) One f g := by
  induction h generalizing f with
  | nil valid =>
    have e : f = g := by
      funext i
      have t := congrArg (fun l => l[i.val]?) (u.trans v.symm)
      simpa only [List.getElem?_ofFn,dif_pos i.isLt,Option.some.injEq] using t
    subst g
    exact ⟨0,.nil ((legal_list _ _).mpr (u.symm ▸ valid))⟩
  | cons valid step tail ih =>
    obtain ⟨z,l⟩ := of_list (step.length.symm.trans (by rw [← u,List.length_ofFn]))
    obtain ⟨k,w⟩ := ih l v
    rcases change_one (f := f) (g := z) (by rw [u,l]; exact step) with e | d
    · exact ⟨k,e.symm ▸ w⟩
    · exact ⟨k+1,.cons ((legal_list _ _).mpr (u.symm ▸ valid)) d w⟩

namespace Book
variable [Book α]

/-- A fixed finite table. Only the adjacency predicate is arbitrary;
the encoding of a letter uses no lookup in this table. -/
noncomputable def graph (E : α → α → Prop) : Digraph (size α) := by
  classical
  exact fun i j => decide (E (read i) (read j))

theorem edge (E : α → α → Prop) (i j) : graph E i j = true ↔ E (read i) (read j) := by
  classical
  simp [graph]

variable [DecidableEq α] {f g : Word n (size α)}

theorem valid (h : Chain E x) (u : List.ofFn f = x.map index) : legal (graph E) f := by
  rw [legal_list,u]
  exact h.map index (fun a b e => by simpa [edge] using e)

theorem correspondence (u : List.ofFn f = x.map index) (v : List.ofFn g = y.map index) :
    Reach (legal (graph E)) One f g ↔ Reach (Chain E) Change x y := by
  constructor
  · rintro ⟨m,w⟩
    have h := w.lift (Q := Chain E) (S := Change) (fun t => (List.ofFn t).map read)
      (fun t a => ((legal_list _ _).mp a).map read (fun i j => (edge E i j).mp))
      (fun o => (one_change o).map read)
    simp only [u,v] at h
    exact ⟨m,by simpa [List.map_map,Function.comp_def] using h⟩
  · rintro ⟨m,w⟩
    refine to_word (m := m) ?_ u v
    exact w.lift (List.map index) (fun _ h => h.map index (fun a b e => by simpa [edge] using e))
      (fun d => d.map index)

#print axioms correspondence
end Book
end Exchange.Rewriting
