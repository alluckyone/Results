import Std

set_option warningAsError true

namespace CoreForests

/- E is the disjoint union of the two edge sets; L indexes links. C e l says
that the endpoint of link l is downstream of the rooted edge e. -/
variable {E L : Type}

def Inside (C : E → L → Prop) (e f : E) := ∀ l, C e l → C f l
def Overlap (C : E → L → Prop) (e f : E) := ∃ l, C e l ∧ C f l

def Crossing (C : E → L → Prop) (e f : E) :=
  Overlap C e f ∧ (∃ l, C e l ∧ ¬C f l) ∧ (∃ l, C f l ∧ ¬C e l)

/-- Equal cuts are not collapsed: number the edges in root-first order. -/
def Above (C : E → L → Prop) (rank : E → Nat) (e f : E) :=
  Inside C f e ∧ (Inside C e f → rank e ≤ rank f)

structure Hierarchy (C : E → L → Prop) (up : E → E → Prop) : Prop where
  refl : ∀ e, up e e
  antisymm : ∀ {e f}, up e f → up f e → e = f
  trans : ∀ {e f g}, up e f → up f g → up e g
  line : ∀ {e f g}, up e g → up f g → up e f ∨ up f e
  inherit : ∀ {e f}, up e f → Inside C f e
  atLink : ∀ {e f}, Overlap C e f → up e f ∨ up f e

variable {C : E → L → Prop} {up : E → E → Prop}

theorem noCross (tree : Hierarchy C up) (e f : E) : ¬Crossing C e f := by
  rintro ⟨h, ⟨i, ei, fi⟩, ⟨j, fj, ej⟩⟩
  rcases tree.atLink h with ef | fe
  · exact ej (tree.inherit ef j fj)
  · exact fi (tree.inherit fe i ei)

theorem refinement (rank : E → Nat) (inj : ∀ e f, rank e = rank f → e = f)
    (used : ∀ e, ∃ l, C e l) :
    (∀ e f, ¬Crossing C e f) ↔ Hierarchy C (Above C rank) := by
  refine ⟨fun ok => ?_, noCross⟩
  have pair {e f : E} (h : Overlap C e f) : Above C rank e f ∨ Above C rank f e := by
    by_cases ef : Inside C e f
    · by_cases fe : Inside C f e
      · rcases Nat.le_total (rank e) (rank f) with a | b
        · exact .inl ⟨fe, fun _ => a⟩
        · exact .inr ⟨ef, fun _ => b⟩
      · exact .inr ⟨ef, fun t => (fe t).elim⟩
    · have fe : Inside C f e := by
        intro l fl
        apply Classical.byContradiction
        intro el
        apply ef
        intro m em
        exact Classical.byContradiction fun fm => ok e f ⟨h, ⟨m, em, fm⟩, l, fl, el⟩
      exact .inl ⟨fe, fun t => (ef t).elim⟩
  refine ⟨fun _ => ⟨fun _ h => h, fun _ => Nat.le_refl _⟩, ?_, ?_, ?_,
    fun h => h.1, pair⟩
  · intro e f ef fe
    exact inj e f (Nat.le_antisymm (ef.2 fe.1) (fe.2 ef.1))
  · intro e f g ef fg
    refine ⟨fun l h => ef.1 l (fg.1 l h), fun eg => ?_⟩
    exact Nat.le_trans (ef.2 fun l h => fg.1 l (eg l h)) (fg.2 fun l h => eg l (ef.1 l h))
  · intro e f g eg fg
    obtain ⟨l, h⟩ := used g
    exact pair ⟨l, eg.1 l h, fg.1 l h⟩

/-- The joint hierarchy restricts to the original ancestry on either shore
when the numbering respects that shore's strict ancestor order. -/
theorem restriction {rank : E → Nat} {same : E → E → Prop}
    (ordered : ∀ e f, same e f → up e f → rank e ≤ rank f)
    (down : ∀ e f, same e f → up e f → Inside C f e)
    (comparable : ∀ e f, same e f → Overlap C e f → up e f ∨ up f e)
    (symm : ∀ e f, same e f → same f e)
    (inj : ∀ e f, rank e = rank f → e = f)
    (used : ∀ e, ∃ l, C e l) (e f : E) (s : same e f) :
    Above C rank e f ↔ up e f := by
  refine ⟨fun h => ?_, fun a => ⟨down e f s a, fun _ => ordered e f s a⟩⟩
  obtain ⟨l, fl⟩ := used f
  rcases comparable e f s ⟨l, h.1 l fl, fl⟩ with a | b
  · exact a
  · have t := symm e f s
    have eq := inj e f (Nat.le_antisymm (h.2 (down f e t b)) (ordered f e t b))
    subst f
    exact b

private theorem lastOnLine (tree : Hierarchy C up) (P : E → Prop)
    (line : ∀ e f, P e → P f → up e f ∨ up f e) (l : List E) :
    (∀ e ∈ l, ¬P e) ∨ ∃ m ∈ l, P m ∧ ∀ e ∈ l, P e → up e m := by
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    rcases ih with none | ⟨m, hm, pm, last⟩
    · by_cases pa : P a
      · right
        refine ⟨a, .head _, pa, ?_⟩
        intro e he pe
        rcases List.mem_cons.mp he with rfl | h
        · exact tree.refl _
        · exact (none e h pe).elim
      · exact .inl (by simp only [List.forall_mem_cons]; exact ⟨pa, none⟩)
    · by_cases pa : P a
      · rcases line a m pa pm with am | ma
        · right
          refine ⟨m, .tail _ hm, pm, ?_⟩
          simp only [List.forall_mem_cons]
          exact ⟨fun _ => am, last⟩
        · right
          refine ⟨a, .head _, pa, ?_⟩
          simp only [List.forall_mem_cons]
          exact ⟨fun _ => tree.refl _, fun e he pe => tree.trans (last e he pe) ma⟩
      · right
        refine ⟨m, .tail _ hm, pm, ?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨fun h => (pa h).elim, last⟩

/-- With a formal root for the empty case, every nonroot event has a
parent and every link has a site. The predecessor sets are exact. -/
theorem site (tree : Hierarchy C up) (all : List E) (full : ∀ e, e ∈ all)
    (P : E → Prop) (line : ∀ e f, P e → P f → up e f ∨ up f e)
    (closed : ∀ e f, up e f → P f → P e) :
    (∀ e, ¬P e) ∨ ∃ m, ∀ e, P e ↔ up e m := by
  rcases lastOnLine tree P line all with none | ⟨m, _, pm, last⟩
  · exact .inl (fun e => none e (full e))
  · exact .inr ⟨m, fun e => ⟨last e (full e), fun h => closed e m h pm⟩⟩

theorem linkSite (tree : Hierarchy C up) (all : List E) (full : ∀ e, e ∈ all) (l : L) :
    (∀ e, ¬C e l) ∨ ∃ m, ∀ e, C e l ↔ up e m :=
  site tree all full (fun e => C e l) (fun _ _ a b => tree.atLink ⟨l, a, b⟩)
    (fun _ _ h => tree.inherit h l)

theorem parent (tree : Hierarchy C up) (all : List E) (full : ∀ e, e ∈ all) (f : E) :
    (∀ e, ¬(up e f ∧ e ≠ f)) ∨ ∃ m, ∀ e, (up e f ∧ e ≠ f) ↔ up e m := by
  apply site tree all full (fun e => up e f ∧ e ≠ f)
  · exact fun _ _ a b => tree.line a.1 b.1
  · intro e g eg h
    refine ⟨tree.trans eg h.1, ?_⟩
    intro eq
    subst e
    exact h.2 (tree.antisymm h.1 eg)

#print axioms refinement
#print axioms restriction
#print axioms linkSite
#print axioms parent

end CoreForests
