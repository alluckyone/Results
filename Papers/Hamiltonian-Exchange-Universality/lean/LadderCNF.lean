import Ladder
import Weighted
import Indexing

namespace Exchange.Ladder
open Selector

/- Append two pairs of bits per level, then one pair of selectors.
`n` in `raw` and `cnf` counts levels below the top one. -/
@[reducible] def Vars : Nat → Type
  | 0 => Empty
  | h+1 => (Vars h ⊕ Bool) ⊕ Bool

abbrev VarsAt (n : Nat) := Vars (n+1) ⊕ Bool
abbrev State (n : Nat) := Tower (n+1) × Switch

private def push {ι : Type} (x : Bits ι) (z : Level) :=
  Weighted.encode (Weighted.encode (x,z.1),z.2)

def write : (h : Nat) → Tower h → Bits (Vars h)
  | 0, _ => Empty.elim
  | n+1, (x,y) => push (write n x) y

def assignment (n : Nat) (z : State n) := Weighted.encode (write (n+1) z.1,z.2)

private theorem same {ι : Type} (x y : Weighted.State ι) :
    Weighted.encode x = Weighted.encode y ↔ x = y :=
  ⟨fun h => congrArg Weighted.decode h,congrArg _⟩

private theorem writes (h : Nat) :
    (∀ x y, write h x = write h y ↔ x = y) ∧
    (∀ x y, One (write h x) (write h y) ↔ bit h x y) ∧
    (∀ a, ∃ x, write h x = a) := by
  induction h with
  | zero =>
    refine ⟨by rintro ⟨⟩ ⟨⟩; simp,?_,fun a => ⟨(),by funext i; cases i⟩⟩
    intro x y
    exact iff_of_false (by rintro ⟨i,_⟩; cases i) id
  | succ n ih =>
    obtain ⟨inj,step,onto⟩ := ih
    constructor
    · rintro ⟨x,a,b⟩ ⟨y,c,d⟩
      rw [write,write,push,push,same,Prod.mk.injEq,same,Prod.mk.injEq,inj]
      rw [and_assoc]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; rfl
      · intro e; cases e; exact ⟨rfl,rfl,rfl⟩
    constructor
    · rintro ⟨x,a,b⟩ ⟨y,c,d⟩
      rw [bit,write,write]
      unfold push
      rw [Weighted.moves]
      simp only [Cart,Weighted.moves,step,same,Prod.mk.injEq,inj,and_assoc,
        or_and_right,and_or_left,or_assoc]
    · intro a
      let t := Weighted.decode a
      let u := Weighted.decode t.1
      obtain ⟨x,e⟩ := onto u.1
      refine ⟨(x,u.2,t.2),?_⟩
      rw [write,push,e]
      change Weighted.encode (Weighted.encode (Weighted.decode t.1),t.2) = _
      rw [Weighted.inverse]
      exact Weighted.inverse a

theorem injective (n : Nat) (x y : State n) : assignment n x = assignment n y ↔ x = y := by
  simp only [assignment,same,Prod.mk.injEq,(writes _).1,Prod.ext_iff]

theorem onto (n : Nat) (a : Bits (VarsAt n)) : ∃ x, assignment n x = a := by
  obtain ⟨x,e⟩ := (writes (n+1)).2.2 (Weighted.decode a).1
  exact ⟨(x,(Weighted.decode a).2),by rw [assignment]; simp only [e]; exact Weighted.inverse a⟩

theorem change_bit (n : Nat) (x y : State n) :
    One (assignment n x) (assignment n y) ↔ Cart (bit (n+1)) Flip x y := by
  simp only [assignment,Weighted.moves,Cart,(writes _).1,(writes _).2.1]

variable {ι : Type}
private def retain (φ : CNF ι) : CNF (ι ⊕ Bool) := φ.map Weighted.original

private theorem older (φ : CNF ι) (x : Bits ι) (s : Switch) :
    (retain φ).bad (Weighted.encode (x,s)) = φ.bad x := by
  rw [retain,CNF.bad,List.countP_map]
  have e : CNF.fails (Weighted.encode (x,s)) ∘ Weighted.original = CNF.fails x := by
    funext c; simp only [Function.comp_apply,CNF.fails,Weighted.original,List.all_map]; rfl
  rw [e]; rfl

private theorem variables (φ : CNF ι) :
    (retain φ).vars = φ.vars.map Sum.inl := by
  induction φ <;> simp_all [CNF.vars,retain,Weighted.original,Function.comp_def]

private def A (n : Nat) : Vars (n+1) := .inl (.inr false)
private def B (n : Nat) : Vars (n+1) := .inl (.inr true)
private def C (n : Nat) : Vars (n+1) := .inr false
private def D (n : Nat) : Vars (n+1) := .inr true

private def levelCNF (n : Nat) : CNF (Vars (n+1)) :=
  [[(A n,true),(B n,false)],[(B n,true),(C n,false)],[(C n,true),(D n,false)]]

private def links (n : Nat) : CNF (Vars (n+2)) :=
  [[(A (n+1),true),(.inl (.inl (A n)),false)],
   [(D (n+1),false),(.inl (.inl (A n)),false)],
   [(B (n+1),false),(C (n+1),true),(.inl (.inl (D n)),true)]]

def raw : (n : Nat) → CNF (Vars (n+1))
  | 0 => levelCNF 0
  | n+1 => retain (retain (raw n)) ++ levelCNF (n+1) ++ links n

private def gateCNF (n : Nat) : CNF (VarsAt n) :=
  [Weighted.block10 _,[(.inr false,true),(.inr true,false),(.inl (D n),true)]]

def cnf (n : Nat) : CNF (VarsAt n) := retain (raw n) ++ gateCNF n

private theorem bad_append (φ ψ : CNF ι) (x : Bits ι) :
    (φ ++ ψ).bad x = φ.bad x + ψ.bad x := List.countP_append

private theorem level_test (n) (x : Bits (Vars n)) (y : Level) :
    (levelCNF n).bad (push x y) = 0 ↔ ordered y := by
  rcases y with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [levelCNF,CNF.bad,CNF.fails,List.countP_cons,push,Weighted.encode,Weighted.sel,A,B,C,D,ordered]

private theorem link_test (n) (x : Bits (Vars n)) (y z : Level) :
    (links n).bad (push (push x y) z) = 0 ↔ clauses y z := by
  rcases y with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases z with ⟨⟨p,q⟩,⟨r,s⟩⟩
  simp only [links,CNF.bad,CNF.fails,List.countP_cons,List.countP_nil,push,Weighted.encode,Weighted.sel,A,B,C,D,
    clauses,List.all_cons,List.all_nil,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false]
  decide +revert

private theorem base_test (n) (x : Tower (n+1)) :
    (raw n).bad (write (n+1) x) = 0 ↔ satisfies (n+1) x := by
  induction n with
  | zero => exact level_test 0 _ _
  | succ n ih =>
    obtain ⟨u,z⟩ := x
    rw [raw,bad_append,bad_append,write]
    have e : (retain (retain (raw n))).bad (push (write (n+1) u) z) = (raw n).bad (write (n+1) u) := by
      rw [push,older,older]
    rw [e,satisfies]
    have l : (links n).bad (push (write (n+1) u) z) = 0 ↔ clauses u.2 z :=
      link_test n (write n u.1) _ _
    rw [← l,← ih,← level_test (n+1) (write (n+1) u)]
    omega

private theorem gate_test (n) (x : Tower (n+1)) (s : Switch) :
    (gateCNF n).bad (assignment n (x,s)) = 0 ↔ Allowed (x.2.2.2 = true) s := by
  obtain ⟨u,⟨a,b⟩,⟨c,d⟩⟩ := x
  rcases s with ⟨p,q⟩
  cases p <;> cases q <;> cases d <;>
    simp [gateCNF,Weighted.block10,CNF.bad,CNF.fails,List.countP_cons,assignment,write,
      push,Weighted.encode,Weighted.sel,D,Allowed]

theorem evaluate (n) (x : State n) :
    (cnf n).bad (assignment n x) = 0 ↔ formula n x := by
  rw [cnf,bad_append,formula,← base_test,← gate_test n x.1 x.2]
  rw [assignment,older]; simp

theorem intermediate (n) :
    (cnf n).bad (assignment n (zeros (n+1),forbidden)) = 1 := by
  have h := (path (n+1)).first.1
  rw [model,(endpoints _).1] at h
  rw [cnf,bad_append,assignment]
  simp only [older,(base_test _ _).mpr h.1]
  simp [gateCNF,Weighted.block10,CNF.bad,CNF.fails,List.countP_cons,Weighted.encode,Weighted.sel,forbidden]

private theorem vars_append (φ ψ : CNF ι) : (φ ++ ψ).vars = φ.vars ++ ψ.vars := by
  simp [CNF.vars]

theorem occurrences (n) : (cnf n).vars.length = 13*n+11 := by
  have e : (raw n).vars.length = 13*n+6 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [raw,vars_append,vars_append,variables,variables,List.length_append,List.length_append,
        List.length_map,List.length_map,ih]
      change 13*n+6+6+7 = _
      omega
  rw [cnf,vars_append,variables,List.length_append,List.length_map,e]
  change 13*n+6+5 = _
  omega

private theorem all_vars (n) (i : VarsAt n) : i ∈ (cnf n).vars := by
  have all (h) (j : Vars (h+1)) : j ∈ (raw h).vars := by
    induction h with
    | zero =>
      rcases j with (u|(_|_))|(_|_)
      · cases u
      all_goals simp [raw,levelCNF,CNF.vars,A,B,C,D]
    | succ h ih =>
      rw [raw,vars_append,vars_append,variables,variables]
      apply List.mem_append_left
      rcases j with (u|(_|_))|(_|_)
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (ih u)))
      all_goals apply List.mem_append_right; simp [levelCNF,CNF.vars,A,B,C,D]
  rw [cnf,vars_append,variables]
  rcases i with u|(_|_)
  · exact List.mem_append_left _ (List.mem_map_of_mem (all _ u))
  all_goals apply List.mem_append_right; simp [CNF.vars,gateCNF,Weighted.block10]

theorem construct (n) : ∃ G : Network (VarsAt n), G.formula = cnf n := by
  apply Network.build _ _ _ (all_vars n)
  · simp [cnf,gateCNF]
  · have h := (path (n+1)).first.1
    rw [model,← evaluate] at h
    intro c m eq
    subst c
    exact List.countP_eq_zero.mp h [] m rfl

#print axioms change_bit
#print axioms evaluate
#print axioms intermediate
#print axioms occurrences
#print axioms construct
end Exchange.Ladder
