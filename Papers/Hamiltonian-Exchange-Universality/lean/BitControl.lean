import BitMachine

namespace Exchange.FixedCeiling

/-- Count transitions of the same finite-control machine as in `StackPSpace`.
The final halt test, when needed, is a separate instruction. -/
inductive Machine.Trace (M : Machine 0) (s : Nat) : M.Config → M.Config → Nat → Prop where
  | done {u} : u.left.length + u.right.length ≤ s → Trace M s u u 0
  | step {u v w t} : u.left.length + u.right.length ≤ s →
      M.step u = .inr (v,none) → Trace M s v w t → Trace M s u w (t+1)

namespace Machine.Trace
variable {M : Machine 0} {s i j : Nat} {u v w : M.Config}

theorem append (h : M.Trace s u v i) (g : M.Trace s v w j) : M.Trace s u w (i+j) := by
  induction h with
  | done => simpa using g
  | step a e _ ih => rw [Nat.succ_add]; exact .step a e (ih g)

theorem halts {b} (h : M.Trace s u v i) (g : M.step v = .inl b) : M.Halts s u b := by
  induction h with
  | done a => exact .done a g
  | step a e _ ih => exact .more a e (ih g)
end Machine.Trace

namespace BitMachine
open Machine

def Code.width : Code → Nat
  | .step _ => 1
  | .seq p q => p.width + q.width
  | .branch _ p q => 1 + p.width + q.width
  | .loop _ p => 1 + p.width

abbrev Row (n : Nat) := Option Letter → Option Letter → Instruction (n+1) 1 0
abbrev Program (n : Nat) := Fin (n+1) → Row n
def pc {n : Nat} (j : Nat) : Fin (n+1) := Fin.ofNat' (n+1) j

/-- A block starts at `a` and jumps to `z` on exit. Loop bodies
jump back to their test, not to a new copy of the body. -/
def Code.row (n : Nat) : Code → Nat → Nat → Nat → Row n
  | .step f, _, z, _, x, y => .step (pc z) (f x y).1 (f x y).2 none
  | .seq p q, a, z, j, x, y =>
    if j < a+p.width then p.row n a (a+p.width) j x y else q.row n (a+p.width) z j x y
  | .branch b p q, a, z, j, x, y =>
    if j = a then .step (pc (if b x y then a+1 else a+1+p.width)) .stay .stay none
    else if j < a+1+p.width then p.row n (a+1) z j x y else q.row n (a+1+p.width) z j x y
  | .loop b p, a, z, j, x, y =>
    if j = a then .step (pc (if b x y then a+1 else z)) .stay .stay none
    else p.row n (a+1) a j x y

variable {n s t : Nat} {p : Code} {u v : Store}

def control (c : Program n) : Machine 0 := ⟨n+1,1,0,c⟩
def atPC (c : Program n) (j : Nat) (u : Store) : (control c).Config :=
  ⟨pc j,u.1,u.2⟩

private theorem jump {c : Program n} {a z : Nat}
    (le : cells u ≤ s)
    (e : c (pc a) u.1.head? u.2.head? = .step (pc z) .stay .stay none) :
    (control c).Trace s (atPC c a u) (atPC c z u) 1 := by
  refine .step (v := atPC c z u) le ?_ (.done le)
  simp only [Machine.step,atPC,control,e,Edit.apply]

private theorem width_pos (p : Code) : 0 < p.width := by
  induction p <;> simp only [Code.width] <;> omega

theorem Run.lower (h : Run s p u v t) (c : Program n) (a z : Nat)
    (rows : ∀ j, a ≤ j → j < a+p.width → ∀ x y,
      c (pc j) x y = p.row n a z j x y) :
    (control c).Trace s (atPC c a u) (atPC c z v) t := by
  induction h generalizing a z with
  | @step f u hu hv =>
    refine .step (v := atPC c z (change f u)) hu ?_ (.done hv)
    simp only [Machine.step,atPC,control,rows a (Nat.le_refl _) (by simp [Code.width]),
      Code.row,change,front]
  | @seq p q u v w i j _ _ ih ig =>
    apply (ih a (a+p.width) ?_).append (ig (a+p.width) z ?_)
    · intro k lo hi x y
      rw [rows k lo (by rw [Code.width]; omega),Code.row,if_pos hi]
    · intro k lo hi x y
      rw [rows k (by omega) (by rw [Code.width]; omega),Code.row,if_neg (by omega)]
  | @branch b p q u v i hr ih =>
    have e := rows a (Nat.le_refl _) (by have := width_pos (.branch b p q); omega)
      u.1.head? u.2.head?
    rw [Code.row,if_pos rfl] at e
    rw [Nat.add_comm i 1]
    apply (jump hr.size.1 e).append
    change (control c).Trace s (atPC c (if front b u then a+1 else a+1+p.width) u) _ i
    split <;> rename_i e'
    · rw [if_pos e'] at ih
      apply ih
      intro k lo hi x y
      rw [rows k (by omega) (by rw [Code.width]; omega),Code.row,if_neg (by omega),if_pos hi]
    · rw [if_neg e'] at ih
      apply ih
      intro k lo hi x y
      rw [rows k (by omega) (by rw [Code.width]; omega),Code.row,if_neg (by omega),
        if_neg (by omega)]
  | @stop b p u hu hb =>
    have e := rows a (Nat.le_refl _) (by have := width_pos (.loop b p); omega)
      u.1.head? u.2.head?
    unfold front at hb
    simp only [Code.row,if_pos rfl,hb,Bool.false_eq_true,if_false] at e
    exact jump hu e
  | @more b p u v w i j hb hr _ ih ig =>
    have e := rows a (Nat.le_refl _) (by have := width_pos (.loop b p); omega)
      u.1.head? u.2.head?
    unfold front at hb
    rw [Code.row,if_pos rfl,if_pos hb] at e
    rw [Nat.add_comm (i+j) 1]
    apply (jump hr.size.1 e).append
    apply (ih (a+1) a ?_).append (ig a z rows)
    intro k lo hi x y
    rw [rows k (by omega) (by rw [Code.width]; omega),Code.row,if_neg (by omega)]

def Code.table (p : Code) : Program p.width := fun i x y =>
  if i.val < p.width then p.row p.width 0 p.width i.val x y else .halt (data y)
def Code.machine (p : Code) := control p.table
def Code.output (p : Code) (x : Word) : p.machine.Config := atPC p.table p.width ([],bits x)

theorem compiled {x y} (h : Run s p ([],bits x) ([],bits y) t) :
    p.machine.Trace s (p.machine.start x) (p.output y) t := by
  apply h.lower p.table 0 p.width
  intro i _ hi a b
  have lt : i < p.width := by omega
  have val : (pc i : Fin (p.width+1)).val = i := Nat.mod_eq_of_lt (by omega)
  simp [Code.table,val,lt]

theorem exit (p : Code) (y : Word) :
    p.machine.step (p.output y) = .inl (data (bits y).head?) := by
  have val : (pc p.width : Fin (p.width+1)).val = p.width :=
    Nat.mod_eq_of_lt (by omega)
  simp [Code.machine,Machine.step,Code.output,atPC,control,Code.table,val]

#print axioms Run.lower
#print axioms compiled
#print axioms exit
end BitMachine
end Exchange.FixedCeiling
