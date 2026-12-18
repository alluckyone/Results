import TwoStack

namespace Exchange.FixedCeiling.BitMachine
open Machine

abbrev Word := List Bool
abbrev Letter := Symbol 1
abbrev Tape := List Letter
abbrev Store := Tape × Tape
abbrev Test := Option Letter → Option Letter → Bool
abbrev Action := Option Letter → Option Letter → Edit Letter × Edit Letter

def cells (u : Store) := u.1.length + u.2.length
def front {α : Type} (f : Option Letter → Option Letter → α) (u : Store) :=
  f u.1.head? u.2.head?
def change (a : Action) (u : Store) : Store :=
  ((front a u).1.apply u.1, (front a u).2.apply u.2)

/-- Both arguments to a test or action range over a four-element set.
In particular an instruction cannot read a word, let alone map a callback. -/
inductive Code where
  | step (a : Action)
  | seq (p q : Code)
  | branch (b : Test) (p q : Code)
  | loop (b : Test) (p : Code)

infixr:60 " ;; " => Code.seq

/-- Exact clock, upper bound on *both* stacks including input, saved
arguments and scratch. Each branch or loop test is also a transition. -/
inductive Run (s : Nat) : Code → Store → Store → Nat → Prop where
  | step {a u} : cells u ≤ s → cells (change a u) ≤ s → Run s (.step a) u (change a u) 1
  | seq {p q u v w i j} : Run s p u v i → Run s q v w j → Run s (p ;; q) u w (i+j)
  | branch {b p q u v i} : Run s (if front b u then p else q) u v i →
      Run s (.branch b p q) u v (i+1)
  | stop {b p u} : cells u ≤ s → front b u = false → Run s (.loop b p) u u 1
  | more {b p u v w i j} : front b u = true → Run s p u v i → Run s (.loop b p) v w j →
      Run s (.loop b p) u w (i+j+1)

variable {u v w : Store} {p q : Code} {b : Test} {s t i j : Nat}

theorem Run.weaken (h : Run s p u v i) (le : s ≤ t) : Run t p u v i := by
  induction h with
  | step a b => exact .step (Nat.le_trans a le) (Nat.le_trans b le)
  | seq _ _ x y => exact .seq x y
  | branch _ h => exact .branch h
  | stop a b => exact .stop (Nat.le_trans a le) b
  | more h _ _ x y => exact .more h x y

theorem Run.size (h : Run s p u v i) : cells u ≤ s ∧ cells v ≤ s := by
  induction h with
  | step a b => exact ⟨a,b⟩
  | seq _ _ x y | more _ _ _ x y => exact ⟨x.1,y.2⟩
  | branch _ h => exact h
  | stop a _ => exact ⟨a,a⟩

/-- All macros below push at most one new symbol per transition. -/
def Fast (p : Code) (u v : Store) (t : Nat) :=
  ∃ i, i ≤ t ∧ Run (cells u + t) p u v i

namespace Fast

theorem size (h : Fast p u v i) : cells v ≤ cells u + i := by
  obtain ⟨_,_,r⟩ := h; exact r.size.2

theorem weaken (h : Fast p u v i) (le : i ≤ j) : Fast p u v j := by
  obtain ⟨t,a,r⟩ := h
  exact ⟨t,Nat.le_trans a le,r.weaken (Nat.add_le_add_left le _)⟩

theorem step {a} (e : change a u = v) (h : cells v ≤ cells u + 1) :
    Fast (.step a) u v 1 := by
  subst v; exact ⟨1,Nat.le_refl _,.step (by omega) h⟩

theorem seq (h : Fast p u v i) (g : Fast q v w j) : Fast (p ;; q) u w (i+j) := by
  have := h.size
  obtain ⟨a,m,r⟩ := h
  obtain ⟨c,n,t⟩ := g
  exact ⟨_,Nat.add_le_add m n,.seq (r.weaken (by omega)) (t.weaken (by omega))⟩

theorem branch (h : Fast (if front b u then p else q) u v i) :
    Fast (.branch b p q) u v (i+1) := by
  obtain ⟨a,m,r⟩ := h
  exact ⟨_,Nat.succ_le_succ m,.branch (r.weaken (by omega))⟩

theorem stop (h : front b u = false) : Fast (.loop b p) u u 1 :=
  ⟨1,Nat.le_refl _,.stop (by omega) h⟩

theorem more (e : front b u = true) (h : Fast p u v i) (g : Fast (.loop b p) v w j) :
    Fast (.loop b p) u w (i+j+1) := by
  have := h.size
  obtain ⟨a,m,r⟩ := h
  obtain ⟨c,n,t⟩ := g
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add m n),.more e (r.weaken (by omega))
    (t.weaken (by omega))⟩

end Fast

def bits (xs : Word) : Tape := xs.map .inl
def sep : Letter := .inr 0
@[simp] theorem bit_len (xs : Word) : (bits xs).length = xs.length := List.length_map _
@[simp] theorem bit_cons (a : Bool) (xs : Word) : bits (a::xs) = .inl a :: bits xs := rfl
@[simp] theorem bit_nil : bits [] = [] := rfl
theorem bit_append (x y : Word) : bits (x++y) = bits x ++ bits y := List.map_append

def data : Option Letter → Bool
  | some (.inl _) => true
  | _ => false
def left : Test := fun x _ => data x
def right : Test := fun _ y => data y
def one : Test := fun _ y => y == some (.inl true)

def edit (l r : Edit Letter) := Code.step (fun _ _ => (l,r))
def pushL (a : Letter) := edit (.push a) .stay
def pushR (a : Letter) := edit .stay (.push a)
def popL := edit .pop .stay
def popR := edit .stay .pop

def toLeft := Code.step fun _ y => (match y with
  | some a => (.push a,.pop)
  | none => (.stay,.stay))
def toRight := Code.step fun x _ => (match x with
  | some a => (.pop,.push a)
  | none => (.stay,.stay))

variable (l r : Tape) (a : Letter)

theorem saveL : Fast (pushL a) (l,r) (a::l,r) 1 :=
  .step rfl (by simp [cells,Nat.add_right_comm])
theorem saveR : Fast (pushR a) (l,r) (l,a::r) 1 :=
  .step rfl (by simp [cells,Nat.add_assoc])
theorem dropL : Fast popL (a::l,r) (l,r) 1 :=
  .step rfl (by simp [cells]; omega)
theorem dropR : Fast popR (l,a::r) (l,r) 1 :=
  .step rfl (by simp [cells]; omega)
theorem crossL : Fast toLeft (l,a::r) (a::l,r) 1 :=
  .step rfl (by simp [cells]; omega)
theorem crossR : Fast toRight (a::l,r) (l,a::r) 1 :=
  .step rfl (by simp [cells]; omega)

def rewindL := Code.loop right toLeft
def rewindR := Code.loop left toRight

theorem sweepL (x : Word) (endR : data r.head? = false) :
    Fast rewindL (l,bits x ++ r) (bits x.reverse ++ l,r) (2*x.length+1) := by
  induction x generalizing l with
  | nil => exact .stop endR
  | cons b x ih =>
    simp only [List.reverse_cons,bit_append,List.append_assoc,bit_cons,List.cons_append,bit_nil,
      List.nil_append,List.length_cons]
    exact (Fast.more (b := right) rfl (crossL l (bits x ++ r) (.inl b))
      (ih (.inl b::l))).weaken (by omega)

theorem sweepR (x : Word) (endL : data l.head? = false) :
    Fast rewindR (bits x ++ l,r) (l,bits x.reverse ++ r) (2*x.length+1) := by
  induction x generalizing r with
  | nil => exact .stop endL
  | cons b x ih =>
    simp only [List.reverse_cons,bit_append,List.append_assoc,bit_cons,List.cons_append,bit_nil,
      List.nil_append,List.length_cons]
    exact (Fast.more (b := left) rfl (crossR (bits x ++ l) r (.inl b))
      (ih (.inl b::r))).weaken (by omega)

end Exchange.FixedCeiling.BitMachine
