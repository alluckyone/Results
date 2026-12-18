import WrochnaControl

namespace Exchange.Rewriting.Universal
open Virtual FixedCeiling Machine

def unary (n : Nat) := List.replicate n true ++ [false]

def rows {α : Type} (t : Register) (xs : List α) (f : α → List Token) :=
  xs.flatMap fun a => f a ++ [.mark t]

private theorem pass (t : Register) (u p s : List Token) (D : Data) (clean : .mark t ∉ u) :
    Journey (.skip t) (loaded (u ++ .mark t :: p) s D)
      (.select t) (loaded p (s ++ u ++ [.mark t]) D) (2*(u.length+1)) := by
  induction u generalizing s with
  | nil => simpa using skip_one p s D t (.mark t)
  | cons a u ih =>
    have ne : a ≠ .mark t := by intro e; exact clean (by simp [e])
    have step := skip_one (u ++ .mark t :: p) s D t a
    rw [if_neg ne] at step
    have h := step.trans (ih (s ++ [a]) (fun m => clean (by simp [m])))
    rw [List.length_cons,show 2*(u.length+1+1) = 2 + 2*(u.length+1) by omega]
    simpa using h

/-- Lookup consumes one unary key and preserves the entire table
across the cursor. Marks of other levels may occur inside a row. -/
private theorem seek {α : Type} [BEq α] [LawfulBEq α] (t : Register) (xs : List α)
    (f : α → List Token) (a : α) (present : a ∈ xs) (clean : ∀ b, .mark t ∉ f b)
    (p s : List Token) (D : Data) :
    ∃ p' s', s ++ rows t xs f ++ p = s' ++ f a ++ p' ∧
      Journey (.select t) (loaded (rows t xs f ++ p) s (add t (unary (xs.idxOf a)) D))
        (advance t) (loaded (f a ++ p') s' D) (3*(rows t xs f).length+1) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons b xs ih =>
    let tail := rows t xs f ++ p
    have e : rows t (b::xs) f ++ p = f b ++ .mark t :: tail := by simp [rows,tail]
    by_cases eq : b = a
    · subst b
      refine ⟨.mark t :: tail,s,by rw [List.append_assoc,e,List.append_assoc],?_⟩
      rw [e,List.idxOf_cons_self]
      have h := test (f a ++ .mark t :: tail) s D t false []
      rw [add_nil] at h
      exact h.grow (by omega)
    · have ne : (b == a) = false := by simp [eq]
      have idx : unary ((b::xs).idxOf a) = true :: unary (xs.idxOf a) := by
        simp [List.idxOf_cons,ne,unary,List.replicate_succ]
      have move := test (f b ++ .mark t :: tail) s D t true (unary (xs.idxOf a))
      have cross := pass t (f b) tail s (add t (unary (xs.idxOf a)) D) (clean b)
      obtain ⟨p',s',table,path⟩ := ih (by simpa [Ne.symm eq] using present)
        (s ++ f b ++ [.mark t])
      refine ⟨p',s',?_,?_⟩
      · rw [← table]
        simp [rows]
      · rw [idx,e]
        exact ((move.trans cross).trans path).grow (by simp [rows]; omega)

def store (t : Register) (xs : List Bool) := xs.reverse.map (Token.insert t)

@[simp] theorem length_store (t : Register) (xs : List Bool) :
    (store t xs).length = xs.length := by simp [store]

theorem deposit (t : Register) (xs : List Bool) (p s : List Token) (D : Data) :
    Journey .execute (loaded (store t xs ++ p) s D) .execute
      (loaded p (s ++ store t xs) (add t xs D)) (3*xs.length) := by
  induction xs generalizing p with
  | nil =>
    simp only [store,List.reverse_nil,List.map_nil,List.nil_append,List.append_nil,add_nil,
      List.length_nil,Nat.mul_zero]
    exact Controller.Journey.refl
  | cons b xs ih =>
    let a := Token.insert t b
    have w := ih (a::p)
    have e := execute_one p (s ++ store t xs) (add t xs D) a
    have g := push p (s ++ store t xs ++ [a]) (add t xs D) t b
    have step := (w.trans e).trans g
    rw [add_add] at step
    rw [List.length_cons,Nat.mul_succ]
    simpa [store,a,Nat.add_assoc] using step

theorem rewind (p s : List Token) (D : Data) :
    Journey .rewind (loaded p s D) (.select .pc)
      (loaded (s ++ p) [] D) (2*s.length+1) := by
  have aux (u : List Token) (p : List Token) :
      Journey .rewind (loaded p u.reverse D) (.select .pc)
        (loaded (u.reverse ++ p) [] D) (2*u.length+1) := by
    induction u generalizing p with
    | nil => exact rewound p D
    | cons a u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show 2*(u.length+1)+1 = 2+(2*u.length+1) by omega]
      exact (rewind_one p u.reverse D a).trans (ih (a::p))
  simpa using aux s.reverse p

variable (M : Machine 0)

/- Start at address zero even for machines whose initial state is
not the first numbered state. Addresses 0, 1 and 2 on a data stack
encode its bottom and the two input symbols. -/
def pcs := M.initial :: indices M.states
def keys : List (Option (Symbol M.extra)) :=
  none :: some (.inl false) :: some (.inl true) :: (indices M.extra).map (fun i => some (.inr i))

theorem listed_pc (i : Fin M.states) : i ∈ pcs M := by simp [pcs,listed]
theorem listed_key (a : Option (Symbol M.extra)) : a ∈ keys M := by
  rcases a with _|((_|_)|a) <;> simp [keys,listed]

attribute [local instance 2000] instBEqOfDecidableEq

def state (i : Fin M.states) := unary ((pcs M).idxOf i)
def symbol (a : Option (Symbol M.extra)) := unary ((keys M).idxOf a)
def upper (l : List (Symbol M.extra)) := l.flatMap (fun a => symbol M (some a)) ++ [false]
def rest : List (Symbol M.extra) → List Bool
  | [] => []
  | _::l => upper M l

def replacement (a : Option (Symbol M.extra)) : Edit (Symbol M.extra) → List Bool
  | .stay => symbol M a
  | .pop => if a.isSome then [] else [false]
  | .push b => symbol M (some b) ++ symbol M a

theorem head (l : List (Symbol M.extra)) : upper M l = symbol M l.head? ++ rest M l := by
  cases l with
  | nil => rfl
  | cons a l => simp [upper,rest]

theorem edit (l : List (Symbol M.extra)) (x : Edit (Symbol M.extra)) :
    upper M (x.apply l) = replacement M l.head? x ++ rest M l := by
  cases x with
  | stay => exact head M l
  | pop => cases l <;> rfl
  | push b =>
    change upper M (b::l) = _
    rw [head,rest,head M l,replacement,List.append_assoc]
    rfl

def line (i : Fin M.states) (a b : Option (Symbol M.extra)) : List Token :=
  match M.code i a b with
  | .halt y => [.halt y]
  | .step j x y _ =>
    store .pc (state M j) ++ store .left (replacement M a x) ++
      store .right (replacement M b y) ++ [.again]

def rightRows (i : Fin M.states) (a : Option (Symbol M.extra)) :=
  rows .right (keys M) (line M i a)
def leftRows (i : Fin M.states) := rows .left (keys M) (rightRows M i)
def table := rows .pc (pcs M) (leftRows M)

private theorem clean_line (i a b t) : .mark t ∉ line M i a b := by
  unfold line; split <;> simp [store]

private theorem clean_right (i t) (ne : t ≠ .right) (a) : .mark t ∉ rightRows M i a := by
  simp [rightRows,rows,List.mem_flatMap,ne,clean_line]

private theorem clean_left (i) : .mark .pc ∉ leftRows M i := by
  simp [leftRows,rows,List.mem_flatMap,clean_right M i .pc (by decide)]

variable {M}
def current (u : M.Config) := loaded (table M) []
  (triple (state M u.pc) (upper M u.left) (upper M u.right))
def remaining (u : M.Config) := triple [] (rest M u.left) (rest M u.right)

theorem search (u : M.Config) :
    ∃ p s, table M = s ++ line M u.pc u.left.head? u.right.head? ++ p ∧
      Journey (.select .pc) (current u) .execute
        (loaded (line M u.pc u.left.head? u.right.head? ++ p) s (remaining u))
        (9*(table M).length+3) := by
  obtain ⟨p₁,s₁,h₁,e₁⟩ := seek .pc (pcs M) (leftRows M) u.pc (listed_pc M _)
    (clean_left M) [] [] (triple [] (upper M u.left) (upper M u.right))
  simp only [← table.eq_def,List.nil_append,List.append_nil,add_pc,advance,
    ← state.eq_def] at h₁ e₁
  obtain ⟨p₂,s₂,h₂,e₂⟩ := seek .left (keys M) (rightRows M u.pc) u.left.head?
    (listed_key M _) (clean_right M _ _ (by decide)) p₁ s₁
    (triple [] (rest M u.left) (upper M u.right))
  simp only [← leftRows.eq_def,add_left,advance,← symbol.eq_def,← head] at h₂ e₂
  obtain ⟨p₃,s₃,h₃,e₃⟩ := seek .right (keys M) (line M u.pc u.left.head?) u.right.head?
    (listed_key M _) (fun b => clean_line M _ _ b _) p₂ s₂ (remaining u)
  simp only [← rightRows.eq_def,remaining,add_right,advance,← symbol.eq_def,← head] at h₃ e₃
  refine ⟨p₃,s₃,h₁.trans (h₂.trans h₃),((e₁.trans e₂).trans e₃).grow ?_⟩
  have f := congrArg List.length h₁
  have g := congrArg List.length h₂
  simp only [List.length_append] at f g
  omega

#print axioms search
end Exchange.Rewriting.Universal
