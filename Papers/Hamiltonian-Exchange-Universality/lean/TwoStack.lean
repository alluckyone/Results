import Std

namespace Exchange.FixedCeiling

abbrev Language := List Bool → Prop
abbrev Column (q : Nat) := Fin q × Fin q
def clock (c d n : Nat) := (c+1)*(n+1)^(d+1)

theorem input_le_clock (c d n : Nat) : n+1 ≤ clock c d n := by
  have h := Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ d+1 from Nat.succ_pos _)
  rw [Nat.pow_one] at h
  exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))

namespace Machine

inductive Edit (α : Type) where
  | stay
  | pop
  | push (a : α)

def Edit.apply {α : Type} (xs : List α) : Edit α → List α
  | .stay => xs
  | .pop => xs.tail
  | .push a => a::xs

abbrev Symbol (a : Nat) := Bool ⊕ Fin a

inductive Instruction (s a q : Nat) where
  | halt (answer : Bool)
  | step (pc : Fin s) (left right : Edit (Symbol a)) (write : Option (Column q))

end Machine

/-- Deterministic finite control. The transition table sees only the
state and the two top symbols, never an entire stack or input. -/
structure Machine (q : Nat) where
  states : Nat
  extra : Nat
  initial : Fin states
  code : Fin states → Option (Machine.Symbol extra) → Option (Machine.Symbol extra) →
    Machine.Instruction states extra q

namespace Machine
variable {q : Nat} (M : Machine q)

structure Config where
  pc : Fin M.states
  left : List (Symbol M.extra)
  right : List (Symbol M.extra)

def start (x : List Bool) : M.Config := ⟨M.initial,[],x.map .inl⟩

def step (u : M.Config) : Bool ⊕ M.Config × Option (Column q) :=
  match M.code u.pc u.left.head? u.right.head? with
  | .halt b => .inl b
  | .step pc l r w => .inr (⟨pc,l.apply u.left,r.apply u.right⟩,w)

/-- A finite halting run with both stacks, including the input, bounded
at every configuration. Its duration is not bounded by the space limit. -/
inductive Halts (cells : Nat) : M.Config → Bool → Prop where
  | done {u b} : u.left.length + u.right.length ≤ cells →
      M.step u = .inl b → Halts cells u b
  | more {u v w b} : u.left.length + u.right.length ≤ cells →
      M.step u = .inr (v,w) → Halts cells v b → Halts cells u b

/-- Transducer mode: at most one pair of letters is emitted per step.
The halt bit is ignored and exhausting the clock is a distinct outcome. -/
def emit : Nat → M.Config → Option (List (Column q))
  | 0, _ => none
  | t+1, u =>
    match M.step u with
    | .inl _ => some []
    | .inr (v,none) => emit t v
    | .inr (v,some p) => (emit t v).map (p :: ·)

theorem output_bound {t u xs} (h : M.emit t u = some xs) : xs.length ≤ t := by
  induction t generalizing u xs with
  | zero => contradiction
  | succ t ih =>
    rw [emit] at h
    split at h
    · cases h; exact Nat.zero_le _
    · exact Nat.le_succ_of_le (ih h)
    · rename_i v p _
      cases e : M.emit t v with
      | none => simp [e] at h
      | some ys =>
        rw [e] at h
        cases h
        exact Nat.succ_le_succ (ih e)

end Machine

/-- Binary languages decided in polynomial space in the deterministic
two-stack model. Alphabet size zero here disables the output channel. -/
def StackPSpace (L : Language) :=
  ∃ (M : Machine 0) (c d : Nat), ∀ x, ∃ b,
    M.Halts (clock c d x.length) (M.start x) b ∧ (b = true ↔ L x)

#print axioms input_le_clock
#print axioms Machine.output_bound
end Exchange.FixedCeiling
