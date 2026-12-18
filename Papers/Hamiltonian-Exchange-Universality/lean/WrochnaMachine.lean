import WrochnaRewrite
import TwoStack

namespace Exchange.Rewriting.Tape
open FixedCeiling Machine

/- An instruction first reads both tops, then edits left and right.
We store the two symbols that selected the instruction in the finite
control, not in the data stacks. -/
abbrev Sym (M : Machine 0) := Symbol M.extra

inductive Control (M : Machine 0) where
  | fetch (i : Fin M.states)
  | seen (i : Fin M.states) (a : Option (Sym M))
  | first (i : Fin M.states) (a b : Option (Sym M))
  | second (i : Fin M.states) (a b : Option (Sym M))
  | finish (b : Bool)
  deriving DecidableEq

variable {M : Machine 0}

instance : Book (Control M) :=
  Book.image (α := Bool ⊕ Fin M.states ×
    (Option (Option (Sym M)) ⊕ Bool × Option (Sym M) × Option (Sym M))) (fun
    | .inl b => .finish b
    | .inr (i,.inl none) => .fetch i
    | .inr (i,.inl (some a)) => .seen i a
    | .inr (i,.inr (false,a,b)) => .first i a b
    | .inr (i,.inr (true,a,b)) => .second i a b) (by
      rintro (i|⟨i,a⟩|⟨i,a,b⟩|⟨i,a,b⟩|b)
      · exact ⟨.inr (i,.inl none),rfl⟩
      · exact ⟨.inr (i,.inl (some a)),rfl⟩
      · exact ⟨.inr (i,.inr (false,a,b)),rfl⟩
      · exact ⟨.inr (i,.inr (true,a,b)),rfl⟩
      · exact ⟨.inl b,rfl⟩)

/-- Bottom is a symbol distinct from a mobile blank. -/
abbrev Mark (M : Machine 0) := Option (Sym M) ⊕ Control M
abbrev Letter (M : Machine 0) := Option (Mark M)
abbrev cell (a : Option (Sym M)) : Letter M := some (.inl a)
abbrev head (i : Control M) : Letter M := some (.inr i)
abbrev lane (u : Option (Option (Sym M))) : Letter M := u.map Sum.inl

inductive Patch {α : Type} : Edit α → Option (Option α) → Option (Option α) → Prop where
  | stay (a) : Patch .stay (some a) (some a)
  | empty : Patch .pop (some none) (some none)
  | pop (a) : Patch .pop (some (some a)) none
  | push (a) : Patch (.push a) none (some (some a))

def dispatch (M : Machine 0) (i : Fin M.states) (a b : Option (Sym M)) : Control M :=
  match M.code i a b with
  | .halt answer => .finish answer
  | .step .. => .first i a b

inductive rules (M : Machine 0) : Rules (Letter M) where
  | slide (a) : rules M none a a none
  | seeL (i a) : rules M (cell a) (head (.fetch i)) (cell a) (head (.seen i a))
  | seeR (i a b) : rules M (head (.seen i a)) (cell b) (head (dispatch M i a b)) (cell b)
  | actL {i a b j x y w u v} : M.code i a b = .step j x y w → Patch x u v →
      rules M (lane u) (head (.first i a b)) (lane v) (head (.second i a b))
  | actR {i a b j x y w u v} : M.code i a b = .step j x y w → Patch y u v →
      rules M (head (.second i a b)) (lane u) (head (.fetch j)) (lane v)
  | clearL (a) : rules M (cell a) (head (.finish true)) none (head (.finish true))
  | clearR (a) : rules M (head (.finish true)) (cell a) (head (.finish true)) none

def cells (l : List (Sym M)) := l.map some ++ [none]
def stack (l : List (Sym M)) : List (Mark M) := (cells l).map Sum.inl

def layout (i : Control M) (l r : List (Sym M)) :=
  (stack l).reverse ++ Sum.inr i :: stack r

def pack (k : Nat) (u : List (Mark M)) : List (Letter M) :=
  u.map some ++ List.replicate (k-u.length) none

def input (k : Nat) (u : M.Config) := pack k (layout (.fetch u.pc) u.left u.right)
def goal (M : Machine 0) (k : Nat) := pack (M := M) k [.inr (.finish true)]

/- Soundness does not require reversibility or injective instructions.
The predicate of eventually accepting is constant along each transition
of a deterministic machine, in either orientation. -/
inductive Accepts (M : Machine 0) : M.Config → Prop where
  | done {u} : M.step u = .inl true → Accepts M u
  | more {u v w} : M.step u = .inr (v,w) → Accepts M v → Accepts M u

private theorem unfold_accepts (u : M.Config) :
    Accepts M u ↔ match M.step u with
      | .inl b => b = true
      | .inr (v,_) => Accepts M v := by
  constructor
  · rintro (e|⟨e,h⟩)
    · rw [e]
    · rw [e]; exact h
  · cases e : M.step u with
    | inl b => intro h; exact .done (h ▸ e)
    | inr t => cases t; exact .more e

theorem accepts_iff {k : Nat} {b : Bool} {u : M.Config} (h : M.Halts k u b) :
    Accepts M u ↔ b = true := by
  induction h with
  | done _ h => rw [unfold_accepts,h]
  | more _ h _ ih => rw [unfold_accepts,h]; exact ih

private def next (M : Machine 0) (left : Bool) (l r : List (Sym M)) :
    Instruction M.states M.extra 0 → Prop
  | .halt b => b = true
  | .step j x y _ => Accepts M ⟨j,if left then x.apply l else l,y.apply r⟩

private def pending (l r : List (Sym M)) : Control M → Prop
  | .fetch i => Accepts M ⟨i,l,r⟩
  | .seen i a => next M true l r (M.code i a r.head?)
  | .first i a b => next M true l r (M.code i a b)
  | .second i a b => next M false l r (M.code i a b)
  | .finish b => b = true

/-- Joining pieces drops blanks, keeps the two sides of a single
control mark, and rejects every string with multiple controls. -/
private inductive Image (M : Machine 0) where
  | plain (xs : List (Option (Sym M)))
  | live (l : List (Option (Sym M))) (i : Control M) (r : List (Option (Sym M)))
  | invalid

private def join : Image M → Image M → Image M
  | .plain u, .plain v => .plain (u ++ v)
  | .plain u, .live l i r => .live (l ++ u.reverse) i r
  | .live l i r, .plain u => .live l i (r ++ u)
  | _, _ => .invalid

private theorem assoc (a b c : Image M) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join]

private def interpret : Letter M → Image M
  | none => .plain []
  | some (.inl a) => .plain [a]
  | some (.inr i) => .live [] i []

private def read : List (Letter M) → Image M
  | [] => .plain []
  | a::s => join (interpret a) (read s)

private theorem read_append (p s : List (Letter M)) :
    read (p ++ s) = join (read p) (read s) := by
  induction p with
  | nil => simp only [List.nil_append,read]; cases read s <;> simp [join]
  | cons a p ih => rw [List.cons_append,read,read,ih,assoc]

private def decode {α : Type} : List (Option α) → List α
  | [] | none::_ => []
  | some a::s => a :: decode s

private theorem top {α : Type} (a : Option α) (s : List (Option α)) :
    (decode (a::s)).head? = a := by cases a <;> rfl

private def success : Image M → Prop
  | .live l i r => pending (decode l) (decode r) i
  | _ => False

private theorem invariant (p s : Image M) {a b c d : Letter M} (h : rules M a b c d) :
    success (join p (join (join (interpret a) (interpret b)) s)) ↔
    success (join p (join (join (interpret c) (interpret d)) s)) := by
  cases h with
  | slide =>
    have eq : join (interpret (M := M) none) (interpret b) =
        join (interpret b) (interpret none) := by
      change join (.plain []) (interpret b) = join (interpret b) (.plain [])
      cases interpret b <;> simp [join]
    rw [eq]
  | seeL i a =>
    cases p <;> cases s <;> try exact Iff.rfl
    rename_i l r
    change Accepts M ⟨i,decode (a::l.reverse),decode r⟩ ↔
      next M true (decode (a::l.reverse)) (decode r) (M.code i a (decode r).head?)
    rw [unfold_accepts,Machine.step]
    simp only [top]
    cases M.code i a (decode r).head? <;> exact Iff.rfl
  | seeR i a b =>
    cases p <;> cases s <;> try exact Iff.rfl
    rename_i l r
    change next M true (decode l.reverse) (decode (b::r)) (M.code i a (decode (b::r)).head?) ↔
      pending (decode l.reverse) (decode (b::r)) (dispatch M i a b)
    rw [top,dispatch]
    cases e : M.code i a b <;> simp [next,pending,e]
  | actL e patch | actR e patch =>
    cases patch <;> cases p <;> cases s <;> try exact Iff.rfl
    all_goals simp [head,lane,interpret,join,success,pending,next,e,decode,Edit.apply]
  | clearL | clearR => cases p <;> cases s <;> exact Iff.rfl

private theorem conserved {x y : List (Letter M)} (h : Derive (rules M) x y) :
    success (read x) ↔ success (read y) := by
  induction h with
  | refl => exact Iff.rfl
  | step p s e =>
    rw [read_append,read_append,read,read,read,read,← assoc (interpret _),← assoc (interpret _)]
    exact invariant _ _ e
  | symm _ e => exact e.symm
  | trans _ _ e f => exact e.trans f

private theorem read_pack (k : Nat) (x : List (Mark M)) :
    read (pack k x) = read (x.map some) := by
  have nil (n : Nat) : read (M := M) (List.replicate n none) = .plain [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,read,ih]; rfl
  rw [pack,read_append,nil]
  cases read (x.map some) <;> simp [join]

private theorem read_stack (x : List (Option (Sym M))) :
    read (M := M) ((x.map Sum.inl).map some) = .plain x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.map_cons,List.map_cons,read,ih]; rfl

private theorem read_cells (l : List (Sym M)) : decode (cells l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

theorem sound {k : Nat} {u : M.Config}
    (h : Derive (rules M) (input k u) (goal M k)) : Accepts M u := by
  have target : success (read (goal M k)) := by rw [goal,read_pack]; rfl
  have start := (conserved h).mpr target
  rw [input,read_pack,layout,stack,stack,← List.map_reverse,List.map_append,
    read_append,read_stack,List.map_cons,read,read_stack] at start
  simpa [interpret,join,success,pending,read_cells] using start

#print axioms accepts_iff
#print axioms sound
end Exchange.Rewriting.Tape
