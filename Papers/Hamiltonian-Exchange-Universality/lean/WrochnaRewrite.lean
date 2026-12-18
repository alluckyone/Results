import WordCNF

namespace Exchange.Rewriting

/-- A finite list covering the alphabet. Repetitions are harmless: we
write the first index and can read every index. -/
class Book (α : Type) where
  all : List α
  mem : ∀ a, a ∈ all

namespace Book
variable {α β : Type}

instance (n : Nat) : Book (Fin n) := ⟨indices n,listed⟩
instance : Book Bool := ⟨[false,true],by decide⟩

instance [Book α] : Book (Option α) :=
  ⟨none :: (all (α := α)).map some,by rintro (_|a) <;> simp [mem]⟩

instance [Book α] [Book β] : Book (α ⊕ β) :=
  ⟨all.map Sum.inl ++ all.map Sum.inr,by rintro (a|b) <;> simp [mem]⟩

instance [Book α] [Book β] : Book (α × β) :=
  ⟨all.flatMap (fun a => all.map (a,·)),by rintro ⟨a,b⟩; simp [mem]⟩

def image [Book α] (f : α → β) (h : ∀ b, ∃ a, f a = b) : Book β :=
  ⟨all.map f,fun b => by obtain ⟨a,e⟩ := h b; exact List.mem_map.mpr ⟨_,mem a,e⟩⟩

abbrev size (α : Type) [Book α] := (all (α := α)).length

def read [Book α] (i : Fin (size α)) : α := all.get i

variable [DecidableEq α]

private theorem at_index {a : α} {xs : List α} (h : a ∈ xs) :
    xs[xs.idxOf a]'(List.idxOf_lt_length h) = a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    by_cases e : b = a
    · subst b; simp
    · have m : a ∈ xs := by simpa [Ne.symm e] using h
      have ne : (b == a) = false := by simp [e]
      simpa [List.idxOf_cons,ne] using ih m

def index [Book α] (a : α) : Fin (size α) :=
  ⟨all.idxOf a,List.idxOf_lt_length (mem a)⟩

@[simp] theorem read_index [Book α] (a : α) : read (index a) = a := at_index (mem a)

end Book

abbrev Rules (α : Type) := α → α → α → α → Prop

/-- Symmetric contextual closure of the oriented two-letter rules. -/
inductive Derive {α : Type} (R : Rules α) : List α → List α → Prop where
  | refl (u) : Derive R u u
  | step {a b c d} (p s) : R a b c d → Derive R (p ++ a :: b :: s) (p ++ c :: d :: s)
  | symm {u v} : Derive R u v → Derive R v u
  | trans {u v w} : Derive R u v → Derive R v w → Derive R u w

variable {α : Type} {R : Rules α} {u v : List α}

theorem Derive.length (h : Derive R u v) : u.length = v.length := by
  induction h with
  | refl => rfl
  | step => simp
  | symm _ e => exact e.symm
  | trans _ _ e f => exact e.trans f

theorem Derive.context (h : Derive R u v) (p s : List α) :
    Derive R (p ++ u ++ s) (p ++ v ++ s) := by
  induction h with
  | refl => exact .refl _
  | step l r e => simpa using Derive.step (R := R) (p ++ l) (r ++ s) e
  | symm _ e => exact e.symm
  | trans _ _ e f => exact e.trans f

def Guarded (R : Rules α) := ∀ {a b c d}, R a b c d → a = c ∨ b = d

namespace Split

inductive Token (α : Type) where
  | plain (a : α)
  | left (a b c d : α)
  | right (a b c d : α)
  deriving DecidableEq

open Token

instance [Book α] : Book (Token α) :=
  Book.image (α := α ⊕ (Bool × α × α × α × α)) (fun
    | .inl a => plain a
    | .inr (false,a,b,c,d) => left a b c d
    | .inr (true,a,b,c,d) => right a b c d) (by
      rintro (a|⟨a,b,c,d⟩|⟨a,b,c,d⟩)
      · exact ⟨.inl a,rfl⟩
      · exact ⟨.inr (false,a,b,c,d),rfl⟩
      · exact ⟨.inr (true,a,b,c,d),rfl⟩)

/-- Two different markers per rule. Only the third substitution
commits a change of the underlying word. -/
inductive rules (R : Rules α) : Rules (Token α) where
  | first {a b c d} : R a b c d → rules R (plain a) (plain b) (left a b c d) (plain b)
  | second {a b c d} : R a b c d →
      rules R (left a b c d) (plain b) (left a b c d) (right a b c d)
  | third {a b c d} : R a b c d →
      rules R (left a b c d) (right a b c d) (plain c) (right a b c d)
  | fourth {a b c d} : R a b c d → rules R (plain c) (right a b c d) (plain c) (plain d)

theorem guarded (R : Rules α) : Guarded (rules R) := by
  intro a b c d h
  cases h <;> first | exact .inl rfl | exact .inr rfl

theorem lift (h : Derive R u v) : Derive (rules R) (u.map plain) (v.map plain) := by
  induction h with
  | refl => exact .refl _
  | step p s e =>
    simp only [List.map_append,List.map_cons]
    exact (Derive.step _ _ (.first e)).trans ((Derive.step _ _ (.second e)).trans
      ((Derive.step _ _ (.third e)).trans (.step _ _ (.fourth e))))
  | symm _ e => exact e.symm
  | trans _ _ e f => exact e.trans f

private def flag : Token α → Bool
  | left .. => true
  | _ => false

private def value (prev : Bool) : Token α → α
  | plain a | left a _ _ _ => a
  | right _ b _ d => if prev then b else d

private def decode (prev : Bool) : List (Token α) → List α
  | [] => []
  | t::ts => value prev t :: decode (flag t) ts

private theorem decode_append (p : List (Token α)) (prev : Bool) :
    ∃ b, ∀ s, decode prev (p ++ s) = decode prev p ++ decode b s := by
  induction p generalizing prev with
  | nil => exact ⟨prev,fun _ => rfl⟩
  | cons a p ih =>
    obtain ⟨b,h⟩ := ih (flag a)
    exact ⟨b,fun s => by simp only [List.cons_append,decode,h]⟩

private theorem project {x y : List (Token α)} (h : Derive (rules R) x y) :
    Derive R (decode false x) (decode false y) := by
  induction h with
  | refl => exact .refl _
  | step p s e =>
    obtain ⟨b,k⟩ := decode_append p false
    rw [k,k]
    cases e with
    | third h => exact .step (decode false p) (decode false s) h
    | _ => exact .refl _
  | symm _ e => exact e.symm
  | trans _ _ e f => exact e.trans f

private theorem decode_plain (u : List α) : decode false (u.map plain) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (a :: ·) ih

theorem exact_rewriting (R : Rules α) (u v : List α) :
    Derive (rules R) (u.map plain) (v.map plain) ↔ Derive R u v :=
  ⟨fun h => by simpa only [decode_plain] using project h,lift⟩

#print axioms guarded
#print axioms exact_rewriting
end Split
end Exchange.Rewriting
