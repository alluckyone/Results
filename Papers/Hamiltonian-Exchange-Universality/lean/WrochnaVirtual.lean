import WrochnaRewrite
import TwoStack

namespace Exchange.Rewriting.Virtual
open FixedCeiling Machine

inductive Register where
  | pc | left | right
  deriving DecidableEq

inductive Name where
  | source | table | buffer | data (r : Register)
  deriving DecidableEq

instance : Book Register := ⟨[.pc,.left,.right],by intro i; cases i <;> simp⟩
instance : Book Name :=
  ⟨[.source,.table,.buffer,.data .pc,.data .left,.data .right],
    by rintro (_|_|_|(_|_|_)) <;> simp⟩

abbrev Bank (V : Type) := Name → List V
variable {V σ : Type}

def weight (B : Bank V) :=
  (B .source).length + (B .table).length + (B .buffer).length +
  (B (.data .pc)).length + (B (.data .left)).length + (B (.data .right)).length

def put (B : Bank V) (t : Name) (v : V) : Bank V :=
  fun i => if i = t then v :: B i else B i

def pop (B : Bank V) (t : Name) : Bank V :=
  fun i => if i = t then (B i).tail else B i

@[simp] theorem weight_put (B : Bank V) (t : Name) (v : V) :
    weight (put B t v) = weight B + 1 := by
  rcases t with _|_|_|(_|_|_) <;> simp [weight,put] <;> omega

theorem weight_pop (B : Bank V) (t : Name) : weight (pop B t) ≤ weight B := by
  rcases t with _|_|_|(_|_|_) <;> simp [weight,pop] <;> omega

inductive Op (σ V : Type) where
  | stop (b : Bool)
  | push (name : Name) (v : V) (next : σ)
  | pull (name : Name) (next : Option V → σ)

structure Controller (σ V : Type) where
  initial : σ
  bit : Bool → V
  code : σ → Op σ V

namespace Controller
variable (P : Controller σ V)

def act (i : σ) (B : Bank V) : Bool ⊕ σ × Bank V :=
  match P.code i with
  | .stop b => .inl b
  | .push t v j => .inr (j,put B t v)
  | .pull t f => .inr (f (B t).head?,pop B t)

inductive Stops (cap : Nat) : σ → Bank V → Bool → Prop where
  | done {i B b} : weight B ≤ cap → P.act i B = .inl b → Stops cap i B b
  | next {i B j C b} : weight B ≤ cap → P.act i B = .inr (j,C) →
      Stops cap j C b → Stops cap i B b

/-- A fragment with a bound on additional cells, usable with any
continuation. Time is not part of this judgement. -/
structure Journey (i : σ) (B : Bank V) (j : σ) (C : Bank V) (n : Nat) : Prop where
  size : weight C ≤ weight B + n
  run : ∀ {cap b}, weight B+n ≤ cap → P.Stops cap j C b → P.Stops cap i B b

namespace Journey
variable {P} {i j k : σ} {A B C : Bank V} {m n : Nat}

theorem refl : P.Journey i A i A 0 := ⟨Nat.le_refl _,fun _ => id⟩

theorem one (e : P.act i A = .inr (j,B)) : P.Journey i A j B 1 := by
  refine ⟨?_,fun room => .next (by omega) e⟩
  unfold act at e
  cases d : P.code i <;> rw [d] at e
  · contradiction
  · cases e; simp
  · cases e; exact Nat.le_succ_of_le (weight_pop _ _)

theorem trans (h : P.Journey i A j B m) (g : P.Journey j B k C n) :
    P.Journey i A k C (m+n) := by
  have := h.size
  exact ⟨by have := g.size; omega,fun room e => h.run (by omega) (g.run (by omega) e)⟩

theorem grow (h : P.Journey i A j B m) (le : m ≤ n) : P.Journey i A j B n :=
  ⟨Nat.le_trans h.size (Nat.add_le_add_left le _),fun room => h.run (by omega)⟩

end Journey

/- All the named stacks share a physical list. Each is the subsequence
of cells with that tag, so a push goes at the very front. A pop moves
the skipped prefix to the other stack and restores it in reverse order. -/
variable [Book V]

abbrev Cell (V : Type) [Book V] := Machine.Symbol (Book.size (Name × V))

def label : Cell V → Name × V
  | .inl b => (.source,P.bit b)
  | .inr a => Book.read a

def view : List (Cell V) → Bank V
  | [] => fun _ => []
  | a::s => put (view s) (P.label a).1 (P.label a).2

theorem weight_view (x : List (Cell V)) : weight (P.view x) = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [view,weight_put,ih]; rfl

variable [DecidableEq V] [Book σ] [DecidableEq σ]

private abbrev Action (σ V : Type) [Book V] :=
  Bool ⊕ ((Bool × σ) × Edit (Cell V) × Edit (Cell V))

private def micro (i : Bool × σ) (l r : Option (Cell V)) : Action σ V :=
  if i.1 then
    match l with
    | none => .inr ((false,i.2),.stay,.stay)
    | some a => .inr (i,.pop,.push a)
  else
    match P.code i.2 with
    | .stop b => .inl b
    | .push t v j => .inr ((false,j),.stay,.push (.inr (Book.index (t,v))))
    | .pull t f =>
      match r with
      | none => .inr ((true,f none),.stay,.stay)
      | some a =>
        if (P.label a).1 = t then .inr ((true,f (some (P.label a).2)),.stay,.pop)
        else .inr (i,.push a,.pop)

def machine : Machine 0 :=
  ⟨Book.size (Bool × σ),Book.size (Name × V),Book.index (false,P.initial),
    fun i l r =>
      match P.micro (Book.read i) l r with
      | .inl b => .halt b
      | .inr (j,x,y) => .step (Book.index j) x y none⟩

def config (i : Bool × σ) (l r : List (Cell V)) : P.machine.Config :=
  ⟨Book.index i,l,r⟩

variable {P} {cap : Nat} {b : Bool}

private theorem move {i j : Bool × σ} {l r : List (Cell V)} (x y : Edit (Cell V))
    (room : l.length+r.length ≤ cap) (d : P.micro i l.head? r.head? = .inr (j,x,y))
    (h : P.machine.Halts cap (P.config j (x.apply l) (y.apply r)) b) :
    P.machine.Halts cap (P.config i l r) b := by
  apply Machine.Halts.more (w := none) room _ h
  simp only [Machine.step,config,machine,Book.read_index,d]

private theorem rewind (i : σ) (l r : List (Cell V)) (room : l.length+r.length ≤ cap)
    (h : P.machine.Halts cap (P.config (false,i) [] (l.reverse ++ r)) b) :
    P.machine.Halts cap (P.config (true,i) l r) b := by
  induction l generalizing r with
  | nil => exact move .stay .stay room rfl h
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    apply move .pop (.push a) room rfl
    exact ih (a::r) (by simp at room ⊢; omega) h

private theorem pull {i : σ} {t : Name} {f : Option V → σ} (d : P.code i = .pull t f)
    (l r : List (Cell V)) (room : l.length+r.length ≤ cap)
    (h : ∀ z, P.view z = pop (P.view r) t →
      P.machine.Halts cap (P.config (false,f (P.view r t).head?) [] (l.reverse ++ z)) b) :
    P.machine.Halts cap (P.config (false,i) l r) b := by
  induction r generalizing l with
  | nil =>
    have endRun := h [] (by funext j; simp [view,pop])
    exact move .stay .stay room (by simp [micro,d,view]) (rewind _ _ _ room endRun)
  | cons a r ih =>
    by_cases eq : (P.label a).1 = t
    · have endRun := h r (by funext j; by_cases e : j = t <;> simp [view,pop,put,eq,e])
      simp only [view,put,eq,if_pos,List.head?_cons] at endRun
      exact move .stay .pop room (by simp [micro,d,eq])
        (rewind _ l r (by simp at room; omega) endRun)
    · apply move (j := (false,i)) (.push a) .pop room (by simp [micro,d,eq])
      apply ih (a::l) (by simp at room ⊢; omega)
      intro z hz
      have e : P.view (a::z) = pop (P.view (a::r)) t := by
        rw [view,hz,view]
        funext j; by_cases ht : j = t
        · subst j; simp [put,pop,Ne.symm eq]
        · simp [put,pop,ht]
      have g := h _ e
      simpa [view,put,Ne.symm eq] using g

theorem implement {i : σ} {A : Bank V} (h : P.Stops cap i A b)
    {xs : List (Cell V)} (e : P.view xs = A) :
    P.machine.Halts cap (P.config (false,i) [] xs) b := by
  induction h generalizing xs with
  | @done i B b room f =>
    subst B
    rw [weight_view] at room
    rw [act] at f
    cases d : P.code i with
    | stop y =>
      rw [d] at f
      cases f
      exact .done (by change 0+xs.length ≤ cap; omega)
        (by simp [Machine.step,config,machine,micro,d])
    | _ => rw [d] at f; contradiction
  | @next i B j C b room f _ ih =>
    subst B
    rw [weight_view] at room
    rw [act] at f
    cases d : P.code i with
    | stop => rw [d] at f; contradiction
    | push t v j =>
      rw [d] at f
      cases f
      apply move (j := (false,j)) .stay (.push (.inr (Book.index (t,v))))
        (by simp [room]) (by simp [micro,d])
      apply ih
      simp [Edit.apply,view,label]
    | pull t g =>
      rw [d] at f
      cases f
      exact pull d [] xs (by simp [room]) (fun _ hz => ih hz)

#print axioms implement
end Controller
end Exchange.Rewriting.Virtual
