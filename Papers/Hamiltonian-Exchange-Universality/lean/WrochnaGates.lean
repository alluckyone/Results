import WrochnaLists

namespace Exchange.Rewriting.Gates

/- A data site carries a mode: false consults its right neighbour,
true consults its left neighbour. A loose gate can only open on the
side *opposite* the one consulted. The two end sites carry no data. -/
abbrev Site (α : Type) := Option (α × Bool)

inductive Gate (α : Type) where
  | lock (l r : Option α)
  | looseL (r : Option α)
  | looseR (l : Option α)
  | testL (a b c : α)
  | testR (a b d : α)
  deriving DecidableEq

abbrev Letter (α : Type) := Site α ⊕ Gate α

variable {α : Type} {R : Rules α}
open Gate

instance [Book α] : Book (Gate α) :=
  Book.image (α := (Option α × Option α) ⊕ (Bool × Option α) ⊕ (Bool × α × α × α))
    (fun
    | .inl (l,r) => lock l r
    | .inr (.inl (false,r)) => looseL r
    | .inr (.inl (true,l)) => looseR l
    | .inr (.inr (false,a,b,c)) => testL a b c
    | .inr (.inr (true,a,b,d)) => testR a b d) (by
      rintro (⟨l,r⟩|r|l|⟨a,b,c⟩|⟨a,b,d⟩)
      · exact ⟨.inl (l,r),rfl⟩
      · exact ⟨.inr (.inl (false,r)),rfl⟩
      · exact ⟨.inr (.inl (true,l)),rfl⟩
      · exact ⟨.inr (.inr (false,a,b,c)),rfl⟩
      · exact ⟨.inr (.inr (true,a,b,d)),rfl⟩)

def val (s : Site α) := s.map Prod.fst

def before (R : Rules α) (s : Site α) : Gate α → Prop
  | lock l _ | looseR l => val s = l
  | looseL _ => ∃ a, s = some (a,true)
  | testL a b c => R a b c b ∧ (s = some (a,false) ∨ s = some (c,false))
  | testR a _ _ => val s = some a

def after (R : Rules α) (s : Site α) : Gate α → Prop
  | lock _ r | looseL r => val s = r
  | looseR _ => ∃ b, s = some (b,false)
  | testL _ b _ => val s = some b
  | testR a b d => R a b a d ∧ (s = some (b,true) ∨ s = some (d,true))

def arc (R : Rules α) : Letter α → Letter α → Prop
  | .inl s, .inr g => before R s g
  | .inr g, .inl s => after R s g
  | _, _ => False

def dot (a : Option α) : Letter α := .inl (a.map (·,false))
abbrev bar (l r : Option α) : Letter α := .inr (lock l r)

def row (l : Option α) : List α → List (Letter α)
  | [] => [bar l none,dot none]
  | a::xs => bar l (some a) :: dot (some a) :: row (some a) xs

def write (x : List α) := dot none :: row none x

theorem length (x : List α) : (write x).length = 2*x.length+3 := by
  have h (l : Option α) : (row l x).length = 2*x.length+2 := by
    induction x generalizing l with
    | nil => rfl
    | cons a x ih => simp [row,ih,Nat.mul_succ]
  simp [write,h]

@[simp] theorem val_dot (l : Option α) : val (l.map (·,false)) = l := by cases l <;> rfl

theorem valid (R : Rules α) (x : List α) : Chain (arc R) (write x) := by
  suffices ∀ l, Chain (arc R) (dot l :: row l x) from this _
  intro l
  induction x generalizing l with
  | nil => simp [row,dot,bar,arc,before,after]; rfl
  | cons a x ih =>
    rw [row,chain_cons,chain_cons]
    exact ⟨val_dot l,rfl,ih _⟩

private def block (l r : Option α) (g h : Gate α) (a : α) (m : Bool) : List (Letter α) :=
  [dot l,.inr g,.inl (some (a,m)),.inr h,dot r]

private def base (l r : Option α) (a : α) :=
  block l r (lock l (some a)) (lock (some a) r) a false

private theorem prepare {l r : Option α} {g h : Gate α} {a : α} {m : Bool}
    (e : Chain (arc R) (block l r g h a m)) :
    Paint (arc R) (base l r a) (block l r g h a m) := by
  obtain ⟨a₁,a₂,a₃,a₄,-⟩ := show
      arc R (dot l) (.inr g) ∧ arc R (.inr g) (.inl (some (a,m))) ∧
      arc R (.inl (some (a,m))) (.inr h) ∧ arc R (.inr h) (dot r) ∧
      Chain (arc R) [dot r] from by simpa only [block,chain_cons] using e
  let u := bar l (some a)
  let v := bar (some a) r
  have p : Paint (arc R) (base l r a) [dot l,u,.inl (some (a,m)),v,dot r] :=
    .put [dot l] [dot r] rfl rfl rfl rfl
  have q : Paint (arc R) [dot l,u,.inl (some (a,m)),v,dot r]
      [dot l,.inr g,.inl (some (a,m)),v,dot r] :=
    .put [] [v,dot r] (val_dot l) rfl a₁ a₂
  exact p.trans (q.trans (.put [dot l,.inr g] [] rfl (val_dot r) a₃ a₄))

private theorem change {l r : Option α} {g h : Gate α} {a c : α} {m : Bool}
    (x : Chain (arc R) (block l r g h a m)) (y : Chain (arc R) (block l r g h c m)) :
    Paint (arc R) (base l r a) (base l r c) := by
  have e : Paint (arc R) (block l r g h a m) (block l r g h c m) := by
    simp only [block,chain_cons] at x y
    exact .put [dot l] [dot r] x.2.1 x.2.2.1 y.2.1 y.2.2.1
  exact (prepare x).trans (e.trans (prepare y).symm)

private theorem cut (p : List α) (l : Option α) :
    ∃ u r, ∀ s, dot l :: row l (p ++ s) = u ++ dot r :: row r s := by
  induction p generalizing l with
  | nil => exact ⟨[],l,fun _ => rfl⟩
  | cons a p ih =>
    obtain ⟨u,r,e⟩ := ih (some a)
    exact ⟨dot l :: bar l (some a) :: u,r,fun s =>
      congrArg (fun t => dot l :: bar l (some a) :: t) (e s)⟩

private theorem lift_step {a b c d : α} (p s : List α) (e : R a b c d) (one : Guarded R) :
    Paint (arc R) (write (p ++ a :: b :: s)) (write (p ++ c :: d :: s)) := by
  obtain ⟨u,l,t⟩ := cut p none
  unfold write
  rw [t,t]
  rcases one e with eq | eq
  · subst c
    have head : ∃ r v, ∀ z, row z s = bar z r :: dot r :: v := by
      cases s with
      | nil => exact ⟨none,[],fun _ => rfl⟩
      | cons f s => exact ⟨some f,row (some f) s,fun _ => rfl⟩
    obtain ⟨r,v,w⟩ := head
    have m : Paint (arc R) (base (some a) r b) (base (some a) r d) := by
      apply change (g := testR a b d) (h := looseL r) (m := true) <;>
        simp [block,dot,arc,before,after,e,val,Function.comp_def]
    simp only [row,w]
    simpa [base,block,bar,dot] using m.context (u ++ [dot l,bar l (some a)]) v
  · subst d
    have m : Paint (arc R) (base l (some b) a) (base l (some b) c) := by
      apply change (g := looseR l) (h := testL a b c) (m := false) <;>
        simp [block,dot,arc,before,after,e,val,Function.comp_def]
    simp only [row]
    simpa [base,block,bar,dot] using m.context u (row (some b) s)

theorem lift {u v : List α} (one : Guarded R) (h : Derive R u v) :
    Paint (arc R) (write u) (write v) := by
  induction h with
  | refl => exact .refl _
  | step p s e => exact lift_step p s e one
  | symm _ e => exact e.symm
  | trans _ _ e f => exact e.trans f

#print axioms length
#print axioms valid
#print axioms lift
end Exchange.Rewriting.Gates
