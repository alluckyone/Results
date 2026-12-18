import BitDispatch

namespace Exchange.FixedCeiling.BitMachine

namespace Eval

def state (G : Graph) (ts : List Task) (bs : Word) :=
  pack (rows token ts) (pack (table G) bs)

def mix (both u v : Bool) := if both then u && v else u || v

abbrev Event := Graph × Task × List Task × Word
def before (i : Event) := state i.1 (i.2.1::i.2.2.1) i.2.2.2
def after (k : Nat) (i : Event) :=
  let (G,a,ts,bs) := i
  match a with
  | .call j => state G (expand (G.next k j) ++ ts) bs
  | .give b => state G ts (b::bs)
  | .mix b => state G ts (mix b (lead bs.tail) (lead bs)::bs.tail.tail)

private def code : Task → Nat
  | .call _ => 0
  | .give _ => 1
  | .mix _ => 2

private theorem push {I : Type} {e x : I → Word} {b : I → Bool}
    (h : Time e (fun i => truth (b i))) (g : Time e x) :
    Time e (fun i => b i :: x i) :=
  (h.select (g.cons true) (g.cons false)).eq (fun i => by cases b i <;> rfl)

/-- One finite program handles all frames, independently of the
length or depth of the evaluation. The answer stack is raw bits. -/
theorem pass (k : Nat) : Time before (after k) := by
  have h : Time before (fun i => pack (pack (token i.2.1) (rows token i.2.2.1))
      (pack (table i.1) i.2.2.2)) := .id _
  have op := h.fst.fst
  have t : Time before (fun i => num (code i.2.1)) :=
    (op.lead.select (.const _ (num 0))
      (op.tail.lead.select (.const _ (num 2)) (.const _ (num 1)))).eq
      (fun i => by cases i.2.1 <;> rfl)
  apply t.byTags 3 (fun i => by cases i.2.1 <;> simp [code])
  intro n lt
  match n with
  | 0 =>
    let f := fun i : Graph × Job × List Task × Word => (i.1,Task.call i.2.1,i.2.2)
    apply Part.cover f
    · rintro ⟨G,a,ts,bs⟩ b; cases a <;> simp [code,f] at b ⊢
    · have u := h.pull f
      have d := (u.snd.fst.pair u.fst.fst.tail).trans
        ((Time.dispatch k).pull (fun i : Graph × Job × List Task × Word => (i.1,i.2.1)))
      apply ((d.cat u.fst.snd).pair u.snd).eq
      rintro ⟨G,j,ts,bs⟩
      simp [f,after,state]
  | 1 =>
    let f := fun i : Graph × Bool × List Task × Word => (i.1,Task.give i.2.1,i.2.2)
    apply Part.cover f
    · rintro ⟨G,a,ts,bs⟩ b; cases a <;> simp [code,f] at b ⊢
    · have u := h.pull f
      have b : Time (fun i => before (f i)) (fun i => truth i.2.1) := u.fst.fst.tail.tail
      exact u.fst.snd.pair (u.snd.fst.pair (push b u.snd.snd))
  | 2 =>
    let f := fun i : Graph × Bool × List Task × Word => (i.1,Task.mix i.2.1,i.2.2)
    apply Part.cover f
    · rintro ⟨G,a,ts,bs⟩ b; cases a <;> simp [code,f] at b ⊢
    · have u := h.pull f
      have b : Time (fun i => before (f i)) (fun i => truth i.2.1) := u.fst.fst.tail.tail
      have a := u.snd.snd.tail.lead
      have c := u.snd.snd.lead
      have d : Time (fun i => before (f i))
          (fun i => truth (mix i.2.1 (lead i.2.2.2.tail) (lead i.2.2.2))) :=
        (b.select (a.and c) (a.or c)).eq (fun i => by simp only [f,mix]; split <;> rfl)
      exact u.fst.snd.pair (u.snd.fst.pair (push d u.snd.snd.tail.tail))
  | _+3 => omega

def limit (G : Graph) (m : Nat) := 2*m + 2*(table G).length + 2
def fee (a : Task) := 2*(token a).length+1
def used (ts : List Task) (bs : Word) := (rows token ts).length + bs.length

@[simp] theorem pending (a : Task) (ts bs) : used (a::ts) bs = fee a + used ts bs := by
  simp [used,fee,rows,pack_size,Nat.add_assoc]
@[simp] theorem result (ts b bs) : used ts (b::bs) = used ts bs + 1 := by
  simp [used,Nat.add_assoc]
theorem cost_mix (b : Bool) : fee (.mix b) ≤ 7 := by cases b <;> decide
theorem cost_give (b : Bool) : fee (.give b) ≤ 7 := by cases b <;> decide

def Path (G : Graph) (k m : Nat) (ts : List Task) (bs : Word) (us : List Task) (cs : Word) :=
  ∃ t, Passes before (after k) (limit G m) (state G ts bs) (state G us cs) t

namespace Path
variable {G : Graph} {k m : Nat} {ts us vs : List Task} {bs cs ds : Word}

theorem join (h : Path G k m ts bs us cs) (g : Path G k m us cs vs ds) :
    Path G k m ts bs vs ds := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := g
  exact ⟨_,p.append q⟩

private theorem one (a : Task) (live : fee a + used ts bs ≤ m)
    (step : after k (G,a,ts,bs) = state G us cs) : Path G k m (a::ts) bs us cs := by
  refine ⟨1,.cons (G,a,ts,bs) ?_ ?_ ?_⟩
  · simp only [before,state,pack_bit,rows.empty]; rfl
  · simp only [before,state,limit,pack_size,rows] at *
    unfold used fee at live
    omega
  · rw [step]; exact .nil

theorem call {j : Job} {op : Op} (eq : G.next k j = op)
    (h : fee (.call j) + used ts bs ≤ m) :
    Path G k m (.call j::ts) bs (expand op ++ ts) bs :=
  one _ h (by simp [after,eq])

theorem give (b : Bool) (h : 7 + used ts bs ≤ m) :
    Path G k m (.give b::ts) bs ts (b::bs) :=
  one _ (Nat.le_trans (Nat.add_le_add_right (cost_give b) _) h) rfl

theorem combine (both u v : Bool) (h : 9 + used ts bs ≤ m) :
    Path G k m (.mix both::ts) (v::u::bs) ts (mix both u v::bs) :=
  one _ (by rw [result,result]; have := cost_mix both; omega) rfl
end Path

variable {A B : Type} {G : Graph} {n k m : Nat}

/-- Addresses from the old interpreter are proof indices only. At
runtime each reference is replaced by its entire input record. -/
structure Fits (r : Table.View G A B) (n : Nat) : Prop where
  smallV : ∀ a, (vertex (r.vertex a)).length ≤ n
  smallE : ∀ b, (edge (r.edge b)).length ≤ n

def budget (n cells : Nat) := 8*(cells*(2*n+1))

namespace Fits
variable {r : Table.View G A B} (fit : Fits r n)
include fit

private theorem vs (xs : List A) :
    (rows vertex (xs.map r.vertex)).length ≤ xs.length*(2*n+1) := by
  rw [rows.map]; exact rows.upper _ _ (fun a _ => fit.smallV a)

private theorem es (xs : List B) :
    (rows edge (xs.map r.edge)).length ≤ xs.length*(2*n+1) := by
  rw [rows.map]; exact rows.upper _ _ (fun b _ => fit.smallE b)

private theorem test (t : Table.Test A B) :
    (testBits (r.readTest t)).length ≤ 2*(t.load*(2*n+1))+5 := by
  cases t with
  | roots x rs =>
    have := fit.es x; have := fit.vs rs
    simp only [Table.View.readTest,testBits,Table.Test.load,pack_size,num_length,Nat.add_mul]; omega
  | cycle x y =>
    have := fit.es x; have := fit.es y
    simp only [Table.View.readTest,testBits,Table.Test.load,pack_size,num_length,Nat.add_mul]; omega

theorem cost (j : Table.Job A B) : fee (.call (r.read j)) ≤ budget n j.load + 43 := by
  have u (i : Nat) : i ≤ i*(2*n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  cases j
  case' search i x y => have := fit.es x; have := fit.es y; have := u i
  case' mids i x y z t =>
    have := fit.es x; have := fit.es y; have := fit.es z; have := fit.es t; have := u i
  case' roots x z t => have := fit.es x; have := fit.vs z; have := fit.vs t
  case' cuts w z t => have := fit.test w; have := fit.vs z; have := fit.vs t
  case' edge x y => have := fit.es x; have := fit.es y
  all_goals
    simp only [fee,token,Table.View.read,job,kind,fields,Table.Job.load,budget,pack_size,
      num_length,List.length_cons,Nat.add_mul]
    omega

end Fits

#print axioms pass
#print axioms Fits.cost
end Eval
end Exchange.FixedCeiling.BitMachine
