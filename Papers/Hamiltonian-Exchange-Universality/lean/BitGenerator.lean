import BitWrite
import Transfer
import WrochnaRewrite

namespace Exchange.FixedCeiling.BitMachine.Emission
open Machine Rewriting
variable {I α : Type} {e : I → Word} {a q : Nat}

/-- Convert the raw input to a stack of represented symbols. The first
field is the unconsumed suffix; the second is the output so far. -/
private theorem load (c : Bool → Word) : Time (fun w => w) (fun w => rows c w) := by
  let before := fun r : Bool × Word × Word => pack (r.1::r.2.1) r.2.2
  let after := fun r : Bool × Word × Word => pack r.2.1 (r.2.2 ++ pack (c r.1) [])
  have h := Time.id (fun r : Bool × Word × Word => pack (r.1::r.2.1) r.2.2)
  have next : Time before (fun r => c r.1) :=
    (h.fst.lead.select (.const _ (c true)) (.const _ (c false))).eq
      (fun r => by cases r.1 <;> rfl)
  have step : Time before after := h.fst.tail.pair (h.snd.cat (next.pair (.const _ [])))
  have run (m : Nat) (w l : Word) (size : 2*w.length+1+l.length+(rows c w).length ≤ m) :
      Passes before after m (pack w l) (pack [] (l ++ rows c w)) w.length := by
    induction w generalizing l with
    | nil => rw [rows,List.append_nil]; exact .nil
    | cons b w ih =>
      rw [List.length_cons,rows,pack_size] at size
      refine .cons (b,w,l) rfl (by simp only [before,pack_size,List.length_cons]; omega) ?_
      have t := ih (l ++ pack (c b) []) (by
        simp only [List.length_append,pack_size,List.length_nil]; omega)
      simpa only [after,rows,pack,List.append_assoc,List.cons_append,List.nil_append] using t
  let k := max (c true).length (c false).length
  have n := Small.input (fun w => w)
  have cap := (((Small.const _ 2).mul n).add (.const _ 1)).add (n.mul (.const _ (2*k+1)))
  have done : Time (fun w => w) (fun w => pack [] (rows c w)) := by
    refine ((Time.id _).pair (.const _ [])).loop step cap n ?_ (fun _ => rfl)
    intro w
    exact run _ w [] (Nat.add_le_add_left (rows.upper c w (n := k) (by
      rintro (_|_) _
      · exact Nat.le_max_right ..
      · exact Nat.le_max_left ..)) _)
  exact done.snd

/-- Specialize each row of a fixed finite transition table. Only the
computed key selects a row; the program for that row still gets `e i`. -/
private theorem lookup [Book α] {x : I → α} {c : α → Word} (inj : Faithful c)
    (key : Time e (fun i => c (x i))) (f : α → I → Word) (row : ∀ a, Time e (f a)) :
    Time e (fun i => f (x i) i) := by
  suffices ∀ l : List α, ∃ y, Time e y ∧ ∀ i, x i ∈ l → y i = f (x i) i by
    obtain ⟨_,t,r⟩ := this Book.all
    exact t.eq (fun i => r i (Book.mem _))
  intro l
  induction l with
  | nil => exact ⟨_,.const _ [],by simp⟩
  | cons a l ih =>
    obtain ⟨y,t,r⟩ := ih
    refine ⟨_,(key.equal (.const _ (c a))).select (row a) t,fun i m => ?_⟩
    simp only [decide_eq_true_eq]
    split
    · rename_i h; rw [inj h]
    · rename_i h
      exact r i ((List.mem_cons.mp m).resolve_left (fun g => h (congrArg c g)))

private def cell (s : Symbol a) := symbol (Book.index s)

private theorem top_inj (a : Nat) : Faithful (tag (cell (a := a))) := by
  rintro (_|x) (_|y) h
  · rfl
  · contradiction
  · contradiction
  · have eq : Book.index x = Book.index y := Fin.ext (numbers.mp (List.cons.inj h).2)
    exact congrArg some (by simpa using congrArg Book.read eq)

private theorem top {s : I → List (Symbol a)} (t : Time e (fun i => rows cell (s i))) :
    Time e (fun i => tag cell (s i).head?) := by
  refine Time.list (A := fun _ => Symbol a) (fun _ => cell) s t ?_ ?_
  · intro J k h
    exact (Time.const _ []).eq (fun j => by rw [h]; rfl)
  · intro J k x l h u _
    exact (u.cons true).eq (fun j => by rw [h]; rfl)

private theorem editStack {s : I → List (Symbol a)} (t : Time e (fun i => rows cell (s i)))
    (op : Edit (Symbol a)) : Time e (fun i => rows cell (op.apply (s i))) := by
  cases op with
  | stay => exact t
  | push x => exact (Time.const _ (cell x)).pair t
  | pop =>
    refine Time.list (A := fun _ => Symbol a) (fun _ => cell) s t ?_ ?_
    · intro J k h
      exact (Time.const _ []).eq (fun j => by rw [h]; rfl)
    · intro J k x l h _ u
      exact u.eq (fun j => by rw [h]; rfl)

def output (xs : List (Column q)) :=
  pack (rows symbol (xs.map Prod.fst)) (rows symbol (xs.map Prod.snd))

private theorem extend {xs : I → List (Column q)} (h : Time e (fun i => output (xs i)))
    (ys : List (Column q)) : Time e (fun i => output (xs i ++ ys)) := by
  have a := h.fst.cat (.const _ (rows symbol (ys.map Prod.fst)))
  have b := h.snd.cat (.const _ (rows symbol (ys.map Prod.snd)))
  exact (a.pair b).eq (fun i => by simp only [output,List.map_append,rows.append])

variable (M : Machine q)
abbrev Buffer := M.Config × List (Column q)
abbrev Seen := Fin M.states × Option (Symbol M.extra) × Option (Symbol M.extra)

private def key (o : Seen M) := pack (symbol o.1) (pack (tag cell o.2.1) (tag cell o.2.2))
private def observe (u : M.Config) : Seen M := (u.pc,u.left.head?,u.right.head?)

private theorem key_inj : Faithful (key M) := by
  intro x y h
  obtain ⟨p,t⟩ := pack_inj h
  obtain ⟨l,r⟩ := pack_inj t
  exact Prod.ext (Fin.ext (numbers.mp p)) (Prod.ext (top_inj _ l) (top_inj _ r))

def active (v : Buffer M) := true :: pack (symbol v.1.pc)
  (pack (rows cell v.1.left) (pack (rows cell v.1.right) (output v.2)))

def advance (v : Buffer M) : Word :=
  match M.step v.1 with
  | .inl _ => false :: output v.2
  | .inr (u,w) => active M (u,v.2 ++ w.toList)

theorem step : Time (active M) (advance M) := by
  have h : Time (active M) (fun v => pack (symbol v.1.pc)
      (pack (rows cell v.1.left) (pack (rows cell v.1.right) (output v.2)))) := (Time.id _).tail
  have test : Time (active M) (fun v => key M (observe M v.1)) :=
    h.fst.pair ((top h.snd.fst).pair (top h.snd.snd.fst))
  let row := fun (o : Seen M) (v : Buffer M) =>
    match M.code o.1 o.2.1 o.2.2 with
    | .halt _ => false :: output v.2
    | .step j l r w =>
      active M (⟨j,l.apply v.1.left,r.apply v.1.right⟩,v.2 ++ w.toList)
  have program (o : Seen M) : Time (active M) (row o) := by
    unfold row
    cases M.code o.1 o.2.1 o.2.2 with
    | halt => exact h.snd.snd.snd.cons false
    | step j l r w =>
      exact ((Time.const _ (symbol j)).pair ((editStack h.snd.fst l).pair
        ((editStack h.snd.snd.fst r).pair (extend h.snd.snd.snd w.toList)))).cons true
  apply (lookup (key_inj M) test row program).eq
  intro v
  simp only [row,observe,advance,Machine.step]
  cases M.code v.1.pc v.1.left.head? v.1.right.head? <;> rfl

private theorem boot : Time (fun w => w) (fun w => active M (M.start w,[])) := by
  have t : Time (fun w => w) (fun w => rows cell (w.map (Sum.inl (β := Fin M.extra)))) :=
    (load (fun b => cell (a := M.extra) (.inl b))).eq (fun _ => (rows.map ..).symm)
  exact ((Time.const _ (symbol M.initial)).pair
    ((Time.const _ []).pair (t.pair (.const _ (output (q := q) []))))).cons true

def capacity (n : Nat) := 2*M.states + 7*(n*(2*(q + Book.size (Symbol M.extra))+1)) + 5

private theorem size (u : M.Config) (xs : List (Column q)) (n : Nat)
    (l : u.left.length ≤ n) (r : u.right.length ≤ n) (b : xs.length ≤ n) :
    (active M (u,xs)).length ≤ capacity M n := by
  let m := q + Book.size (Symbol M.extra)
  have tape (s : List (Symbol M.extra)) (len : s.length ≤ n) :
      (rows cell s).length ≤ n*(2*m+1) := by
    refine Nat.le_trans (rows.upper cell s (n := m) ?_) (Nat.mul_le_mul_right _ len)
    intro z _
    rw [cell,symbol,num_length]
    exact Nat.le_trans (Nat.le_of_lt (Book.index z).isLt) (Nat.le_add_left ..)
  have part (f : Column q → Fin q) : (rows symbol (xs.map f)).length ≤ n*(2*m+1) := by
    refine Nat.le_trans (rows.upper symbol (xs.map f) (n := m) ?_)
      (Nat.mul_le_mul_right _ (by rwa [List.length_map]))
    intro z _
    rw [symbol,num_length]
    exact Nat.le_trans (Nat.le_of_lt z.isLt) (Nat.le_add_right ..)
  have := tape _ l
  have := tape _ r
  have := part Prod.fst
  have := part Prod.snd
  simp only [active,List.length_cons,pack_size,output,symbol,num_length,capacity,m] at *
  omega

private theorem grow {u v : M.Config} {w} (h : M.step u = .inr (v,w)) :
    v.left.length ≤ u.left.length+1 ∧ v.right.length ≤ u.right.length+1 := by
  have len (s : List (Symbol M.extra)) (op : Edit (Symbol M.extra)) :
      (op.apply s).length ≤ s.length+1 := by
    cases op <;> simp [Edit.apply] <;> omega
  rw [Machine.step] at h
  split at h
  · contradiction
  · cases h; exact ⟨len ..,len ..⟩

/-- Every pass, including the last (halting) one, consumes a unit of
generator fuel. Neither the clock nor the future output is on the tape. -/
theorem trace {u : M.Config} {t n : Nat} {xs : List (Column q)} (h : M.emit t u = some xs)
    (out : List (Column q)) (l : u.left.length+t ≤ n) (r : u.right.length+t ≤ n)
    (b : out.length+t ≤ n) :
    ∃ j, j ≤ t ∧ Passes (active M) (advance M) (capacity M n) (active M (u,out))
      (false::output (out ++ xs)) j := by
  induction t generalizing u xs out with
  | zero => contradiction
  | succ t ih =>
    have sz := size M u out n (by omega) (by omega) (by omega)
    rw [Machine.emit] at h
    cases d : M.step u with
    | inl =>
      rw [d] at h
      cases h
      refine ⟨1,by omega,.cons (u,out) rfl sz ?_⟩
      simp only [advance,d,List.append_nil]
      exact .nil
    | inr p =>
      obtain ⟨v,w⟩ := p
      have tail : ∃ ys, M.emit t v = some ys ∧ xs = w.toList ++ ys := by
        rw [d] at h
        cases w with
        | none => exact ⟨xs,h,rfl⟩
        | some z =>
          change (M.emit t v).map (z :: ·) = some xs at h
          obtain ⟨ys,e,f⟩ := Option.map_eq_some.mp h
          exact ⟨ys,e,f.symm⟩
      obtain ⟨ys,e,rfl⟩ := tail
      obtain ⟨p,s⟩ := grow M d
      have : w.toList.length ≤ 1 := by cases w <;> simp
      obtain ⟨j,c,hj⟩ := ih e (out ++ w.toList) (by omega) (by omega)
        (by rw [List.length_append]; omega)
      refine ⟨j+1,Nat.succ_le_succ c,.cons (u,out) rfl sz ?_⟩
      simpa only [advance,d,List.append_assoc] using hj

theorem simulate (c d : Nat) {xs : I → List (Column q)}
    (h : ∀ i, M.emit (clock c d (e i).length) (M.start (e i)) = some (xs i)) :
    Time e (fun i => output (xs i)) := by
  have n := Small.input e
  have pow (k : Nat) : Small e (fun i => ((e i).length+1)^k) := by
    induction k with
    | zero => simpa using Small.const e 1
    | succ k ih => simpa only [Nat.pow_succ] using ih.mul (n.add (.const _ 1))
  have fuel : Small e (fun i => clock c d (e i).length) :=
    (Small.const _ (c+1)).mul (pow (d+1))
  have cap : Small e (fun i => capacity M ((e i).length + clock c d (e i).length)) :=
    ((Small.const _ (2*M.states)).add ((Small.const _ 7).mul
      ((n.add fuel).mul (.const _ (2*(q + Book.size (Symbol M.extra))+1))))).add (.const _ 5)
  have done : Time e (fun i => false::output (xs i)) := by
    refine ((boot M).pull e).iterate (step M) cap fuel ?_ (fun _ => rfl)
    intro i
    exact trace M (h i) [] (by simp [Machine.start]) (by simp [Machine.start]) (by simp)
  exact done.tail

#print axioms step
#print axioms trace
#print axioms simulate
end Exchange.FixedCeiling.BitMachine.Emission

namespace Exchange.FixedCeiling
open BitMachine
variable {q : Nat} {H : WordCNF.Digraph q}

theorem Source.parse_bits {xs : List (Column q)} {z : Source H}
    (h : Source.parse H xs = some z) : Emission.output xs = sourceBits z := by
  cases xs with
  | nil => contradiction
  | cons p ps =>
    simp only [Source.parse] at h
    split at h
    · cases h; simp only [Emission.output,sourceBits,letters,List.toList_toArray]
    · contradiction

theorem Generator.sourceTime (g : Generator q) {I : Type} {e : I → Word} {z : I → Source H}
    (ok : ∀ i, g.source H (e i) = some (z i)) : Time e (fun i => sourceBits (z i)) := by
  have h (i) := Classical.choose_spec (Option.bind_eq_some.mp (ok i))
  exact (Emission.simulate g.machine g.c g.d (e := e) (fun i => (h i).1)).eq
    (fun i => Source.parse_bits (h i).2)

#print axioms Source.parse_bits
#print axioms Generator.sourceTime
end Exchange.FixedCeiling
