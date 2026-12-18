import BitCost

namespace Exchange.FixedCeiling.BitMachine

def truth (b : Bool) : Word := if b then [true] else []
def lead : Word → Bool
  | [] => false
  | b::_ => b

@[simp] theorem truth_bit (b) : data (bits (truth b)).head? = b := by cases b <;> rfl
@[simp] theorem pack_bit (x y) : lead (pack x y) = !x.isEmpty := by cases x <;> rfl
@[simp] theorem truth_head (b y) : lead (pack (truth b) y) = b := by cases b <;> rfl
theorem on_tape (l x) : front one (l,bits x) = lead x := by
  rcases x with _|⟨(_|_),_⟩ <;> rfl

variable {I J : Type} {e x y : I → Word} {b c : I → Bool}
  {a d : J → Word} {s t m n : Nat} {u v w : Word}

namespace Time

theorem branch (f : Test) (test : ∀ i l, front f (l,bits (e i)) = b i)
    (yes : Time (fun i : {i // b i = true} => e i.val) (fun i => y i.val))
    (no : Time (fun i : {i // b i = false} => e i.val) (fun i => y i.val)) :
    Time e y := by
  obtain ⟨p,g,h⟩ := yes.poly
  obtain ⟨q,r,k⟩ := no.poly
  refine ⟨.branch f p q,_,(((Small.input e).bind g).add ((Small.input e).bind r)).add
    (.const _ 1),fun i l => Fast.branch ?_⟩
  rw [test]
  cases eq : b i with
  | true => exact (h ⟨i,eq⟩ l).weaken (Nat.le_add_right ..)
  | false => exact (k ⟨i,eq⟩ l).weaken (Nat.le_add_left ..)

theorem split (m : Time e (fun i => truth (b i)))
    (yes : Time (fun i : {i // b i = true} => e i.val) (fun i => y i.val))
    (no : Time (fun i : {i // b i = false} => e i.val) (fun i => y i.val)) :
    Time e y := by
  apply (m.pair (.id e)).trans
  apply branch (b := b) one (fun i l => (on_tape ..).trans (truth_head ..))
  · exact (Time.id _).snd.trans yes
  · exact (Time.id _).snd.trans no

theorem select (m : Time e (fun i => truth (b i))) (u : Time e x) (v : Time e y) :
    Time e (fun i => if b i then x i else y i) := by
  apply m.split
  · exact (u.pull Subtype.val).eq (fun i => (if_pos i.property).symm)
  · exact (v.pull Subtype.val).eq (fun i => (if_neg (by simp [i.property])).symm)

theorem bit_test (f : Test) (test : ∀ i l, front f (l,bits (e i)) = b i) :
    Time e (fun i => truth (b i)) := by
  apply branch f test
  · exact (Time.const _ (truth true)).eq (fun i => congrArg truth i.property.symm)
  · exact (Time.const _ (truth false)).eq (fun i => congrArg truth i.property.symm)

theorem nonempty (h : Time e x) : Time e (fun i => truth (!(x i).isEmpty)) :=
  h.trans (bit_test right (fun i l => by cases x i <;> rfl))
theorem lead (h : Time e x) : Time e (fun i => truth (BitMachine.lead (x i))) :=
  h.trans (bit_test one (fun _ _ => on_tape ..))
theorem tail (h : Time e x) : Time e (fun i => (x i).tail) :=
  h.trans ⟨popR,_,Small.const _ 1,fun i l => by
    change Fast popR (l,bits (x i)) (l,bits (x i).tail) 1
    cases x i with
    | nil => exact .step rfl (Nat.le_succ _)
    | cons => exact dropR ..⟩
theorem cons (h : Time e x) (b : Bool) : Time e (fun i => b::x i) :=
  h.trans ⟨pushR (.inl b),_,Small.const _ 1,fun _ _ => saveR ..⟩
theorem not (h : Time e (fun i => truth (b i))) : Time e (fun i => truth (!b i)) :=
  (h.select (.const _ (truth false)) (.const _ (truth true))).eq
    (fun i => by cases b i <;> rfl)
theorem and (h : Time e (fun i => truth (b i))) (g : Time e (fun i => truth (c i))) :
    Time e (fun i => truth (b i && c i)) :=
  (h.select g (.const _ (truth false))).eq (fun i => by cases b i <;> rfl)
theorem or (h : Time e (fun i => truth (b i))) (g : Time e (fun i => truth (c i))) :
    Time e (fun i => truth (b i || c i)) :=
  (h.select (.const _ (truth true)) g).eq (fun i => by cases b i <;> rfl)
theorem gate (op : Bool → Bool → Bool) (h : Time e (fun i => truth (b i)))
    (g : Time e (fun i => truth (c i))) : Time e (fun i => truth (op (b i) (c i))) :=
  (h.select (g.select (.const _ (truth (op true true))) (.const _ (truth (op true false))))
    (g.select (.const _ (truth (op false true))) (.const _ (truth (op false false))))).eq
    (fun i => by cases b i <;> cases c i <;> rfl)
end Time

/-- A trace records the input and output of each pass. Its indices
never reach the machine. The body must be one uniform program. -/
inductive Passes (a d : J → Word) (m : Nat) : Word → Word → Nat → Prop where
  | nil {x} : Passes a d m x x 0
  | cons (j : J) {x t} : lead (a j) = true → (a j).length ≤ m →
      Passes a d m (d j) x t → Passes a d m (a j) x (t+1)

namespace Passes
theorem append (h : Passes a d m u v s) (g : Passes a d m v w t) :
    Passes a d m u w (s+t) := by
  induction h with
  | nil => simpa using g
  | cons j h b _ ih => rw [Nat.succ_add]; exact .cons j h b (ih g)

theorem fast {p : Code} {q : Poly}
    (step : ∀ j l, Fast p (l,bits (a j)) (l,bits (d j)) (q.eval (a j).length))
    (h : Passes a d m u v t) (stop : lead v = false) (l) :
    Fast (.loop one p) (l,bits u) (l,bits v) (t*(q.eval m+1)+1) := by
  induction h with
  | nil => rw [Nat.zero_mul]; exact .stop ((on_tape ..).trans stop)
  | cons j r b _ ih =>
    apply (Fast.more (b := one) ((on_tape ..).trans r) (step j l) (ih stop)).weaken
    rw [Nat.succ_mul]
    have := q.mono b
    omega

theorem space {p : Code} {q : Poly}
    (step : ∀ j l, Fast p (l,bits (a j)) (l,bits (d j)) (q.eval (a j).length))
    (h : Passes a d m u v t) (stop : lead v = false) (l : Tape) :
    ∃ i, Run (l.length + (m + q.eval m + v.length)) (.loop one p) (l,bits u) (l,bits v) i := by
  induction h with
  | nil => exact ⟨_,.stop (by simp only [cells,bit_len]; omega) ((on_tape ..).trans stop)⟩
  | cons j r b _ ih =>
    obtain ⟨_,_,f⟩ := step j l
    obtain ⟨_,g⟩ := ih stop
    have := q.mono b
    exact ⟨_,.more ((on_tape ..).trans r) (f.weaken (by simp only [cells,bit_len]; omega)) g⟩
end Passes

theorem Time.loop {bound count : I → Nat} (start : Time e x) (step : Time a d)
    (size : Small e bound) (length : Small e count)
    (runs : ∀ i, Passes a d (bound i) (x i) (y i) (count i))
    (stop : ∀ i, BitMachine.lead (y i) = false) :
    Time e y := by
  obtain ⟨p,q,h⟩ := step.poly
  obtain ⟨g,t,c,r⟩ := start
  exact ⟨g ;; .loop one p,_,c.add ((length.mul ((size.bind q).add (.const _ 1))).add (.const _ 1)),
    fun i l => (r i l).seq ((runs i).fast h (stop i) l)⟩

theorem Space.loop {bound : I → Nat} (start : Time e x) (step : Time a d)
    (size : Small e bound) (last : Small e (fun i => (y i).length))
    (runs : ∀ i, ∃ t, Passes a d (bound i) (x i) (y i) t) (stop : ∀ i, lead (y i) = false) :
    Space e y := by
  obtain ⟨p,q,h⟩ := step.poly
  obtain ⟨g,t,c,r⟩ := start.space
  refine ⟨g ;; .loop one p,_,c.add ((size.add (size.bind q)).add last),fun i l => ?_⟩
  obtain ⟨_,u⟩ := r i l
  obtain ⟨_,v⟩ := runs i
  obtain ⟨_,w⟩ := v.space h (stop i) l
  exact ⟨_,.seq (u.weaken (by omega)) (w.weaken (by omega))⟩

theorem Space.split (m : Time e (fun i => truth (b i)))
    (yes : Space (fun i : {i // b i = true} => e i.val) (fun i => y i.val))
    (no : Space (fun i : {i // b i = false} => e i.val) (fun i => y i.val)) :
    Space e y := by
  obtain ⟨g,t,c,r⟩ := (m.pair (.id e)).space
  obtain ⟨p,s,⟨a,ha⟩,hp⟩ := yes
  obtain ⟨q,u,⟨d,hd⟩,hq⟩ := no
  refine ⟨g ;; .branch one (second ;; p) (second ;; q),_,
    ((c.add ((Small.input e).bind a)).add ((Small.input e).bind d)).add
      (((Small.const e 3).mul c).add (.const e 2)),fun i l => ?_⟩
  obtain ⟨_,run⟩ := r i l
  obtain ⟨k,_,drop⟩ := second_run l (truth (b i)) (e i)
  have len := run.size.2
  simp only [cells,bit_len] at len
  have test := (on_tape l (pack (truth (b i)) (e i))).trans (truth_head ..)
  cases eq : b i with
  | true =>
    obtain ⟨j,v⟩ := hp ⟨i,eq⟩ l
    have : s ⟨i,eq⟩ ≤ a.eval (e i).length := ha _
    refine ⟨_,.seq (run.weaken (by omega)) (.branch (i := k + j) ?_)⟩
    rw [if_pos (test.trans eq)]
    exact .seq (drop.weaken (by simp only [cells,bit_len]; omega)) (v.weaken (by omega))
  | false =>
    obtain ⟨j,v⟩ := hq ⟨i,eq⟩ l
    have : u ⟨i,eq⟩ ≤ d.eval (e i).length := hd _
    refine ⟨_,.seq (run.weaken (by omega)) (.branch (i := k + j) ?_)⟩
    rw [if_neg (by rw [test,eq]; decide)]
    exact .seq (drop.weaken (by simp only [cells,bit_len]; omega)) (v.weaken (by omega))

#print axioms Time.loop
#print axioms Space.loop
end Exchange.FixedCeiling.BitMachine
