import BitArithmetic
import Work

namespace Exchange.FixedCeiling.BitMachine
variable {α : Type} {I : Type} {e x : I → Word} {A : I → Type} {xs : ∀ i, List (A i)}
  {a : ∀ i, A i} {c : ∀ i, A i → Word}

theorem pack_inj {x y z t} (h : pack x y = pack z t) : x = z ∧ y = t := by
  induction x generalizing z with
  | nil => cases z <;> simp_all [pack,escape]
  | cons a x ih =>
    cases z with
    | nil => simp [pack,escape] at h
    | cons b z =>
      change true::a::pack x y = true::b::pack z t at h
      have eq := List.cons.inj (List.cons.inj h).2
      exact ⟨by rw [eq.1,(ih eq.2).1],(ih eq.2).2⟩

def Faithful (f : α → Word) := ∀ {a b}, f a = f b → a = b

def args (e : I → Word) (c : ∀ i, A i → Word) (r : Sigma A) :=
  pack (e r.1) (c r.1 r.2)

namespace Time

theorem arg (e : I → Word) (c : ∀ i, A i → Word) :
    Time (args e c) (fun r => c r.1 r.2) :=
  (Time.id (fun r : Sigma A => pack (e r.1) (c r.1 r.2))).snd

theorem lift (h : Time e x) (c : ∀ i, A i → Word) :
    Time (args e c) (fun r => x r.1) :=
  (Time.id (fun r : Sigma A => pack (e r.1) (c r.1 r.2))).fst.trans (h.pull Sigma.fst)

theorem filter (input : Time e (fun i => rows (c i) (xs i))) (f : ∀ i, A i → Bool)
    (body : Time (args e c) (fun r => truth (f r.1 r.2))) :
    Time e (fun i => rows (c i) ((xs i).filter (f i))) := by
  have p := collect c xs (fun i a => if f i a then pack (c i a) [] else []) input
    (body.select ((arg _ _).pair (.const _ [])) (.const _ []))
  apply p.eq
  intro i
  induction xs i with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,List.flatMap_cons,ih]
    cases b : f i a <;> simp [rows,pack,b]

theorem count (input : Time e (fun i => rows (c i) (xs i))) (f : ∀ i, A i → Bool)
    (body : Time (args e c) (fun r => truth (f r.1 r.2))) :
    Time e (fun i => num ((xs i).countP (f i))) :=
  (input.filter f body).length.eq (fun _ => by rw [List.countP_eq_length_filter])

theorem any (input : Time e (fun i => rows (c i) (xs i))) (f : ∀ i, A i → Bool)
    (body : Time (args e c) (fun r => truth (f r.1 r.2))) :
    Time e (fun i => truth ((xs i).any (f i))) := by
  apply (input.filter f body).nonempty.eq
  intro i
  rw [rows.empty]
  apply congrArg truth
  rw [← Bool.not_inj_iff,Bool.not_not,List.not_any_eq_all_not,Bool.eq_iff_iff,
    List.isEmpty_iff,List.filter_eq_nil_iff,List.all_eq_true]
  simp

theorem all (input : Time e (fun i => rows (c i) (xs i))) (f : ∀ i, A i → Bool)
    (body : Time (args e c) (fun r => truth (f r.1 r.2))) :
    Time e (fun i => truth ((xs i).all (f i))) :=
  (input.any (fun i a => !f i a) body.not).not.eq
    (fun _ => congrArg truth (List.all_eq_not_any_not.symm))

theorem member [∀ i, DecidableEq (A i)] (inj : ∀ i, Faithful (c i))
    (list : Time e (fun i => rows (c i) (xs i))) (value : Time e (fun i => c i (a i))) :
    Time e (fun i => truth (decide (a i ∈ xs i))) := by
  have h := list.any (fun i b => decide (c i (a i) = c i b))
    ((value.lift c).equal (arg e c))
  apply h.eq
  intro i
  apply congrArg truth
  rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨b,h,e⟩ => (inj i (of_decide_eq_true e)).symm ▸ h,
    fun h => ⟨_,h,by simp⟩⟩

theorem find (input : Time e (fun i => rows (c i) (xs i))) (f : ∀ i, A i → Bool)
    (body : Time (args e c) (fun r => truth (f r.1 r.2))) :
    Time e (fun i => num ((xs i).findIdx (f i))) := by
  let ys := fun i => (xs i).reverse
  let val := fun i (l : List (A i)) => num (l.reverse.findIdx (f i))
  suffices Time e (fun i => val i (ys i)) from this.eq (fun _ => by simp [ys,val])
  refine scan c ys val input.reverse (.const _ []) ?_ input.size ?_
  · let z := Cursor.args (xs := ys) e c val
    have h : Time z (fun r => pack (e r.i) (pack (c r.i r.a)
        (num (r.pre.reverse.findIdx (f r.i))))) := .id _
    have b := (h.fst.pair h.snd.fst).trans (body.pull (fun r : Cursor ys => ⟨r.i,r.a⟩))
    apply (b.select (.const _ []) h.snd.snd.succ).eq
    intro r
    simp only [Cursor.after,val,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,
      List.findIdx_cons]
    cases f r.i r.a <;> rfl
  · intro i l r h
    have len : (xs i).length = l.length + r.length := by
      simpa [ys] using congrArg List.length h
    have := rows.lower (c i) (xs i)
    have := List.findIdx_le_length (p := f i) (xs := l.reverse)
    simp only [val,num_length,List.length_reverse] at *
    omega

theorem unique [∀ i, DecidableEq (A i)] (inj : ∀ i, Faithful (c i))
    (input : Time e (fun i => rows (c i) (xs i))) :
    Time e (fun i => rows (c i) (Work.unique (xs i)).out) := by
  let ys := fun i => (xs i).reverse
  let val := fun i (l : List (A i)) => rows (c i) (Work.unique l.reverse).out
  suffices Time e (fun i => val i (ys i)) from this.eq (fun _ => by simp [ys,val])
  have size := input.size
  refine scan c ys val input.reverse (.const _ []) ?_
    (size.mul (((Small.const _ 2).mul size).add (.const _ 1))) ?_
  · let z := Cursor.args (xs := ys) e c val
    have h : Time z (fun r => pack (e r.i) (pack (c r.i r.a)
        (rows (c r.i) (Work.unique r.pre.reverse).out))) := .id _
    have b := member (A := fun r : Cursor ys => A r.i) (c := fun r => c r.i)
      (a := fun r => r.a) (xs := fun r => (Work.unique r.pre.reverse).out)
      (fun _ => inj _) h.snd.snd h.snd.fst
    apply (b.select h.snd.snd (h.snd.fst.pair h.snd.snd)).eq
    intro r
    simp only [Cursor.after,val,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,
      Work.unique,decide_eq_true_eq]
    split <;> rfl
  · intro i l r h
    have := (Work.normalized l.reverse).2.2.1
    have := rows.lower (c i) (xs i)
    have len : (xs i).length = l.length + r.length := by
      simpa [ys] using congrArg List.length h
    apply Nat.le_trans (rows.upper (c i) _ (n := (rows (c i) (xs i)).length) ?_)
    · simp only [List.length_reverse] at *
      exact Nat.mul_le_mul_right _ (by omega)
    · intro a m
      apply rows.item
      have q := (Work.normalized l.reverse).2.1 a |>.mp m
      have p := List.mem_append_left r (List.mem_reverse.mp q)
      rw [← h] at p
      exact List.mem_reverse.mp p

private theorem distinct {α : Type} [DecidableEq α] (l : List α) :
    (Work.unique l).out.length = l.length ↔ l.Nodup := by
  induction l with
  | nil => simp [Work.unique]
  | cons a l ih =>
    have s := (Work.normalized l).2.2.1
    rw [Work.unique,List.nodup_cons]
    simp only [(Work.normalized l).2.1,List.length_cons]
    split <;> simp_all <;> omega

theorem nodup [∀ i, DecidableEq (A i)] (inj : ∀ i, Faithful (c i))
    (input : Time e (fun i => rows (c i) (xs i))) :
    Time e (fun i => truth (decide (xs i).Nodup)) :=
  ((unique inj input).length.num_eq input.length).eq (fun _ => by simp [distinct])

#print axioms filter
#print axioms member
#print axioms find
#print axioms unique
end Time
end Exchange.FixedCeiling.BitMachine
