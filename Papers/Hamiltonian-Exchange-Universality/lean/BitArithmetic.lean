import BitCases
import Wiring

namespace Exchange.FixedCeiling.BitMachine

variable {I : Type} {e x y : I → Word} {m n : I → Nat}
  {A : I → Type} {xs : ∀ i, List (A i)} {c : ∀ i, A i → Word}

theorem numbers {a b : Nat} : num a = num b ↔ a = b :=
  ⟨fun e => by simpa using congrArg List.length e,congrArg _⟩

theorem num_add (a b : Nat) : num (a+b) = num a ++ num b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add,num_succ,num_succ,ih,List.cons_append]

theorem row_units {α : Type} (xs : List α) : rows (fun _ => []) xs = num xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [rows,ih,List.length_cons,num_succ]; rfl

namespace Time

private def comparing (r : Word × Word × Bool) := true::pack r.1 (pack r.2.1 (truth r.2.2))
private def compareOne (r : Word × Word × Bool) : Word :=
  if !r.1.isEmpty then
    comparing (r.1.tail,r.2.1.tail,r.2.2 && !r.2.1.isEmpty &&
      (BitMachine.lead r.1 == BitMachine.lead r.2.1))
  else false::truth (r.2.2 && r.2.1.isEmpty)

private theorem compare_step : Time comparing compareOne := by
  have h : Time comparing (fun r => pack r.1 (pack r.2.1 (truth r.2.2))) := (Time.id _).tail
  have a := h.fst
  have b := h.snd.fst
  have ok := h.snd.snd
  have bit := gate (· == ·) a.lead b.lead
  exact a.nonempty.select
    ((a.tail.pair (b.tail.pair ((ok.and b.nonempty).and bit))).cons true)
    (((ok.and b.nonempty.not).eq (y := fun i => truth (i.2.2 && i.2.1.isEmpty))
      (fun _ => by simp)).cons false)

private theorem compare_steps (u v : Word) (b : Bool) (m : Nat)
    (h : 2*u.length+2*v.length+4 ≤ m) :
    Passes comparing compareOne m (comparing (u,v,b))
      (false::truth (b && decide (u = v))) (u.length+1) := by
  have sz (a v : Word) (d : Bool) (k : 2*a.length+2*v.length+4 ≤ m) :
      (comparing (a,v,d)).length ≤ m := by
    have := truth_length d
    simp only [comparing,List.length_cons,pack_size]; omega
  induction u generalizing b v with
  | nil =>
    refine .cons ([],v,b) rfl (sz _ _ _ h) ?_
    cases v <;> exact .nil
  | cons x u ih =>
    refine .cons (x::u,v,b) rfl (sz _ _ _ h) ?_
    cases v with
    | nil =>
      have p := ih [] false (by simp only [List.length_cons,List.length_nil] at *; omega)
      simpa [compareOne,comparing] using p
    | cons y v =>
      have p := ih v (b && (x == y)) (by simp only [List.length_cons] at *; omega)
      simpa [compareOne,BitMachine.lead,Bool.and_assoc,
        show (x == y) = decide (x = y) by cases x <;> cases y <;> rfl] using p

theorem equal (a : Time e x) (b : Time e y) : Time e (fun i => truth (decide (x i = y i))) := by
  have start := (a.pair (b.pair (Time.const _ (truth true)))).cons true
  have cnt := a.size.add (.const e 1)
  have size := (((Small.const _ 2).mul a.size).add ((Small.const _ 2).mul b.size)).add (.const _ 4)
  have t : Time e (fun i => false::truth (true && decide (x i = y i))) :=
    start.loop compare_step size cnt (fun i => compare_steps (x i) (y i) true _ (Nat.le_refl _))
      (fun _ => rfl)
  simpa using t.tail

theorem num_size (h : Time e (fun i => num (n i))) : Small e n := by simpa using h.size

theorem add (a : Time e (fun i => num (m i))) (b : Time e (fun i => num (n i))) :
    Time e (fun i => num (m i+n i)) := (a.cat b).eq (fun _ => (num_add ..).symm)

theorem succ (a : Time e (fun i => num (n i))) :
    Time e (fun i => num (n i+1)) := (a.cons false).eq (fun _ => (num_succ _).symm)

theorem pred (a : Time e (fun i => num (n i))) :
    Time e (fun i => num (n i-1)) := a.tail.eq (fun _ => List.tail_replicate)

theorem num_eq (a : Time e (fun i => num (m i))) (b : Time e (fun i => num (n i))) :
    Time e (fun i => truth (decide (m i = n i))) := (a.equal b).eq (fun i => by simp [numbers])

theorem length (input : Time e (fun i => rows (c i) (xs i))) :
    Time e (fun i => num (xs i).length) :=
  (collect c xs (fun _ _ => [false]) input (.const _ [false])).eq
    (fun i => by rw [← row_units,rows.flat]; rfl)

theorem iterations {z : I → Nat → Word} {cap : I → Nat}
    (count : Time e (fun i => num (n i))) (start : Time e (fun i => z i 0))
    (step : Time (fun j : (i : I) × Fin (n i) => z j.1 j.2.val) (fun j => z j.1 (j.2.val+1)))
    (small : Small e cap) (size : ∀ i k, k < n i → (z i k).length ≤ cap i) :
    Time e (fun i => z i (n i)) := by
  let a := fun j : (i : I) × Fin (n i) => pack (num (n j.1 - j.2.val)) (z j.1 j.2.val)
  let d := fun j : (i : I) × Fin (n i) => pack (num (n j.1 - (j.2.val+1))) (z j.1 (j.2.val+1))
  have init : Time a (fun j => pack (num (n j.1 - j.2.val)) (z j.1 j.2.val)) := .id _
  have body : Time a d :=
    (init.fst.pred.pair (init.snd.trans step)).eq (fun j => by simp [d,Nat.sub_sub])
  have bnd := (((Small.const _ 2).mul count.num_size).add (.const _ 1)).add small
  have finish : Time e (fun i => pack [] (z i (n i))) := by
    refine (count.pair start).loop body bnd count.num_size ?_ (fun _ => rfl)
    intro i
    suffices ∀ k j, k+j = n i → Passes a d (2*n i+1+cap i) (pack (num j) (z i k))
        (pack [] (z i (n i))) j from this 0 _ (Nat.zero_add _)
    intro k j
    induction j generalizing k with
    | zero =>
      intro eq
      rw [Nat.add_zero] at eq
      subst k
      exact .nil
    | succ j ih =>
      intro eq
      have lt : k < n i := by omega
      let t : (i : I) × Fin (n i) := ⟨i,k,lt⟩
      have h : BitMachine.lead (a t) = true := by
        change BitMachine.lead (pack (num (n i-k)) _) = _
        rw [show n i-k = j+1 by omega,num_succ]; rfl
      have r : Passes a d (2*n i+1+cap i) (a t) (pack [] (z i (n i))) (j+1) := by
        refine .cons t h ?_ ?_
        · have := size i k lt
          simp only [a,t,pack_size,num_length]; omega
        · change Passes _ _ _ (pack (num (n i-(k+1))) (z i (k+1))) _ _
          rw [show n i-(k+1) = j by omega]
          exact ih _ (by omega)
      simpa only [a,t,show n i-k = j+1 by omega] using r
  exact finish.snd

theorem sub (a : Time e (fun i => num (m i))) (b : Time e (fun i => num (n i))) :
    Time e (fun i => num (m i-n i)) :=
  iterations (z := fun i j => num (m i-j)) b a
    ((Time.id _).tail.eq (fun j => by simp [num,List.tail_replicate,Nat.sub_sub]))
    a.num_size (fun i k _ => by simp)

theorem le (a : Time e (fun i => num (m i))) (b : Time e (fun i => num (n i))) :
    Time e (fun i => truth (decide (m i ≤ n i))) :=
  ((a.sub b).num_eq (Time.const _ (num 0))).eq (fun i => by simp [Nat.sub_eq_zero_iff_le])

theorem lt (a : Time e (fun i => num (m i))) (b : Time e (fun i => num (n i))) :
    Time e (fun i => truth (decide (m i < n i))) := a.succ.le b

theorem get (input : Time e (fun i => rows (c i) (xs i))) (index : Time e (fun i => num (n i)))
    (valid : ∀ i, n i < (xs i).length) : Time e (fun i => c i ((xs i)[n i]'(valid i))) := by
  have h : Time e (fun i => rows (c i) ((xs i).drop (n i))) := by
    refine iterations (z := fun i j => rows (c i) ((xs i).drop j)) index input ?_
      input.size ?_
    · let a := fun j : (i : I) × Fin (n i) =>
        rows (c j.1) ((xs j.1).drop j.2.val)
      have b (j : (i : I) × Fin (n i)) : j.2.val < (xs j.1).length :=
        Nat.lt_trans j.2.isLt (valid j.1)
      have t : Time a (fun j => pack (c j.1 ((xs j.1)[j.2.val]'(b j)))
          (rows (c j.1) ((xs j.1).drop (j.2.val+1)))) :=
        (Time.id _).eq (fun j => by unfold a; rw [List.drop_eq_getElem_cons (b j),rows])
      exact t.snd
    · intro i j _
      have len := congrArg (fun l => (rows (c i) l).length) (List.take_append_drop j (xs i))
      simp only [rows.append,List.length_append] at len
      dsimp only
      omega
  have h' : Time e (fun i => pack (c i ((xs i)[n i]'(valid i)))
      (rows (c i) ((xs i).drop (n i+1)))) :=
    h.eq (fun i => by rw [List.drop_eq_getElem_cons (valid i),rows])
  exact h'.fst

theorem range (a : Time e (fun i => num (n i))) :
    Time e (fun i => rows num (List.range (n i))) := by
  let z := fun (j : Nat) => pack (num j) (rows num (List.range j))
  have h : Time e (fun i => z (n i)) := by
    have len := a.num_size
    have cell := ((Small.const _ 2).mul len).add (.const _ 1)
    refine iterations (z := fun _ j => z j) a (.const _ (z 0)) ?_ (cell.add (len.mul cell)) ?_
    · have u := Time.id (fun j : (i : I) × Fin (n i) =>
        pack (num j.2.val) (rows num (List.range j.2.val)))
      exact (u.fst.succ.pair (u.snd.cat (u.fst.pair (.const _ [])))).eq
        (fun j => by simp [z,List.range_succ,rows.append,rows])
    · intro i j lt
      have u := rows.upper num (n := n i) (List.range j)
        (fun k m => by rw [num_length]; exact Nat.le_of_lt (Nat.lt_trans (List.mem_range.mp m) lt))
      rw [List.length_range] at u
      have := Nat.mul_le_mul_right (2*n i+1) (Nat.le_of_lt lt)
      unfold z
      rw [pack_size,num_length]; omega
  exact h.snd

theorem indices (a : Time e (fun i => num (n i))) :
    Time e (fun i => rows (fun j => num j.val) (Exchange.indices (n i))) := by
  apply a.range.eq
  intro i
  rw [← rows.map num Fin.val]
  have h : List.range (n i) = (Exchange.indices (n i)).map Fin.val := by
    apply List.ext_getElem <;> simp [Exchange.indices]
  rw [h]

#print axioms equal
#print axioms iterations
#print axioms get
#print axioms indices
end Time
end Exchange.FixedCeiling.BitMachine
