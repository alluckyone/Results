import BitLoop

namespace Exchange.FixedCeiling.BitMachine

def rows {α : Type} (f : α → Word) : List α → Word
  | [] => []
  | a::xs => pack (f a) (rows f xs)

def num (n : Nat) : Word := List.replicate n false
@[simp] theorem num_length (n) : (num n).length = n := List.length_replicate
@[simp] theorem num_succ (n) : num (n+1) = false::num n := List.replicate_succ
@[simp] theorem truth_length (b) : (truth b).length ≤ 1 := by cases b <;> decide

namespace rows
variable {α β : Type} (f : α → Word)
@[simp] theorem append (xs ys : List α) : rows f (xs ++ ys) = rows f xs ++ rows f ys := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp only [List.cons_append,rows,pack,h,List.append_assoc]

theorem flat (xs : List α) : rows f xs = xs.flatMap fun a => pack (f a) [] := by
  induction xs with
  | nil => rfl
  | cons a xs h => simp [rows,h,pack]

theorem map (g : β → α) (xs : List β) : rows f (xs.map g) = rows (fun a => f (g a)) xs := by
  induction xs <;> simp_all [rows]

theorem flatMap (g : β → List α) (xs : List β) :
    rows f (xs.flatMap g) = xs.flatMap fun a => rows f (g a) := by
  induction xs <;> simp_all [rows]

theorem lower (xs : List α) : xs.length ≤ (rows f xs).length := by
  induction xs <;> simp only [rows,List.length_cons,List.length_nil,pack_size] <;> omega

theorem upper {n : Nat} (xs : List α) (h : ∀ a ∈ xs, (f a).length ≤ n) :
    (rows f xs).length ≤ xs.length*(2*n+1) := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    rw [rows,pack_size,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem item {a : α} {xs : List α} (m : a ∈ xs) : (f a).length ≤ (rows f xs).length := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  rw [append,List.length_append,rows,pack_size]; omega

theorem rev (xs : List α) : (rows f xs.reverse).length = (rows f xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs h => simp only [List.reverse_cons,append,List.length_append,h,rows,pack_size,
      List.length_nil]; omega

theorem empty (xs : List α) : (rows f xs).isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons a xs => simp [rows,pack]
end rows

variable {I : Type} {A : I → Type} {e : I → Word} {xs : ∀ i, List (A i)}
  {c : ∀ i, A i → Word} {v : ∀ i, List (A i) → Word}

/-- A cursor is a proof index, not advice. `args` is all the loop
body receives: original input, current item, and current accumulator. -/
structure Cursor (xs : ∀ i, List (A i)) where
  i : I
  pre : List (A i)
  a : A i
  rest : List (A i)
  cut : xs i = pre ++ a :: rest

def Cursor.args (e : I → Word) (c : ∀ i, A i → Word) (v : ∀ i, List (A i) → Word)
    (r : Cursor xs) := pack (e r.i) (pack (c r.i r.a) (v r.i r.pre))

def Cursor.after (v : ∀ i, List (A i) → Word) (r : Cursor xs) := v r.i (r.pre ++ [r.a])

private def frame (e : I → Word) (c : ∀ i, A i → Word) (v : ∀ i, List (A i) → Word)
    (i : I) (l r : List (A i)) := pack (rows (c i) r) (pack (e i) (v i l))

namespace Time

/-- Controlled left fold. Each pass has its own derived machine and clock;
the accumulator bound is required on every prefix, not just the result. -/
theorem scan (c : ∀ i, A i → Word) (xs : ∀ i, List (A i)) (v : ∀ i, List (A i) → Word)
    (input : Time e (fun i => rows (c i) (xs i))) (base : Time e (fun i => v i []))
    (step : Time (Cursor.args (xs := xs) e c v) (Cursor.after v))
    {m : I → Nat} (cap : Small e m) (bound : ∀ i l r, xs i = l++r → (v i l).length ≤ m i) :
    Time e (fun i => v i (xs i)) := by
  let a := fun u : Cursor xs => frame e c v u.i u.pre (u.a::u.rest)
  let d := fun u : Cursor xs => frame e c v u.i (u.pre++[u.a]) u.rest
  have body : Time a d := by
    have h : Time a (fun u => pack (pack (c u.i u.a) (rows (c u.i) u.rest))
      (pack (e u.i) (v u.i u.pre))) := .id _
    have y := h.snd.fst.pair (h.fst.fst.pair h.snd.snd)
    exact h.fst.snd.pair (h.snd.fst.pair (y.trans step))
  have start : Time e (fun i => frame e c v i [] (xs i)) :=
    input.pair ((Time.id _).pair base)
  have len := input.size.le (b := fun i => (xs i).length) (fun _ => rows.lower ..)
  have size := (((Small.const e 2).mul input.size).add
    ((Small.const e 2).mul (.input e))).add (cap.add (.const e 2))
  have finish : Time e (fun i => pack [] (pack (e i) (v i (xs i)))) := by
    apply start.loop body size len _ (fun _ => rfl)
    intro i
    suffices ∀ l r, xs i = l++r → Passes a d
        (2*(rows (c i) (xs i)).length + 2*(e i).length + (m i+2))
        (frame e c v i l r) (pack [] (pack (e i) (v i (xs i)))) r.length from
      this [] (xs i) rfl
    intro l r
    induction r generalizing l with
    | nil =>
      intro h
      rw [List.append_nil] at h
      rw [← h]
      exact .nil
    | cons x r ih =>
      intro h
      refine Passes.cons (a := a) (d := d) ⟨i,l,x,r,h⟩ ?_ ?_ (ih (l++[x]) (by simpa using h))
      · simp only [a,frame,pack_bit,rows.empty,List.isEmpty_cons,Bool.not_false]
      · have b := bound i l _ h
        change (pack (rows (c i) (x::r)) (pack (e i) (v i l))).length ≤ _
        rw [h,rows.append,List.length_append,pack_size,pack_size]
        omega
  exact finish.snd.snd

theorem reverse (input : Time e (fun i => rows (c i) (xs i))) :
    Time e (fun i => rows (c i) (xs i).reverse) := by
  refine scan c xs (fun i l => rows (c i) l.reverse) input (.const e []) ?_ input.size ?_
  · let f := Cursor.args (xs := xs) e c (fun i l => rows (c i) l.reverse)
    have t : Time f (fun r => pack (e r.i)
        (pack (c r.i r.a) (rows (c r.i) r.pre.reverse))) := .id _
    exact (t.snd.fst.pair t.snd.snd).eq (fun r => by simp [Cursor.after,rows])
  · intro i l r h
    rw [rows.rev,h,rows.append,List.length_append]; omega

/-- Uniform code for all items, including the work of the inner program
on the original input and the item. Its clock also bounds output growth. -/
theorem collect (c : ∀ i, A i → Word) (xs : ∀ i, List (A i)) (f : ∀ i, A i → Word)
    (input : Time e (fun i => rows (c i) (xs i)))
    (body : Time (fun r : Sigma A => pack (e r.1) (c r.1 r.2)) (fun r => f r.1 r.2)) :
    Time e (fun i => (xs i).flatMap (f i)) := by
  obtain ⟨p,sz⟩ := body.size
  let width := fun i => 2*(e i).length + 1 + (rows (c i) (xs i)).length
  have small : Small e width :=
    (((Small.const e 2).mul (.input e)).add (.const e 1)).add input.size
  refine scan c xs (fun i l => l.flatMap (f i)) input (.const e []) ?_
    (input.size.mul (small.bind p)) ?_
  · let g := Cursor.args (xs := xs) e c (fun i l => l.flatMap (f i))
    have t : Time g (fun r => pack (e r.i)
        (pack (c r.i r.a) (r.pre.flatMap (f r.i)))) := .id _
    have u := body.pull (fun r : Cursor xs => ⟨r.i,r.a⟩)
    exact (t.snd.snd.cat ((t.fst.pair t.snd.fst).trans u)).eq
      (fun r => by simp [Cursor.after])
  · intro i l r h
    have len : l.length ≤ (rows (c i) (xs i)).length :=
      Nat.le_trans (by rw [h,List.length_append]; omega : l.length ≤ (xs i).length)
        (rows.lower ..)
    have bound (z : List (A i)) (inc : z ⊆ xs i) :
        (z.flatMap (f i)).length ≤ z.length * p.eval (width i) := by
      induction z with
      | nil => simp
      | cons a z ih =>
        have m := rows.item (c i) (inc (by simp : a ∈ a::z))
        have s : (f i a).length ≤ p.eval (pack (e i) (c i a)).length := sz ⟨i,a⟩
        have t := Nat.le_trans s (p.mono (show (pack (e i) (c i a)).length ≤ width i by
          rw [pack_size]; exact Nat.add_le_add_left m _))
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add (ih (fun _ k => inc (List.mem_cons_of_mem _ k))) t
    exact Nat.le_trans (bound l (by rw [h]; exact List.subset_append_left ..))
      (Nat.mul_le_mul_right _ len)

theorem mapping {B : I → Type} (c : ∀ i, A i → Word) (k : ∀ i, B i → Word)
    (xs : ∀ i, List (A i)) (f : ∀ i, A i → B i) (input : Time e (fun i => rows (c i) (xs i)))
    (body : Time (fun r : Sigma A => pack (e r.1) (c r.1 r.2)) (fun r => k r.1 (f r.1 r.2))) :
    Time e (fun i => rows (k i) ((xs i).map (f i))) :=
  (collect c xs (fun i a => pack (k i (f i a)) []) input (body.pair (.const _ []))).eq
    (fun _ => by rw [rows.map,rows.flat])

theorem gather {B : I → Type} (c : ∀ i, A i → Word) (k : ∀ i, B i → Word)
    (xs : ∀ i, List (A i)) (f : ∀ i, A i → List (B i)) (input : Time e (fun i => rows (c i) (xs i)))
    (body : Time (fun r : Sigma A => pack (e r.1) (c r.1 r.2))
      (fun r => rows (k r.1) (f r.1 r.2))) :
    Time e (fun i => rows (k i) ((xs i).flatMap (f i))) :=
  (collect c xs (fun i a => rows (k i) (f i a)) input body).eq (fun _ => (rows.flatMap ..).symm)

#print axioms scan
#print axioms collect
#print axioms mapping
#print axioms gather
end Time
end Exchange.FixedCeiling.BitMachine
