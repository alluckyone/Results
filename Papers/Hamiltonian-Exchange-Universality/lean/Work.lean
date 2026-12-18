import Wiring

namespace Exchange

/-- Word-table cost semantics. A tick is a bounded record operation or
one scan step, not a Lean reduction. Counters instrument the algorithm;
they are not themselves input or output records. -/
structure Work (α : Type) where
  out : α
  time : Nat

namespace Work
variable {α β : Type} {a b : Nat}

theorem sum_bound_mem (xs : List α) (f : α → Nat) (h : ∀ x ∈ xs, f x ≤ b) :
    (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [List.forall_mem_cons] at h
    exact Nat.add_le_add (ih h.2) h.1

theorem sum_bound (xs : List α) (f : α → Nat) (h : ∀ x, f x ≤ b) :
    (xs.map f).sum ≤ xs.length*b := sum_bound_mem xs f (fun x _ => h x)

/-- The bound on an intermediate stream covers both work and length. -/
def Bounded (u : Work (List α)) (a : Nat) := u.time ≤ a ∧ u.out.length ≤ a

theorem Bounded.weaken {u : Work (List α)} (p : u.Bounded a) (h : a ≤ b) :
    u.Bounded b := ⟨Nat.le_trans p.1 h,Nat.le_trans p.2 h⟩

/-- Emission of fixed records, a range, or a repetition of a record. -/
def emit (xs : List α) : Work (List α) := ⟨xs,xs.length+1⟩

theorem emitted (xs : List α) : (emit xs).Bounded (xs.length+1) :=
  ⟨Nat.le_refl _,Nat.le_succ _⟩

theorem range (n : Nat) : (emit (indices n)).Bounded (n+1) := by
  simpa only [indices,List.length_ofFn] using emitted (indices n)

/- `paint` and `keep` use only fixed-width record expressions. Calls
with inner loops instead use `gather`, which accumulates every bill. -/
def paint (xs : Work (List α)) (f : α → β) : Work (List β) :=
  ⟨xs.out.map f,xs.time + xs.out.length + 1⟩

def keep (xs : Work (List α)) (f : α → Bool) : Work (List α) :=
  ⟨xs.out.filter f,xs.time + xs.out.length + 1⟩

def join (xs ys : Work (List α)) : Work (List α) :=
  ⟨xs.out ++ ys.out,xs.time + ys.time + xs.out.length + 1⟩

def gather (xs : Work (List α)) (f : α → Work (List β)) : Work (List β) :=
  let ys := xs.out.map f
  ⟨ys.flatMap Work.out, xs.time + (ys.map (fun y => y.time + y.out.length + 1)).sum + 1⟩

@[simp] theorem gather_out (xs : Work (List α)) (f : α → Work (List β)) :
    (xs.gather f).out = xs.out.flatMap (fun x => (f x).out) := by
  simp only [gather,List.flatMap_map]

def scanCost (a : Nat) := 2*a+1
def joinCost (a b : Nat) := 2*a+b+1
def loopCost (a b : Nat) := a + a*(2*b+1) + 1

namespace Bounded
variable {xs ys : Work (List α)}

theorem paint (h : xs.Bounded a) (f : α → β) : (xs.paint f).Bounded (scanCost a) := by
  unfold Bounded at h
  simp only [Bounded,Work.paint,scanCost,List.length_map]; omega

theorem keep (h : xs.Bounded a) (f : α → Bool) : (xs.keep f).Bounded (scanCost a) := by
  have := List.length_filter_le f xs.out
  unfold Bounded at h
  simp only [Bounded,Work.keep,scanCost]; omega

theorem join (h : xs.Bounded a) (g : ys.Bounded b) : (xs.join ys).Bounded (joinCost a b) := by
  unfold Bounded at h g
  simp only [Bounded,Work.join,joinCost,List.length_append]; omega

theorem gather (h : xs.Bounded a) {f : α → Work (List β)}
    (g : ∀ x, (f x).Bounded b) : (xs.gather f).Bounded (loopCost a b) := by
  have p := sum_bound xs.out (fun x => (f x).time + (f x).out.length + 1)
    (b := 2*b+1) (fun x => by have := g x; unfold Bounded at this; dsimp; omega)
  have q := sum_bound xs.out (fun x => (f x).out.length) (fun x => (g x).2)
  have := Nat.mul_le_mul_right (2*b+1) h.2
  have := Nat.mul_le_mul h.2 (show b ≤ 2*b+1 by omega)
  have := h.1
  simp only [Bounded,Work.gather,List.length_flatMap,List.map_map,Function.comp_def,loopCost]
  omega

end Bounded

/-- Scan the already normalized tail once to decide whether to prepend. -/
def unique [DecidableEq α] : List α → Work (List α)
  | [] => ⟨[],1⟩
  | x::xs =>
    let ys := unique xs
    ⟨if x ∈ ys.out then ys.out else x::ys.out,ys.time + ys.out.length + 1⟩

theorem normalized [DecidableEq α] (xs : List α) :
    (unique xs).out.Nodup ∧ (∀ y, y ∈ (unique xs).out ↔ y ∈ xs) ∧
    (unique xs).out.length ≤ xs.length ∧ (unique xs).time ≤ (xs.length+1)*(xs.length+1) := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    obtain ⟨d,m,l,t⟩ := ih
    simp only [unique,List.length_cons]
    have cost : (unique xs).time + (unique xs).out.length + 1 ≤
        (xs.length+1+1)*(xs.length+1+1) := by
      rw [Nat.succ_mul,Nat.mul_succ]; omega
    by_cases e : x ∈ (unique xs).out
    · rw [if_pos e]
      refine ⟨d,fun y => ?_,by omega,cost⟩
      rw [List.mem_cons,← m]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ e) id⟩
    · rw [if_neg e]
      exact ⟨List.nodup_cons.mpr ⟨e,d⟩,by simp only [List.mem_cons,m,implies_true],
        by simp [l],cost⟩

def normalize [DecidableEq α] (xs : Work (List α)) : Work (List α) :=
  let ys := unique xs.out
  ⟨ys.out,xs.time + ys.time + 1⟩

def uniqueCost (a : Nat) := a + (a+1)*(a+1) + 1

theorem Bounded.normalize [DecidableEq α] {xs : Work (List α)} (h : xs.Bounded a) :
    xs.normalize.Bounded (uniqueCost a) := by
  obtain ⟨_,_,l,t⟩ := normalized xs.out
  have l' : xs.out.length + 1 ≤ a + 1 := Nat.succ_le_succ h.2
  have := Nat.mul_le_mul l' l'
  unfold Bounded at h
  simp only [Bounded,Work.normalize,uniqueCost]; omega

@[simp] theorem mem_normalize [DecidableEq α] (xs : Work (List α)) (x : α) :
    x ∈ xs.normalize.out ↔ x ∈ xs.out := (normalized xs.out).2.1 x

theorem nodup [DecidableEq α] (xs : Work (List α)) : xs.normalize.out.Nodup :=
  (normalized xs.out).1

theorem normal_length [DecidableEq α] (xs : Work (List α)) :
    xs.normalize.out.length ≤ xs.out.length := (normalized xs.out).2.2.1

private def unpack {n : Nat} {γ : Fin n → Type} (i : Fin n) (p : (j : Fin n) × Work (γ j))
    (e : p.1 = i) : γ i := e ▸ p.2.out

private theorem unpack_hit {n : Nat} {γ : Fin n → Type} (i : Fin n)
    (p : (j : Fin n) × Work (γ j)) (e : p.1 = i) (x : Work (γ i)) (h : p = ⟨i,x⟩) :
    unpack i p e = x.out := by subst p; rfl

/-- Eager random-access tabulation, also for rows of different types.
The equality transport has no runtime payload. -/
def cache {n : Nat} {γ : Fin n → Type} (f : ∀ i, Work (γ i)) : Work (∀ i, γ i) :=
  let xs := (indices n).map fun i => (⟨i,f i⟩ : (i : Fin n) × Work (γ i))
  let table := xs.toArray
  let read (i : Fin n) := table[i.val]'(by simp [table,xs,indices])
  have key (i : Fin n) : (read i).1 = i := by simp [read,table,xs,indices]
  ⟨fun i => unpack i (read i) (key i), (xs.map (fun z => z.2.time)).sum + 3*n + 1⟩

@[simp] theorem cached {n : Nat} {γ : Fin n → Type} (f : ∀ i, Work (γ i)) (i : Fin n) :
    (cache f).out i = (f i).out := by
  unfold cache
  apply unpack_hit
  simp only [List.getElem_toArray,List.getElem_map,indices,List.getElem_ofFn]
  apply congrArg (fun j => (⟨j,f j⟩ : (i : Fin n) × Work (γ i)))
  simp

theorem cache_time {n : Nat} {γ : Fin n → Type} {f : ∀ i, Work (γ i)}
    (h : ∀ i, (f i).time ≤ b) : (cache f).time ≤ n*(b+3)+1 := by
  have t := sum_bound (indices n) (fun i => (f i).time) h
  simp only [cache,List.map_map,Function.comp_def,indices,List.length_ofFn] at t ⊢
  rw [Nat.mul_add,Nat.mul_comm n 3]; omega

#print axioms normalized
#print axioms Bounded.gather
#print axioms cached
#print axioms cache_time
end Work
end Exchange
