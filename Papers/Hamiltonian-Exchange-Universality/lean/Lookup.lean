import Work
import FixedCeiling

namespace Exchange
open Work

namespace Work
variable {α : Type} {n q b : Nat}

def byVar (f : WordCNF.Var n q → Work α) : Work (WordCNF.Var n q → α) :=
  let cells := cache (fun i => cache (fun a => f (.inl (.inl (i,a)))))
  let flags := cache (fun i => f (.inl (.inr i)))
  let u := f (.inr false)
  let v := f (.inr true)
  ⟨fun
    | .inl (.inl (i,a)) => cells.out i a
    | .inl (.inr i) => flags.out i
    | .inr false => u.out
    | .inr true => v.out,
    cells.time + flags.time + u.time + v.time + 1⟩

@[simp] theorem var_hit (f : WordCNF.Var n q → Work α) (i) : (byVar f).out i = (f i).out := by
  rcases i with (⟨i,a⟩|i)|(_|_) <;> simp [byVar]

def varCost (l q b : Nat) := l*(q*(b+3)+1+3)+1 + (l*(b+3)+1) + b + b + 1

theorem var_time {f : WordCNF.Var n q → Work α} (h : ∀ i, (f i).time ≤ b) :
    (byVar f).time ≤ varCost (n+1) q b := by
  unfold byVar varCost
  refine Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_)
    (h _)) (h _))
  · exact cache_time (fun _ => cache_time (fun _ => h _))
  · exact cache_time (fun _ => h _)

variable {m : Nat} {w : Fin (m+1) → Nat}

def byPos (f : Occ m w × Bool → Work α) : Work (Occ m w × Bool → α) :=
  let t := cache (fun j : Fin (m+1) => cache (fun i : Fin (w j+1) =>
    let a := f (⟨j,i⟩,false)
    let b := f (⟨j,i⟩,true)
    (⟨(a.out,b.out),a.time+b.time+1⟩ : Work (α × α))))
  ⟨fun p => let x := t.out p.1.1 p.1.2; if p.2 then x.2 else x.1,t.time+1⟩

@[simp] theorem pos_hit (f : Occ m w × Bool → Work α) (p) : (byPos f).out p = (f p).out := by
  rcases p with ⟨⟨j,i⟩,(_|_)⟩ <;> simp [byPos]

def posCost (r d b : Nat) := r*(d*(b+b+1+3)+1+3)+1+1

theorem pos_time {f : Occ m w × Bool → Work α} (h : ∀ p, (f p).time ≤ b)
    {r d} (rows : m+1 ≤ r) (width : ∀ j, w j+1 ≤ d) :
    (byPos f).time ≤ posCost r d b := by
  unfold byPos posCost
  apply Nat.succ_le_succ
  apply Nat.le_trans (cache_time (b := d*(b+b+1+3)+1) ?_)
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ rows)
  intro j
  apply Nat.le_trans (cache_time (b := b+b+1) ?_)
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (width j))
  intro i
  exact Nat.succ_le_succ (Nat.add_le_add (h _) (h _))

/-- Search an array for a present key. Charge a whole pass even on an
early hit. Unlike a chosen inverse, this rank can be evaluated. -/
def rank [DecidableEq α] (xs : Array α) (x : α) (hx : x ∈ xs) : Work (Fin xs.size) :=
  ⟨⟨xs.findIdx (fun y => decide (y = x)),
    Array.findIdx_lt_size.mpr ⟨x,hx,by simp⟩⟩,xs.size+1⟩

theorem rank_hit [DecidableEq α] (xs : Array α) (x : α) (hx : x ∈ xs) :
    xs[(rank xs x hx).out.val] = x :=
  of_decide_eq_true (Array.findIdx_getElem (p := fun y => decide (y = x))
    (w := (rank xs x hx).out.isLt))

end Work

namespace Network

def passes (m : Nat) (w : Fin (m+1) → Nat) : Work (List (Occ m w × Bool)) :=
  let xs : Work (List (Occ m w)) := (emit (indices (m+1))).gather fun j =>
    (emit (indices (w j+1))).paint (fun i => (⟨j,i⟩ : Occ m w))
  (xs.paint (·,false)).join (xs.paint (·,true))

theorem passes_all (m : Nat) (w : Fin (m+1) → Nat) :
    (passes m w).out.Nodup ∧ ∀ x, x ∈ (passes m w).out := by
  have h := scan_positions m w
  simp only [passes,join,paint,gather_out,emit]
  constructor
  · refine List.pairwise_append.mpr
      ⟨distinct_map (fun _ _ e => (Prod.mk.inj e).1) h.1,
       distinct_map (fun _ _ e => (Prod.mk.inj e).1) h.1,?_⟩
    intro x a y b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    simp
  · rintro ⟨o,(_|_)⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (h.2 o))
    · exact List.mem_append_right _ (List.mem_map_of_mem (h.2 o))

def passCost (r d : Nat) :=
  let t := scanCost (loopCost (r+1) (scanCost (d+1)))
  joinCost t t

theorem passes_time {m r d : Nat} {w : Fin (m+1) → Nat}
    (rows : m+1 ≤ r) (width : ∀ j, w j+1 ≤ d) :
    (passes m w).Bounded (passCost r d) := by
  have a := (Work.range _).weaken (Nat.succ_le_succ rows)
  have b (j) := (Work.range _).weaken (Nat.succ_le_succ (width j))
  unfold passes passCost
  apply Bounded.join <;> apply Bounded.paint <;> apply a.gather <;>
    exact fun j => (b j).paint _

#print axioms Work.rank_hit
#print axioms Work.var_time
#print axioms Work.pos_time
#print axioms passes_all
#print axioms passes_time
end Network
end Exchange
