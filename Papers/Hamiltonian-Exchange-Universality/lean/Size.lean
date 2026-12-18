import Components

namespace Exchange

def Size (α : Type) (n : Nat) :=
  ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = n

namespace Size
variable {α β : Type} {m n : Nat}

theorem unique (a : Size α m) (b : Size α n) : m = n := by
  obtain ⟨xs,d,h,rfl⟩ := a
  obtain ⟨ys,e,g,rfl⟩ := b
  exact Nat.le_antisymm (lower_card d (fun x _ => g x)) (lower_card e (fun x _ => h x))

theorem fin (n : Nat) : Size (Fin n) n :=
  ⟨indices n,distinct_indices n,listed,by simp [indices]⟩

theorem bool : Size Bool 2 := ⟨[false,true],by decide⟩

theorem map (a : Size α n) (f : α → β) (g : β → α) (l : ∀ x, g (f x) = x)
    (r : ∀ y, f (g y) = y) : Size β n := by
  obtain ⟨xs,d,h,rfl⟩ := a
  exact ⟨xs.map f,distinct_map (fun x y e => by simpa only [l] using congrArg g e) d,
    fun y => List.mem_map.mpr ⟨g y,h _,r y⟩,List.length_map _⟩

theorem sum (a : Size α m) (b : Size β n) : Size (α ⊕ β) (m+n) := by
  obtain ⟨xs,d,h,rfl⟩ := a
  obtain ⟨ys,e,g,rfl⟩ := b
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr,?_,?_,by simp⟩
  · apply List.pairwise_append.mpr
    refine ⟨distinct_map (fun _ _ => Sum.inl.inj) d,distinct_map (fun _ _ => Sum.inr.inj) e,?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp
  · rintro (x|y) <;> simp [h,g]

theorem sigma {f : α → Type} (xs : List α) (d : xs.Nodup) (h : ∀ x, x ∈ xs)
    (w : α → Nat) (each : ∀ x, Size (f x) (w x)) : Size (Sigma f) (xs.map w).sum := by
  let row (x) := (each x).choose
  let entries (x) := (row x).map (Sigma.mk x)
  have key {i : α} {p : Sigma f} (m : p ∈ entries i) : p.1 = i := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m; rfl
  refine ⟨xs.flatMap entries,?_,?_,?_⟩
  · clear h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp d
      rw [List.flatMap_cons]
      apply List.pairwise_append.mpr
      refine ⟨distinct_map (fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2)
        (each x).choose_spec.1,ih b,?_⟩
      intro u m v n e
      obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp n
      subst v
      exact a (((key r).symm.trans (key m)) ▸ hi)
  · rintro ⟨x,u⟩
    exact List.mem_flatMap.mpr ⟨x,h x,List.mem_map.mpr ⟨u,(each x).choose_spec.2.1 _,rfl⟩⟩
  · rw [List.length_flatMap]
    have eq : (fun x => (entries x).length) = w := by
      funext x
      exact (List.length_map _).trans (each x).choose_spec.2.2
    rw [eq]

theorem prod (a : Size α m) (b : Size β n) : Size (α × β) (m*n) := by
  obtain ⟨xs,d,h,rfl⟩ := a
  have e : (xs.map fun _ => n).sum = xs.length*n := by
    clear d h
    induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]
  rw [← e]
  exact (sigma (f := fun _ => β) xs d h _ (fun _ => b)).map (fun p => (p.1,p.2))
    (fun p => ⟨p.1,p.2⟩) (fun _ => rfl) (fun _ => rfl)

end Size
namespace Network
open Options Blocks
variable {ι : Type} (G : Network ι) {p : Nat}

private theorem positions : Size G.Pos G.formula.vars.length := by
  have n := Size.sigma (f := fun j => Fin (G.width j+1)) (indices (G.m+1)) (distinct_indices _)
    listed (fun j => G.width j+1) (fun j => Size.fin _)
  have e : G.formula.vars.length = ((indices (G.m+1)).map (fun j => G.width j+1)).sum := by
    rw [CNF.vars,formula,List.length_flatMap,List.map_map]
    simp only [Function.comp_def,clause,indices,List.length_map,List.length_ofFn]
  rw [e]; exact n

theorem pin_size (n : Nat) : Size (Pin n) (3*n+2) := by
  rw [show 3*n+2 = (n+1)*2+n by omega]
  refine (((Size.fin (n+1)).prod Size.bool).sum (Size.fin n)).map
    (Sum.elim (fun b => .box b.1 b.2) Pin.joint)
    (fun u => match u with | .box i b => .inl (i,b) | .joint j => .inr j) ?_ ?_
  · rintro (⟨_,_⟩|_) <;> rfl
  · rintro (⟨_,_⟩|_) <;> rfl

theorem wires (v : Size ι p) : Size G.Socket (6*G.formula.vars.length-p) := by
  obtain ⟨xs,d,h,rfl⟩ := v
  have boxes : Size (Box G.size) (G.formula.vars.length*2) :=
    (G.positions.prod Size.bool).map G.box G.loc G.locate G.place
  have e := boxes.unique (Size.sigma (f := fun i => Fin (G.size i+1)) xs d h
    (fun i => G.size i+1) (fun _ => Size.fin _))
  have l : (xs.map (fun i => 3*G.size i+2)).sum + xs.length =
      3*(xs.map (fun i => G.size i+1)).sum := by
    clear h d e
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  rw [show 6*G.formula.vars.length-xs.length = (xs.map (fun i => 3*G.size i+2)).sum by omega]
  exact Size.sigma xs d h _ (fun _ => pin_size _)

theorem slots (v : Size ι p) {s : Nat} (hs : 0 < s) :
    Size (G.Slot s) (s*(6*G.formula.vars.length-p)) := by
  rw [Nat.mul_comm]
  have n : Size (Stage s) s := by
    unfold Stage; rw [Nat.sub_add_cancel hs]; exact Size.fin _
  exact (G.wires v).prod n

def graphOrder (s n : Nat) := Size {v : G.Node s // G.vertex v} n

private def assemble (s : Nat) : G.Port ⊕ G.Slot s × Fin (order s) → {v : G.Node s // G.vertex v}
  | .inl u => ⟨.inl u,trivial⟩
  | .inr (j,v) => ⟨.inr (j,v.val),v.isLt⟩

private def unpack (s : Nat) : {v : G.Node s // G.vertex v} → G.Port ⊕ G.Slot s × Fin (order s)
  | ⟨.inl u,_⟩ => .inl u
  | ⟨.inr (j,v),h⟩ => .inr (j,⟨v,h⟩)

theorem graph_order (v : Size ι p) (s : Nat) :
    G.graphOrder s ((if s = 0 then 4 else 6*s+2)*(6*G.formula.vars.length-p)) := by
  have a := G.wires v
  have ports : Size G.Port ((6*G.formula.vars.length-p)*2) := by
    refine (a.prod Size.bool).map (fun (w,b) => if b then G.output w else G.input w)
      (fun u => match u with
        | ⟨i,.inl w⟩ => (⟨i,w⟩,false)
        | ⟨i,.inr w⟩ => (⟨i,w⟩,true)) ?_ ?_
    · rintro ⟨⟨i,w⟩,(_|_)⟩ <;> rfl
    · rintro ⟨i,w|w⟩ <;> rfl
  have nodes := ports.sum ((a.prod (Size.fin (s-1+1))).prod (Size.fin (order s)))
  have count (w : Nat) :
      (if s = 0 then 4 else 6*s+2)*w = w*2 + w*(s-1+1)*order s := by
    by_cases z : s = 0
    · subst s; simp [order]; omega
    · rw [order,if_neg z,if_neg z,Nat.sub_add_cancel (by omega)]
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm s w,Nat.mul_comm 6]; omega
  rw [count]
  apply nodes.map (G.assemble s) (G.unpack s)
  · rintro (u|⟨v,⟨i,hi⟩⟩) <;> rfl
  · rintro ⟨u|⟨j,v⟩,h⟩ <;> rfl

#print axioms wires
#print axioms slots
#print axioms graph_order
end Network
end Exchange
