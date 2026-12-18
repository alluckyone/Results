import BitTests

namespace Exchange.FixedCeiling.BitMachine

variable {I : Type} {e : I → Word} {A : I → Type} {c : ∀ i, A i → Word}
  {n : I → Nat} {xs ys : ∀ i, List (A i)} {α : Type}

namespace Time

theorem is {x y : ∀ i, A i} (inj : ∀ i, Faithful (c i)) [∀ i, DecidableEq (A i)]
    (a : Time e (fun i => c i (x i))) (b : Time e (fun i => c i (y i))) :
    Time e (fun i => truth (decide (x i = y i))) := by
  apply (a.equal b).eq
  intro i
  have h : c i (x i) = c i (y i) ↔ x i = y i := ⟨inj i,congrArg _⟩
  simp [h]

theorem append (a : Time e (fun i => rows (c i) (xs i))) (b : Time e (fun i => rows (c i) (ys i))) :
    Time e (fun i => rows (c i) (xs i ++ ys i)) := (a.cat b).eq (fun _ => (rows.append ..).symm)

theorem copies (d : Nat) {x : ∀ i, A i} (a : Time e (fun i => c i (x i))) :
    Time e (fun i => rows (c i) (List.replicate d (x i))) := by
  induction d with
  | zero => exact .const _ []
  | succ d ih => exact (a.pair ih).eq (fun _ => by rw [List.replicate_succ,rows])

/-- Fixed finite tables (alphabet, blocks, ceiling). Even the code
specialized to one entry must be uniform in the unbounded input. -/
theorem fixedMap (xs : List α) (c : ∀ i, A i → Word) (f : ∀ i, α → A i)
    (h : ∀ a, Time e (fun i => c i (f i a))) :
    Time e (fun i => rows (c i) (xs.map (f i))) := by
  induction xs with
  | nil => exact .const _ []
  | cons a xs ih => exact (h a).pair ih

theorem fixedGather (xs : List α) (c : ∀ i, A i → Word) (f : ∀ i, α → List (A i))
    (h : ∀ a, Time e (fun i => rows (c i) (f i a))) :
    Time e (fun i => rows (c i) (xs.flatMap (f i))) := by
  induction xs with
  | nil => exact .const _ []
  | cons a xs ih => exact (h a).append ih

theorem fixedFilterMap (xs : List α) (c : ∀ i, A i → Word) (f : ∀ i, α → A i)
    (test : I → α → Bool) (t : ∀ a, Time e (fun i => truth (test i a)))
    (h : ∀ a, Time e (fun i => c i (f i a))) :
    Time e (fun i => rows (c i) ((xs.filter (test i)).map (f i))) := by
  induction xs with
  | nil => exact .const _ []
  | cons a xs ih =>
    apply ((t a).select ((h a).pair ih) ih).eq
    intro i
    rw [List.filter_cons]
    split <;> rfl

theorem countIndices {f : ∀ i, Fin (n i) → A i}
    (h : Time e (fun i => rows (c i) ((Exchange.indices (n i)).map (f i)))) :
    Time e (fun i => num (n i)) :=
  h.length.eq (fun _ => by simp [Exchange.indices])

theorem atIndex {f : ∀ i, Fin (n i) → A i} {j : ∀ i, Fin (n i)}
    (h : Time e (fun i => rows (c i) ((Exchange.indices (n i)).map (f i))))
    (index : Time e (fun i => num (j i).val)) :
    Time e (fun i => c i (f i (j i))) := by
  apply (h.get index (fun i => by simp [Exchange.indices])).eq
  intro i
  simp [Exchange.indices]

theorem unary (a : Time e (fun i => num (n i))) :
    Time e (fun i => Codec.unary.bits (n i)) := by
  have h : Time e (fun i => List.replicate (n i) true) := by
    refine iterations (z := fun _ j => List.replicate j true) a (.const _ []) ?_ a.num_size ?_
    · exact ((Time.id _).cons true).eq (fun _ => List.replicate_succ.symm)
    · intro i j lt
      rw [List.length_replicate]; exact Nat.le_of_lt lt
  exact h.cat (.const _ [false])

theorem bit {b : I → Bool} (h : Time e (fun i => truth (b i))) :
    Time e (fun i => [b i]) :=
  (h.select (.const _ [true]) (.const _ [false])).eq (fun i => by cases b i <;> rfl)

private theorem many {u : α → Word} (a : Codec α) {xs : I → List α}
    (h : Time e (fun i => rows u (xs i))) (item : Time u a.bits) :
    Time e (fun i => a.many.bits (xs i)) := by
  have t := collect (A := fun _ => α) (fun _ => u) xs (fun _ x => true::a.bits x) h
    (((arg e (A := fun _ => α) (fun _ => u)).trans
      (item.pull (fun z : (_ : I) × α => z.2))).cons true)
  apply (t.cat (.const _ [false])).eq
  intro i
  induction xs i with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.append_assoc,ih]
    rfl

theorem packet : Time instanceBits Codec.packet.bits := by
  have p : Time edge (fun x => pack (vertex x.1) (vertex x.2)) := .id _
  have b : Time edge Codec.edge.bits := p.fst.cat p.snd
  have h := Time.id instanceBits
  exact (many Codec.vertex h.fst (.id _)).cat ((many Codec.edge h.snd.fst b).cat
    ((many Codec.edge h.snd.snd.fst b).cat
      ((many Codec.edge h.snd.snd.snd.fst b).cat (many Codec.edge h.snd.snd.snd.snd b))))

end Time

def symbol {n : Nat} (i : Fin n) := num i.val
def letters {n q : Nat} (s : Vector (Fin q) n) := rows symbol s.toList
def sourceBits {q : Nat} {H : WordCNF.Digraph q} (s : Source H) :=
  pack (letters s.start) (letters s.target)

namespace Time
variable {q : Nat} {s : ∀ i, Vector (Fin q) (n i)}

theorem vectorLength (h : Time e (fun i => letters (s i))) : Time e (fun i => num (n i)) :=
  h.length.eq (fun _ => by rw [Vector.length_toList])

theorem readLetter (h : Time e (fun i => letters (s i))) {j : ∀ i, Fin (n i)}
    (u : Time e (fun i => num (j i).val)) :
    Time e (fun i => num ((s i).get (j i)).val) := by
  have valid (i) : (j i).val < (s i).toList.length := by rw [Vector.length_toList]; exact (j i).isLt
  apply (h.get u valid).eq
  intro i
  rw [Vector.getElem_toList]
  rfl

#print axioms unary
#print axioms packet
#print axioms readLetter
end Time
end Exchange.FixedCeiling.BitMachine
