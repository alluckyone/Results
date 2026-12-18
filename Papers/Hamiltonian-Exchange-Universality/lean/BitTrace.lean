import BitEvaluate

namespace Exchange.FixedCeiling.BitMachine.Eval

variable {A B : Type} {G : Graph} {n k m : Nat} {r : Table.View G A B}

private theorem budget_add (n i j : Nat) :
    budget n (i+j) = budget n i + budget n j := by
  unfold budget
  rw [Nat.add_mul,Nat.mul_add]

private theorem funds (j : Table.Job A B) (op : Table.Op A B) (cells : Nat)
    (h : G.frame j op ≤ cells) :
    budget n (cells-G.frame j op) + budget n j.load + budget n op.load + 256 ≤
      budget n cells := by
  have a : cells-G.frame j op+j.load+op.load+32 ≤ cells := by unfold Table.frame at *; omega
  have b := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (2*n+1) a)
  change budget n (_+32) ≤ budget n cells at b
  rw [budget_add,budget_add,budget_add] at b
  have c : 256 ≤ budget n 32 :=
    Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_right 32 (Nat.succ_pos _))
  omega

/-- Realize a successful bounded derivation above *any* continuation.
The budget pays for the live siblings and the reductions of their return
bits. It does not bound the number of loop passes. -/
theorem Fits.trace (fit : Fits r n) {fuel cells : Nat} {j : Table.Job A B} {b : Bool}
    (run : G.execute (r.step k) fuel cells j = some b)
    (ts : List Task) (bs : Word) (room : budget n cells + used ts bs ≤ m) :
    Path G k m (.call (r.read j)::ts) bs ts (b::bs) := by
  induction fuel generalizing cells j b ts bs with
  | zero => contradiction
  | succ fuel ih =>
    rw [Table.execute] at run
    split at run
    · rename_i h
      have money := funds (n := n) _ _ _ h
      have first := Path.call (G := G) (m := m) (ts := ts) (bs := bs) (r.step_eq k j).symm
        (by have := fit.cost j; omega)
      apply first.join
      generalize r.step k j = op at run money ⊢
      cases op with
      | ret u =>
        rw [Table.Op.eval] at run
        cases run
        exact Path.give (ts := ts) _ (by omega)
      | call a =>
        exact ih run ts bs (by omega)
      | fork both a c =>
        rw [Table.Op.eval] at run
        obtain ⟨u,hu,d⟩ := Option.bind_eq_some.mp run
        obtain ⟨v,hv,d⟩ := Option.bind_eq_some.mp d
        cases d
        rw [Table.Op.load,budget_add] at money
        have := fit.cost c
        have := cost_mix both
        have p := ih hu (.call (r.read c)::.mix both::ts) bs (by rw [pending,pending]; omega)
        have q := ih hv (.mix both::ts) (u::bs) (by rw [pending,result]; omega)
        exact (p.join q).join (Path.combine both u v (by omega))
      | three a c d =>
        rw [Table.Op.eval] at run
        obtain ⟨u,hu,y⟩ := Option.bind_eq_some.mp run
        obtain ⟨v,hv,y⟩ := Option.bind_eq_some.mp y
        obtain ⟨w,hw,y⟩ := Option.bind_eq_some.mp y
        cases y
        rw [Table.Op.load,budget_add,budget_add] at money
        have := fit.cost c
        have := fit.cost d
        have := cost_mix true
        let tail := Task.call (r.read d)::.mix true::ts
        have save : used tail bs ≤ budget n d.load + 50 + used ts bs := by
          unfold tail
          rw [pending,pending]; omega
        have p := ih hu (.call (r.read c)::.mix true::tail) bs (by rw [pending,pending]; omega)
        have q := ih hv (.mix true::tail) (u::bs) (by rw [pending,result]; omega)
        have z := (p.join q).join (Path.combine true u v (by omega))
        have t := ih hw (.mix true::ts) ((u && v)::bs) (by rw [pending,result]; omega)
        exact (z.join t).join (Path.combine true (u && v) w (by omega))
    · contradiction

abbrev Packet := Instance Label
def records (I : Packet) := I.graph.input I.start I.goal
def allowance (I : Packet) := budget (instanceBits I).length (Table.space (records I))
def firstJob (I : Packet) : Job := .search I.graph.es.length I.start I.goal

theorem fits (I : Packet) : Fits (I.graph.addresses I.start I.goal) (instanceBits I).length := by
  have h (x : Mask) (i : Fin x.length) := rows.item edge (List.get_mem x i)
  constructor
  · intro a
    change (vertex (I.graph.vs.get a)).length ≤ _
    have := rows.item vertex (List.get_mem I.graph.vs a)
    simp only [instanceBits,pack_size]; omega
  · rintro (i|i|i)
    · change (edge (I.graph.es.get i)).length ≤ _
      have := h I.graph.es i
      simp only [instanceBits,pack_size]; omega
    · change (edge (I.start.get i)).length ≤ _
      have := h I.start i
      simp only [instanceBits,pack_size]; omega
    · change (edge (I.goal.get i)).length ≤ _
      have := h I.goal i
      simp only [instanceBits,pack_size]; omega

theorem solve {I : Packet} {b : Bool} (h : I.solve k = some b) :
    Path I.graph k (allowance I) [.call (firstJob I)] [] [] [b] := by
  simp only [Instance.solve,Table.indexed,Table.storage,Nat.le_add_right,if_true,
    Nat.add_sub_cancel_left] at h
  have a := (fits I).trace (m := allowance I) h [] [] (Nat.le_refl _)
  have f (xs : List E) := Table.from_indices xs
  simp only [Table.View.read,List.map_map,Table.addresses,Function.comp_def,Sum.elim_inl,
    Sum.elim_inr,f] at a
  exact a

#print axioms Fits.trace
#print axioms solve
end Exchange.FixedCeiling.BitMachine.Eval
