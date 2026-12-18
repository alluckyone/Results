import SiteGroups

namespace Exchange.WordCNF

section
variable {α : Type} {m : Nat} (f : Fin m → List α)

private def offset (j : Nat) := (((indices m).take j).flatMap f).length

private theorem prefix_step (i : Fin m) :
    ((indices m).take (i.val+1)).flatMap f = ((indices m).take i.val).flatMap f ++ f i := by
  rw [List.take_succ_eq_append_getElem (by simp [indices]),
    List.flatMap_append,List.flatMap_singleton]
  simp only [indices,List.getElem_ofFn]

private theorem total : offset f m = ((indices m).flatMap f).length := by
  rw [offset,List.take_of_length_le (by simp [indices])]

private theorem monotone {i j : Nat} (le : i ≤ j) : offset f i ≤ offset f j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [offset,offset,List.take_add,List.flatMap_append,List.length_append]
  exact Nat.le_add_right ..

private def contains (i : Fin m) (r : Nat) := offset f i.val ≤ r ∧ r < offset f (i.val+1)

/-- Use the row index, not equality of clauses: the same signed clause
may be printed many times. -/
private theorem locate {r : Nat} {a : α} (h : ((indices m).flatMap f)[r]? = some a) :
    ∃ i, contains f i r ∧ a ∈ f i := by
  have bound : r < offset f m := by
    rw [total]
    exact (List.getElem?_eq_some_iff.mp h).choose
  obtain ⟨j,hi,minimal⟩ := has_min (P := fun j => r < offset f j) bound
  have le := minimal m bound
  cases j with
  | zero => simp [offset] at hi
  | succ j =>
    let i : Fin m := ⟨j,le⟩
    have lo : offset f j ≤ r := Nat.le_of_not_gt (fun e => by have := minimal j e; omega)
    refine ⟨i,⟨lo,hi⟩,?_⟩
    have eq := congrArg (List.flatMap f) (List.take_append_drop (i.val+1) (indices m))
    rw [List.flatMap_append] at eq
    rw [← eq,List.getElem?_append_left hi,prefix_step f i,List.getElem?_append_right lo] at h
    exact List.mem_of_getElem? h

private def follows (l a b : Nat) := a = b ∨ a+1 = b ∨ (a+1 = l ∧ b = 0)

private theorem next_group (ne : ∀ i, f i ≠ []) {a b} {i j : Fin m}
    (x : contains f i a) (y : contains f j b) (h : follows (offset f m) a b) :
    follows m i.val j.val := by
  have strict {u v : Nat} (lt : u < v) (le : v ≤ m) : offset f u < offset f v := by
    let z : Fin m := ⟨u,Nat.lt_of_lt_of_le lt le⟩
    apply Nat.lt_of_lt_of_le _ (monotone f lt)
    change offset f u < offset f (z.val+1)
    unfold offset
    rw [prefix_step f z,List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (ne z))
  unfold contains at x y
  have ordered (ab : a ≤ b) : i.val ≤ j.val := by
    apply Nat.le_of_not_gt
    intro t
    have := monotone f (show j.val+1 ≤ i.val from t)
    omega
  rcases h with e|e|⟨e,d⟩
  · apply Or.inl
    apply Nat.le_antisymm (ordered (Nat.le_of_eq e))
    apply Nat.le_of_not_gt
    intro t
    have := monotone f (show i.val+1 ≤ j.val from t)
    omega
  · have c := ordered (by omega)
    have r : j.val ≤ i.val+1 := Nat.le_of_not_gt (fun t => by
      have := strict t (Nat.le_of_lt j.isLt); omega)
    unfold follows; omega
  · have c : m ≤ i.val+1 := Nat.le_of_not_gt (fun t => by
      have := strict t (Nat.le_refl _); omega)
    have r : j.val ≤ 0 := Nat.le_of_not_gt (fun t => by
      have := strict t (Nat.le_of_lt j.isLt); omega)
    exact .inr (.inr ⟨by omega,by omega⟩)

private theorem gap (i j : Fin m) (h : close i j ∨ follows m i.val j.val) :
    slot m i.val ≤ slot m j.val+2 ∧ slot m j.val ≤ slot m i.val+2 := by
  unfold close follows at h
  exact ⟨(layout i.isLt j.isLt).2.2 (by unfold Near; omega),
    (layout j.isLt i.isLt).2.2 (by unfold Near; omega)⟩

end

variable {n q k : Nat} {H : Digraph q} {t : Word n q} (G : Network (Var n q))

def column (x : Var n q) := slot (n+2) (home x).val

variable (hk : 1 ≤ k) (e : G.formula = repeated k H t)
include hk e

theorem neighbour_rows (s u : G.Pos)
    (next : u.1 = s.1 ∨ u.1 = Network.forward s.1) :
    column (G.lit s).1 ≤ column (G.lit u).1+6 ∧ column (G.lit u).1 ≤ column (G.lit s).1+6 := by
  let f := bundle H t k
  have seq : G.formula = (indices (n+2)).flatMap f := e.trans (bundles H t k)
  have find (o : G.Pos) : ∃ i, contains f i o.1.val ∧ close i (home (G.lit o).1) := by
    have row : ((indices (n+2)).flatMap f)[o.1.val]? = some (G.clause o.1) := by
      rw [← seq]
      simp only [Network.formula,indices,List.getElem?_map,List.getElem?_ofFn,dif_pos o.1.isLt]
      rfl
    obtain ⟨i,h,m⟩ := locate f row
    exact ⟨i,h,near_bundle H t k i (List.mem_flatMap.mpr ⟨_,m,
      List.mem_map_of_mem (List.mem_map_of_mem (listed o.2))⟩)⟩
  obtain ⟨i,a,r⟩ := find s
  obtain ⟨j,b,d⟩ := find u
  have h : follows (offset f (n+2)) s.1.val u.1.val := by
    rw [total,← seq,Network.formula,List.length_map,indices,List.length_ofFn]
    rcases next with h|h
    · exact .inl (congrArg Fin.val h.symm)
    · rw [h,Network.forward]
      split
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨by omega,rfl⟩)
  have := gap i j (.inr (next_group f (bundle_ne H t hk) a b h))
  have := gap _ _ (.inl r)
  have := gap _ _ (.inl d)
  unfold column
  omega

/-- The main wrap can cross a bundle boundary. Every other routing
operation stays in a row, and a fusion joint routes to itself. -/
theorem wire_span (w : G.Socket) :
    column w.1 ≤ column (G.wire w).1+6 ∧ column (G.wire w).1 ≤ column w.1+6 := by
  have route (a : G.Address) : (G.send a).1.1.1 = a.1.1.1 ∨
      (G.send a).1.1.1 = Network.forward a.1.1.1 := by
    rcases a with ⟨⟨o,(_|_)⟩,(_|_)⟩ <;> simp [Network.send,Network.roll,Network.undo,Network.splice]
    split <;> simp
  rcases w with ⟨i,⟨j,s⟩|j⟩
  · let p := G.loc ⟨i,j⟩
    let a : G.Address := (p,s)
    have src : (G.lit p.1).1 = i := by
      rw [← G.literal _ p.2,Prod.eta]
      unfold p
      rw [G.place]; rfl
    have dst : (G.lit (G.send a).1.1).1 = (G.wire ⟨i,.box j s⟩).1 :=
      congrArg Prod.fst (G.literal (G.send a).1.1 (G.send a).1.2).symm
    have span := neighbour_rows G hk e p.1 (G.send a).1.1 (route a)
    rw [src,dst] at span
    exact span
  · exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

#print axioms neighbour_rows
#print axioms wire_span
end Exchange.WordCNF
