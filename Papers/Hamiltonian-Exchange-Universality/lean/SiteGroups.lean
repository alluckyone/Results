import ClauseWriter

namespace Exchange.WordCNF
variable {n q k : Nat} (H : Digraph q) (t : Word n q)

/-- Give the two selector clauses their own final group. A variable
belongs to its own site, even in an occurrence written at a neighbour. -/
def home : Var n q → Fin (n+2)
  | .inl (.inl (i,_)) | .inl (.inr i) => i.castSucc
  | .inr _ => Fin.last (n+1)

abbrev close {m : Nat} (i j : Fin m) := i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

private def group (i : Fin (n+2)) : CNF (Var n q) :=
  Fin.lastCases (gates n q) (fun j => (site H t j).map Weighted.original) i

def bundle (k : Nat) (i : Fin (n+2)) := (group H t i).copies ((k+1)/2)

private theorem snoc (m : Nat) :
    indices (m+1) = (indices m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem (by simp [indices])
  intro i a _
  by_cases h : i < m
  · rw [List.getElem_append_left (by simpa [indices] using h)]
    simp only [indices,List.getElem_ofFn,List.getElem_map]
    rfl
  · simp only [indices,List.length_ofFn] at a
    obtain rfl : i = m := by omega
    rw [List.getElem_append_right (by simp [indices])]
    apply Fin.ext
    simp only [indices,List.getElem_ofFn,List.length_map,List.length_ofFn,Nat.sub_self,
      List.getElem_cons_zero,Fin.val_last]

theorem bundles (k : Nat) :
    repeated k H t = (indices (n+2)).flatMap (bundle H t k) := by
  have split : formula H t = (indices (n+2)).flatMap (group H t) := by
    rw [snoc (n+1),List.flatMap_append,List.flatMap_map]
    simp only [formula,body,List.map_flatMap,group,Fin.lastCases_castSucc,
      List.flatMap_cons,Fin.lastCases_last,List.flatMap_nil,List.append_nil]
  rw [repeated,split,CNF.copies,List.flatMap_assoc]
  rfl

theorem bundle_ne (hk : 1 ≤ k) (i : Fin (n+2)) : bundle H t k i ≠ [] := by
  have ne : group H t i ≠ [] := by
    cases i using Fin.lastCases <;> simp [group,gates,site]
  intro h
  apply ne
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c m
  have r : c ∈ bundle H t k i := (CNF.copies_mem _ (by omega) _ _).mpr m
  rw [h] at r
  contradiction

private theorem near_group (i : Fin (n+2)) :
    ∀ c ∈ group H t i, ∀ x ∈ c, close i (home x.1) := by
  cases i using Fin.lastCases with
  | last =>
    simp only [group,Fin.lastCases_last,gates,Weighted.block10,List.forall_mem_cons,
      List.not_mem_nil,false_implies,forall_const,and_true]
    simp [close,home]; omega
  | cast i =>
    simp only [group,Fin.lastCases_castSucc,List.forall_mem_map,Weighted.original,
      site,List.forall_mem_append,List.forall_mem_cons]
    constructor
    · simp [close,home]
    · split
      · simp only [row,List.forall_mem_cons,List.forall_mem_flatMap,List.forall_mem_map,
          List.not_mem_nil,false_implies,forall_const,and_true]
        simp [close,home,show i.val ≤ i.val+1+1 by omega]
      · simp

theorem near_bundle (k : Nat) (i : Fin (n+2)) {x} (h : x ∈ (bundle H t k i).vars) :
    close i (home x) := by
  obtain ⟨c,m,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d,p,r⟩ := List.mem_flatMap.mp m
  obtain rfl := (List.mem_replicate.mp r).2
  obtain ⟨z,b,rfl⟩ := List.mem_map.mp h
  exact near_group H t i _ p z b

private theorem group_length (i : Fin (n+2)) : (group H t i).length ≤ q*q+q+2 := by
  have len : (indices q).length = q := by simp [indices]
  have filtered (p) : ((indices q).filter p).length ≤ q :=
    Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq len)
  have pairs (j l : Fin (n+1)) : (row H j l).length ≤ q*q+1 := by
    rw [row,List.length_cons,List.length_flatMap]
    apply Nat.succ_le_succ
    refine Nat.le_trans (Work.sum_bound (indices q) _ (b := q) ?_)
      (Nat.mul_le_mul_right _ (Nat.le_of_eq len))
    intro a
    rw [List.length_map]
    exact filtered _
  cases i using Fin.lastCases with
  | last => simp [group,gates]
  | cast i =>
    rw [group,Fin.lastCases_castSucc,List.length_map,site,List.length_append,
      List.length_cons,List.length_map]
    have := filtered (· != t i)
    split
    · exact Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ this) (pairs ..)) (by omega)
    · simp only [List.length_nil]; omega

def groupLimit (q k : Nat) := (q*q+q+2)*((k+1)/2)*(q+3)

private theorem bundle_size (k : Nat) (i : Fin (n+2)) :
    (bundle H t k i).vars.length ≤ groupLimit q k := by
  have width := (clauses_time H t k).2
  rw [clauses_out,bundles] at width
  refine Nat.le_trans (CNF.literal_bound (φ := bundle H t k i) (w := q+3)
    (fun c m => width c (List.mem_flatMap.mpr ⟨i,listed _,m⟩))) (Nat.mul_le_mul_right _ ?_)
  rw [bundle,CNF.copies,List.length_flatMap]
  exact Nat.le_trans (Work.sum_bound _ _ (fun _ => Nat.le_of_eq List.length_replicate))
    (Nat.mul_le_mul_right _ (group_length H t i))

attribute [local instance 2000] instBEqOfDecidableEq

/-- At most three groups can contribute any occurrences of a given
variable, regardless of the length of either input word. -/
theorem occurrences (k : Nat) (x : Var n q) :
    (repeated k H t).vars.count x ≤ 3 * groupLimit q k := by
  let keep (i : Fin (n+2)) := decide (close i (home x))
  let names (i) := (bundle H t k i).vars
  have restrict (xs : List (Fin (n+2))) :
      (xs.flatMap names).count x = ((xs.filter keep).flatMap names).count x := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.filter_cons,List.flatMap_cons,List.count_append,ih]
      split
      · rw [List.flatMap_cons,List.count_append]
      · rename_i h
        have ne : x ∉ names i := fun m => h (decide_eq_true (near_bundle H t k i m))
        rw [List.count_eq_zero.mpr ne,Nat.zero_add]
  let xs := (indices (n+2)).filter keep
  have size : xs.length ≤ 3 := by
    let a := (home x).val
    have nodup : xs.Nodup := List.filter_sublist.nodup (distinct_indices _)
    rw [← List.length_map (f := Fin.val)]
    apply lower_card (ys := [a-1,a,a+1]) (distinct_map (fun _ _ => Fin.ext) nodup)
    intro j m
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp m
    have h : close i (home x) := of_decide_eq_true (List.mem_filter.mp e).2
    simp only [close] at h
    simp [a]; omega
  rw [bundles,CNF.vars,List.flatMap_assoc]
  change ((indices (n+2)).flatMap names).count x ≤ _
  rw [restrict]
  apply Nat.le_trans List.count_le_length
  rw [List.length_flatMap]
  exact Nat.le_trans (Work.sum_bound xs _ (bundle_size H t k)) (Nat.mul_le_mul_right _ size)

#print axioms bundles
#print axioms near_bundle
#print axioms occurrences
end Exchange.WordCNF
