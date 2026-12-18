import Work
import WordCNF

namespace Exchange

theorem CNF.literal_bound {ι : Type} {φ : CNF ι} {w : Nat} (h : ∀ c ∈ φ, c.length ≤ w) :
    φ.vars.length ≤ φ.length*w := by
  simp only [CNF.vars,List.length_flatMap,List.length_map]
  exact Work.sum_bound_mem φ List.length h

namespace WordCNF
open Work
variable {n q : Nat} (H : Digraph q) (t : Word n q)

private def pairs (i j : Fin (n+1)) : Work (CNF (Core n q)) :=
  (emit [[(.inr j,false),(.inr i,true)]]).join <|
    (emit (indices q)).gather fun a =>
      ((emit (indices q)).keep (fun b => !H a b)).paint fun b =>
        [(.inl (i,a),false),(.inl (j,b),false)]

private def localRows (i : Fin (n+1)) : Work (CNF (Core n q)) :=
  let letters := (emit (indices q)).paint (fun a => ((Sum.inl (i,a) : Core n q),true))
  let first := (⟨[letters.out],letters.time+1⟩ : Work (CNF (Core n q)))
  let forbids := ((emit (indices q)).keep (· != t i)).paint fun a =>
    [(Sum.inr i,false),(Sum.inl (i,a),false)]
  (first.join forbids).join
    (if h : i.val < n then pairs H i ⟨i.val+1,by omega⟩ else emit [])

private def sites := (emit (indices (n+1))).gather (localRows H t)

private theorem sites_out : (sites H t).out = body H t := by
  have one (i) : (localRows H t i).out = site H t i := by
    by_cases h : i.val < n
    · simp [localRows,h,pairs,site,row,join,paint,keep,emit]
    · simp [localRows,h,site,join,paint,keep,emit]
  simp only [sites,gather_out,one]; rfl

private def siteCost (q : Nat) :=
  let scan := scanCost (scanCost (q+1))
  joinCost (joinCost (scanCost (q+1)+1) scan) (joinCost 2 (loopCost (q+1) scan))

private theorem sites_time :
    (sites H t).Bounded (loopCost (n+1+1) (siteCost q)) := by
  apply (Work.range _).gather
  intro i
  unfold localRows
  apply Bounded.join
  · apply Bounded.join
    · have h := ((Work.range q).paint (fun a => ((Sum.inl (i,a) : Core n q),true))).1
      exact ⟨Nat.succ_le_succ h,Nat.succ_le_succ (Nat.zero_le _)⟩
    · exact ((Work.range _).keep _).paint _
  · split
    · exact (emitted _).join ((Work.range _).gather (fun _ => ((Work.range _).keep _).paint _))
    · exact (emitted _).weaken (by simp [joinCost])

private theorem narrow : ∀ c ∈ body H t, c.length ≤ q+3 := by
  have adj (i j : Fin (n+1)) : ∀ c ∈ row H i j, c.length ≤ q+3 := by
    simp only [row,List.forall_mem_cons,List.forall_mem_flatMap,List.forall_mem_map,
      List.length_cons,List.length_nil]
    exact ⟨by omega,fun _ _ _ _ => by omega⟩
  unfold body
  rw [List.forall_mem_flatMap]
  intro i _
  simp only [site,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,
    List.length_map,indices,List.length_ofFn,List.length_cons,List.length_nil]
  refine ⟨⟨by omega,fun _ _ => by omega⟩,?_⟩
  split
  · exact adj _ _
  · simp

/-- Retagging visits each clause and each literal. Copying emits
references to entire rows; the next phase reads all copied literals. -/
def clauses (k : Nat) : Work (CNF (Var n q)) :=
  let a := sites H t
  let tagged : Work (CNF (Var n q)) :=
    ⟨a.out.map Weighted.original,a.time + a.out.length + (CNF.vars a.out).length + 1⟩
  (tagged.join (emit (gates n q))).gather (fun c => emit (List.replicate ((k+1)/2) c))

def clauseCost (q k l : Nat) :=
  let a := loopCost (l+1) (siteCost q)
  loopCost (joinCost (a+a+a*(q+3)+1) 3) ((k+1)/2+1)

theorem clauses_out (k : Nat) : (clauses H t k).out = repeated k H t := by
  simp only [clauses,gather_out,sites_out]; rfl

theorem clauses_time (k : Nat) :
    (clauses H t k).Bounded (clauseCost q k (n+1)) ∧
    ∀ c ∈ (clauses H t k).out, c.length ≤ q+3 := by
  constructor
  · have l := (sites_time H t).2
    have h := (sites_time H t).1
    have w := CNF.literal_bound (narrow H t)
    rw [← sites_out] at w
    have u := Nat.le_trans w (Nat.mul_le_mul_right _ l)
    unfold clauses clauseCost
    apply Bounded.gather
    · apply Bounded.join
      · simp only [Bounded,List.length_map]; omega
      · exact emitted _
    · intro c; simpa only [List.length_replicate] using emitted (List.replicate ((k+1)/2) c)
  · rw [clauses_out]
    simp only [repeated,CNF.copies,List.forall_mem_flatMap,List.mem_replicate]
    rintro c m _ ⟨_,rfl⟩
    rcases List.mem_append.mp m with b|b
    · obtain ⟨d,e,rfl⟩ := List.mem_map.mp b
      simpa only [Weighted.original,List.length_map] using narrow H t d e
    · simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at b
      rcases b with rfl|rfl <;> simp [Weighted.block10] <;> omega

#print axioms clauses_out
#print axioms clauses_time
end WordCNF
end Exchange
