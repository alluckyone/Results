import Host

namespace Exchange.Network
open Options Blocks
variable {ι : Type} (G : Network ι) {s : Nat}

def withinBlock (z : G.Slot s) (v : Nat) :=
  ((available s).filter fun (a,b) => a == v || b == v).map (G.internal z)

/-- All incident edges, in their stored orientation. At a terminal
there is one external connector in addition to the internal edges. -/
def star : G.Node s → List (G.Pair s)
  | .inl ⟨i,.inl u⟩ =>
    [G.connector (G.source ⟨i,u⟩) (Fin.last _),G.optionEdge i u true,G.optionEdge i u false]
  | .inl ⟨i,.inr v⟩ =>
    [G.connector ⟨i,v⟩ 0,G.optionEdge i (G.inverseMate i true v) true,
      G.optionEdge i (G.inverseMate i false v) false]
  | .inr ((w,j),v) =>
    let es := G.withinBlock (w,j) v
    if v = 0 then G.connector w j.castSucc :: es
    else if v = 1 then G.connector w j.succ :: es else es

private theorem both (p : G.Pair s) (h : G.host p) :
    p ∈ G.star p.1 ∧ p ∈ G.star p.2 := by
  rcases h with ⟨i,u,c,rfl⟩|⟨w,k,rfl⟩|⟨⟨w,j⟩,⟨a,b⟩,e,rfl⟩
  · cases c <;> simp [optionEdge,input,output,star,inverse_mate]
  · cases k using Fin.cases with
    | zero => simp [first,star,output]
    | succ k =>
      cases k using Fin.lastCases with
      | last =>
        have src : G.source ⟨(G.wire w).1,(G.wire w).2⟩ = w := G.source_wire w
        simp [last,star,input,src]
      | cast i => simp [middle,star,← Fin.succ_castSucc]
  · have inside (v) (q : a = v ∨ b = v) :
        G.internal (w,j) (a,b) ∈ G.star (.inr ((w,j),v)) := by
      have m : G.internal (w,j) (a,b) ∈ G.withinBlock (w,j) v :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨e,by simpa using q⟩)
      simp only [star]
      split
      · exact List.mem_cons_of_mem _ m
      · split
        · exact List.mem_cons_of_mem _ m
        · exact m
    exact ⟨inside a (.inl rfl),inside b (.inr rfl)⟩

theorem incidence (v : G.Node s) (p : G.Pair s) :
    p ∈ G.star v ↔ G.host p ∧ (v = p.1 ∨ v = p.2) := by
  refine ⟨?_,?_⟩
  · rcases v with ⟨i,u|u⟩|⟨⟨w,j⟩,v⟩
    · simp only [star,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl)
      · exact ⟨.inr (.inl ⟨_,_,rfl⟩),.inr (by rw [last,wire_source]; rfl)⟩
      · exact ⟨.inl ⟨_,_,_,rfl⟩,.inl rfl⟩
      · exact ⟨.inl ⟨_,_,_,rfl⟩,.inl rfl⟩
    · simp only [star,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl)
      · exact ⟨.inr (.inl ⟨_,_,rfl⟩),.inl (by rw [first]; rfl)⟩
      · exact ⟨.inl ⟨_,_,_,rfl⟩,.inr (by simp [optionEdge,output])⟩
      · exact ⟨.inl ⟨_,_,_,rfl⟩,.inr (by simp [optionEdge,output])⟩
    · have core (m : p ∈ G.withinBlock (w,j) v) :
          G.host p ∧ ((.inr ((w,j),v) : G.Node s) = p.1 ∨ .inr ((w,j),v) = p.2) := by
        obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp m
        obtain ⟨e,t⟩ := List.mem_filter.mp h
        refine ⟨.inr (.inr ⟨_,_,e,rfl⟩),?_⟩
        simp only [Bool.or_eq_true,beq_iff_eq] at t
        rcases t with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl
      simp only [star]
      split
      · subst v
        intro h
        rcases List.mem_cons.mp h with rfl|m
        · exact ⟨.inr (.inl ⟨_,_,rfl⟩),.inr (by simp [connector])⟩
        · exact core m
      · split
        · subst v
          intro h
          rcases List.mem_cons.mp h with rfl|m
          · exact ⟨.inr (.inl ⟨_,_,rfl⟩),.inl (by simp [connector])⟩
          · exact core m
        · exact core
  · rintro ⟨h,rfl|rfl⟩
    · exact (G.both p h).1
    · exact (G.both p h).2

theorem available_nodup (s : Nat) : (available s).Nodup := by
  unfold available; split <;> decide

private theorem separated (w : G.Socket) (j : Stage s) (e : Edge) :
    G.internal (w,j) e ≠ G.connector w j.castSucc ∧
    G.internal (w,j) e ≠ G.connector w j.succ := by
  constructor
  · cases j using Fin.cases with
    | zero => simp [first,internal]
    | succ i => simp [← Fin.succ_castSucc,middle,internal,Fin.ext_iff]
  · cases j using Fin.lastCases with
    | last => simp [last,internal]
    | cast i => simp [middle,internal,Fin.ext_iff]

theorem distinct_star (v : G.Node s) : (G.star v).Nodup := by
  rcases v with ⟨i,u|u⟩|⟨⟨w,j⟩,v⟩
  · simp [star,last,optionEdge,input,output,Ne.symm (distinct (G.sign i) u)]
  · have ne : G.inverseMate i true u ≠ G.inverseMate i false u := by
      intro e
      have q := G.mate_inverse i true u
      rw [e] at q
      exact distinct _ _ ((G.mate_inverse i false u).trans q.symm)
    simp [star,first,optionEdge,input,output,ne]
  · have d : (G.withinBlock (w,j) v).Nodup := by
      apply distinct_map _ (List.filter_sublist.nodup (available_nodup s))
      rintro ⟨a,b⟩ ⟨c,d⟩
      simp [internal]
    simp only [star]
    split
    · apply List.nodup_cons.mpr
      refine ⟨fun h => ?_,d⟩
      obtain ⟨e,_,g⟩ := List.mem_map.mp h
      exact (G.separated w j e).1 g
    · split
      · apply List.nodup_cons.mpr
        refine ⟨fun h => ?_,d⟩
        obtain ⟨e,_,g⟩ := List.mem_map.mp h
        exact (G.separated w j e).2 g
      · exact d

def extra (v : Nat) (a b : Bool) :=
  if v = 0 then a.toNat else if v = 1 then b.toNat else 0

private theorem internal_size {v : Nat} (h : v < order s) :
    deg (available s) v + extra v true true = (if s = 0 then 2 else 3) := by
  unfold order at h
  unfold available
  split at h
  · rename_i e; rw [if_pos e,if_pos e]
    exact (by decide : ∀ i : Fin 2, deg [(0,1)] i + extra i true true = 2) ⟨v,h⟩
  · rename_i e; rw [if_neg e,if_neg e]
    exact (by decide : ∀ i : Fin 6, deg block i + extra i true true = 3) ⟨v,h⟩

/-- The only degree-two vertices are the two new vertices on each
wire at depth zero. At every positive depth the host is cubic. -/
theorem degrees (v : G.Node s) (h : G.vertex v) :
    (G.star v).length = match v with
      | .inl _ => 3
      | .inr _ => if s = 0 then 2 else 3 := by
  rcases v with ⟨i,u|u⟩|⟨⟨w,j⟩,v⟩
  · rfl
  · rfl
  · have e := internal_size (s := s) (v := v) h
    simp only [star]
    unfold extra at e
    split
    · rename_i eq; rw [if_pos eq] at e
      rw [List.length_cons,withinBlock,List.length_map]; exact e
    · rename_i ne; rw [if_neg ne] at e
      split
      · rename_i eq; rw [if_pos eq] at e
        rw [List.length_cons,withinBlock,List.length_map]; exact e
      · rename_i nd; rw [if_neg nd] at e
        rw [withinBlock,List.length_map]; exact e

#print axioms incidence
#print axioms distinct_star
#print axioms degrees
end Exchange.Network
