import Lookup

namespace Exchange
open Work Blocks
variable {ι : Type} {s d r w : Nat}

namespace Network
variable (G : Network ι)

/-- One visit per box emits its two pins and, except at the last
position of its variable, the next fusion pin. -/
def pinsOf (b : Box G.size) : List G.Socket :=
  [⟨b.1,.box b.2 false⟩,⟨b.1,.box b.2 true⟩] ++
  if h : b.2.val < G.size b.1 then [⟨b.1,.joint ⟨b.2.val,h⟩⟩] else []

def pinList : Work (List G.Socket) :=
  (passes G.m G.width).gather fun p => emit (G.pinsOf (G.box p))

theorem all_pins (u : G.Socket) : u ∈ G.pinList.out := by
  rw [pinList,gather_out]
  suffices ∃ b, u ∈ G.pinsOf b by
    obtain ⟨b,h⟩ := this
    exact List.mem_flatMap.mpr ⟨G.loc b,(passes_all _ _).2 _,by rw [G.place]; exact h⟩
  rcases u with ⟨i,⟨j,c⟩|j⟩
  · exact ⟨⟨i,j⟩,List.mem_append_left _ (by cases c <;> simp)⟩
  · refine ⟨⟨i,j.castSucc⟩,List.mem_append_right _ ?_⟩
    simp [j.isLt]

def pinCost (r w : Nat) := loopCost (passCost r w) 4

theorem pin_time (rows : G.m+1 ≤ r) (width : ∀ j, G.width j+1 ≤ w) :
    G.pinList.Bounded (pinCost r w) := by
  apply (passes_time rows width).gather
  intro p
  apply (emitted _).weaken
  unfold pinsOf
  split <;> simp

/-- The first active block pattern, in host order, as a fixed record
list. Emission never enumerates a block's subsets. -/
def track (s : Nat) : Edges :=
  if s = 0 then [(0,1)] else [(0,5),(1,4),(2,3),(2,5),(3,4)]

theorem track_eq (s : Nat) : track s = inside s 0 := by
  unfold track inside
  split
  · rfl
  · decide

def chunk (s : Nat) (cs : ι → List Bool) (core : Edges) (u : G.Socket) :
    Work (List (G.Pair s)) :=
  let opts := (emit (cs u.1)).paint (G.optionEdge u.1 u.2)
  let cords := (emit (indices (s-1+1+1))).paint (G.connector u)
  let blocks := (emit (indices (s-1+1))).gather fun j =>
    (emit core).paint (G.internal (u,j))
  opts.join (cords.join blocks)

def edgeList (s : Nat) (cs : ι → List Bool) (core : Edges) :=
  G.pinList.gather (G.chunk s cs core)

theorem edgeList_iff (cs : ι → List Bool) (core : Edges) (p : G.Pair s) :
    p ∈ (G.edgeList s cs core).out ↔
    (∃ i u c, c ∈ cs i ∧ p = G.optionEdge i u c) ∨ (∃ u j, p = G.connector u j) ∨
      ∃ z e, e ∈ core ∧ p = G.internal z e := by
  simp only [edgeList,gather_out,List.mem_flatMap,all_pins,true_and,chunk,join,paint,emit,
    List.mem_append,List.mem_map,listed]
  constructor
  · rintro ⟨⟨i,u⟩,⟨c,h,e⟩|⟨j,e⟩|⟨j,f,h,e⟩⟩
    · exact .inl ⟨i,u,c,h,e.symm⟩
    · exact .inr (.inl ⟨⟨i,u⟩,j,e.symm⟩)
    · exact .inr (.inr ⟨(⟨i,u⟩,j),f,h,e.symm⟩)
  · rintro (⟨i,u,c,h,rfl⟩|⟨u,j,rfl⟩|⟨⟨u,j⟩,f,h,rfl⟩)
    · exact ⟨⟨i,u⟩,.inl ⟨c,h,rfl⟩⟩
    · exact ⟨u,.inr (.inl ⟨j,rfl⟩)⟩
    · exact ⟨u,.inr (.inr ⟨j,f,h,rfl⟩)⟩

theorem host_list (p : G.Pair s) :
    p ∈ (G.edgeList s (fun _ => [false,true]) (available s)).out ↔ G.host p := by
  have both (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  simp only [edgeList_iff,both,true_and,host]

theorem chosen_list (x : Bits ι) (p : G.Pair s) :
    p ∈ (G.edgeList s (fun i => [x i]) (track s)).out ↔
      (G.embed s (x,fun _ => 0)).edges p = true := by
  let F := G.embed s (x,fun _ => 0)
  rw [edgeList_iff,track_eq,Factor.mem_edges]
  have opt i u c : F.edge (G.optionEdge i u c).1 (G.optionEdge i u c).2 ↔ c ∈ [x i] := by
    refine (F.selected _ _ _).trans ?_
    change (x i == c) = true ↔ c ∈ [x i]
    rw [beq_iff_eq,List.mem_singleton,eq_comm]
  constructor
  · rintro (⟨i,u,c,h,rfl⟩|⟨u,j,rfl⟩|⟨z,e,m,rfl⟩)
    · exact (opt i u c).mpr h
    · exact (F.cord_edge _ _).mpr rfl
    · exact (F.core_edge z e).mpr m
  · intro h
    rcases F.in_host h with ⟨i,u,c,e⟩|⟨u,j,e⟩|⟨z,f,_,e⟩
    · change p = _ at e
      subst p
      exact .inl ⟨_,_,_,(opt i u c).mp h,rfl⟩
    · exact .inr (.inl ⟨_,_,e⟩)
    · change p = _ at e
      subst p
      exact .inr (.inr ⟨z,f,(F.core_edge _ _).mp h,rfl⟩)

def chunkCost (s : Nat) :=
  joinCost (scanCost 3)
    (joinCost (scanCost (s-1+1+1+1)) (loopCost (s-1+1+1) (scanCost 9)))

def edgeCost (s r w : Nat) := loopCost (pinCost r w) (chunkCost s)

theorem edge_time (s : Nat) (rows : G.m+1 ≤ r) (width : ∀ j, G.width j+1 ≤ w)
    {cs : ι → List Bool} {core : Edges} (col : ∀ i, (cs i).length ≤ 2) (len : core.length ≤ 8) :
    (G.edgeList s cs core).Bounded (edgeCost s r w) := by
  apply (G.pin_time rows width).gather
  intro u
  apply Bounded.join
  · exact ((emitted _).weaken (Nat.succ_le_succ (col _))).paint _
  · exact ((Work.range _).paint _).join ((Work.range _).gather
      (fun _ => ((emitted core).weaken (Nat.succ_le_succ len)).paint _))

#print axioms all_pins
#print axioms host_list
#print axioms chosen_list
#print axioms edge_time
end Network

namespace Splice
open Network
variable (A : Splice ι s d) [DecidableEq ι]

def extend (old : Work (List (A.net.Pair s))) (pads : Edges) : Work (List A.Pair) :=
  let retained := (old.keep fun p => decide (p ≠ A.cut)).paint A.outer
  let links := (emit (indices (d+1))).paint A.link
  let panels := (emit (indices d)).gather fun i => (emit pads).paint (A.inner i)
  retained.join (links.join panels)

theorem extend_iff (old : Work (List (A.net.Pair s))) (pads : Edges) (p : A.Pair) :
    p ∈ (A.extend old pads).out ↔
      (∃ e, e ∈ old.out ∧ e ≠ A.cut ∧ p = A.outer e) ∨ (∃ j, p = A.link j) ∨
      ∃ i e, e ∈ pads ∧ p = A.inner i e := by
  simp only [extend,join,paint,keep,emit,gather_out,List.mem_append,List.mem_map,
    List.mem_flatMap,List.mem_filter,listed,true_and,decide_eq_true_eq,and_assoc]
  simp only [eq_comm]

def rawHost := A.extend (A.net.edgeList s (fun _ => [false,true]) (available s)) Blocks.cube
def maskList (x : Bits ι) (b : Bool) :=
  (A.extend (A.net.edgeList s (fun i => [x i]) (track s)) (patch b)).normalize

theorem raw_iff (p) : p ∈ A.rawHost.out ↔ A.host p := by
  simp only [rawHost,extend_iff,host_list,host]

theorem mask_iff (x : Bits ι) (b : Bool) (p) :
    p ∈ (A.maskList x b).out ↔ A.write (x,fun _ => 0) b p = true := by
  simp only [maskList,mem_normalize,extend_iff,chosen_list,write,inserted]

def rawCost (s d r w : Nat) :=
  joinCost (scanCost (scanCost (edgeCost s r w)))
    (joinCost (scanCost (d+1+1)) (loopCost (d+1) (scanCost 12)))

theorem extend_time {old : Work (List (A.net.Pair s))} {pads : Edges}
    (e : old.Bounded (edgeCost s r w)) (h : pads.length ≤ 11) :
    (A.extend old pads).Bounded (rawCost s d r w) :=
  ((e.keep _).paint _).join (((Work.range _).paint _).join
    ((Work.range _).gather (fun _ => ((emitted _).weaken (Nat.succ_le_succ h)).paint _)))

theorem raw_time (rows : A.net.m+1 ≤ r) (width : ∀ j, A.net.width j+1 ≤ w) :
    A.rawHost.Bounded (rawCost s d r w) := by
  apply A.extend_time _ (by decide)
  exact A.net.edge_time _ rows width (fun _ => Nat.le_refl _) (by unfold available; split <;> decide)

theorem mask_time (rows : A.net.m+1 ≤ r) (width : ∀ j, A.net.width j+1 ≤ w)
    (x : Bits ι) (b : Bool) :
    (A.maskList x b).time ≤ uniqueCost (rawCost s d r w) ∧
    (A.maskList x b).out.length ≤ rawCost s d r w := by
  let old := A.net.edgeList s (fun i => [x i]) (track s)
  have cost : (A.extend old (patch b)).Bounded (rawCost s d r w) := by
    apply A.extend_time _ (by cases b <;> decide)
    exact A.net.edge_time _ rows width (fun _ => by simp) (by unfold track; split <;> decide)
  exact ⟨cost.normalize.1,Nat.le_trans (normal_length _) cost.2⟩

#print axioms raw_iff
#print axioms mask_iff
#print axioms raw_time
#print axioms mask_time
end Splice
end Exchange
