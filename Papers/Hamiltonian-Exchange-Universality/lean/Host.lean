import Components

namespace Exchange.Network
open Options Blocks
variable {ι : Type} (G : Network ι) {s : Nat}

abbrev Pair (s : Nat) := G.Node s × G.Node s
abbrev Join (s : Nat) := Fin (s-1+1+1)
def available (s : Nat) : Edges := if s = 0 then [(0,1)] else block

def optionEdge (i : ι) (u : Pin (G.size i)) (c : Bool) : G.Pair s :=
  (.inl (G.input ⟨i,u⟩),.inl (G.output ⟨i,mate (G.sign i) c u⟩))

def internal (z : G.Slot s) (e : Edge) : G.Pair s := (.inr (z,e.1),.inr (z,e.2))

def connector (w : G.Socket) (k : Join s) : G.Pair s :=
  (Fin.cases (.inl (G.output w)) (fun j => .inr ((w,j),1)) k,
   Fin.lastCases (.inl (G.input (G.wire w))) (fun j => .inr ((w,j),0)) k)

theorem first (w : G.Socket) :
    G.connector (s := s) w 0 = (.inl (G.output w),.inr ((w,0),0)) := by
  unfold connector
  rw [Fin.cases_zero,← Fin.castSucc_zero,Fin.lastCases_castSucc]

theorem last (w : G.Socket) :
    G.connector (s := s) w (Fin.last _) =
      (.inr ((w,Fin.last _),1),.inl (G.input (G.wire w))) := by
  unfold connector
  rw [Fin.lastCases_last,← Fin.succ_last,Fin.cases_succ]

theorem middle (w : G.Socket) (i : Fin (s-1)) :
    G.connector (s := s) w i.castSucc.succ =
      (.inr ((w,i.castSucc),1),.inr ((w,i.succ),0)) := by
  unfold connector
  rw [Fin.cases_succ,Fin.succ_castSucc,Fin.lastCases_castSucc]

/-- An extensional host edge set, independent of any selection. -/
def host (p : G.Pair s) :=
  (∃ i u c, p = G.optionEdge i u c) ∨ (∃ w j, p = G.connector w j) ∨
    ∃ z e, e ∈ available s ∧ p = G.internal z e

theorem host_vertices (p : G.Pair s) (h : G.host p) : G.vertex p.1 ∧ G.vertex p.2 := by
  rcases h with ⟨i,u,c,rfl⟩|⟨w,j,rfl⟩|⟨z,⟨a,b⟩,m,rfl⟩
  · exact ⟨trivial,trivial⟩
  · have lo : 1 < order s := by unfold order; split <;> decide
    cases j using Fin.cases with
    | zero => simp [first,vertex]; omega
    | succ j =>
      cases j using Fin.lastCases with
      | last => simp [last,vertex,lo]
      | cast i => simp [middle,vertex,lo]; omega
  · change a < order s ∧ b < order s
    unfold available at m
    unfold order
    split at m <;> simp_all [block] <;> omega

namespace Factor
variable {G} (F : G.Factor s)

theorem sub (v : G.Slot s) : (F.core v).Sublist (available s) := by
  have h := F.blocks v.1 v.2
  unfold available
  unfold fits at h
  split at h <;> simp_all only [if_pos,if_neg] <;> exact h.1

theorem in_host {u v} (h : F.edge u v) : G.host (u,v) := by
  rcases u with u|⟨⟨w,j⟩,a⟩ <;> rcases v with v|⟨⟨r,k⟩,b⟩
  · obtain ⟨i,p,c,rfl,rfl,_⟩ := h
    exact .inl ⟨i,p,c,rfl⟩
  · obtain ⟨rfl,rfl,rfl,_⟩ := h
    exact .inr (.inl ⟨r,0,(G.first r).symm⟩)
  · obtain ⟨rfl,rfl,rfl,_⟩ := h
    exact .inr (.inl ⟨w,Fin.last _,(G.last w).symm⟩)
  · rcases h with ⟨e,m⟩|⟨rfl,d,rfl,rfl,_⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact .inr (.inr ⟨(w,j),(a,b),(F.sub _).subset m,rfl⟩)
    · let i : Fin (s-1) := ⟨j.val,by have := k.isLt; omega⟩
      have e : i.castSucc = j := rfl
      have f : i.succ = k := Fin.ext d
      exact .inr (.inl ⟨w,i.castSucc.succ,by rw [middle,f,e]⟩)

theorem cord_edge (w : G.Socket) (k : Join s) :
    F.edge (G.connector w k).1 (G.connector w k).2 ↔ F.cord w k = true := by
  cases k using Fin.cases with
  | zero => rw [first]; simp [edge]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last,last]; simp [edge]
    | cast i =>
      rw [middle]
      have ne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
      simp [edge,ne]

theorem core_edge (z : G.Slot s) (e : Edge) :
    F.edge (G.internal z e).1 (G.internal z e).2 ↔ e ∈ F.core z := by
  obtain ⟨w,j⟩ := z
  simp [internal,edge]

end Factor

private def shade : G.Node s → Nat
  | .inl ⟨_,.inl _⟩ => 0
  | .inl ⟨_,.inr _⟩ => 1
  | .inr (_,a) => a % 2

private def orientation : G.Node s → G.Node s → Prop
  | .inl u, .inl v => G.shade (.inl u : G.Node s) = 0 ∧ G.shade (.inl v : G.Node s) = 1
  | .inl u, .inr _ => G.shade (.inl u : G.Node s) = 1
  | .inr _, .inl v => G.shade (.inl v : G.Node s) = 0
  | .inr ((_,j),a), .inr ((_,k),b) => j.val < k.val ∨ (j = k ∧ a < b)

private theorem directed (p : G.Pair s) (h : G.host p) :
    G.orientation p.1 p.2 ∧ G.shade p.1 ≠ G.shade p.2 := by
  rcases h with ⟨i,u,c,rfl⟩|⟨w,j,rfl⟩|⟨⟨w,j⟩,⟨a,b⟩,m,rfl⟩
  · simp [optionEdge,orientation,shade,input,output]
  · cases j using Fin.cases with
    | zero => simp [first,orientation,shade,output]
    | succ k =>
      cases k using Fin.lastCases with
      | last => simp [last,orientation,shade,input]
      | cast i => simp [middle,orientation,shade]
  · simp [internal,orientation,shade]
    unfold available at m
    split at m <;> simp [block] at m <;> omega

theorem simple {u v : G.Node s} (h : G.host (u,v)) : u ≠ v ∧ ¬G.host (v,u) := by
  obtain ⟨p,q⟩ := G.directed _ h
  refine ⟨fun e => q (congrArg G.shade e),fun e => ?_⟩
  have a := (G.directed _ e).1
  rcases u with u|⟨⟨w,j⟩,i⟩ <;> rcases v with v|⟨⟨x,k⟩,l⟩ <;>
    simp only [orientation,Fin.ext_iff] at p a <;> omega

theorem bipartite (s : Nat) :
    ∃ colour : G.Node s → Bool, ∀ u v, G.host (u,v) → colour u ≠ colour v := by
  have bit (u : G.Node s) : G.shade u ≤ 1 := by
    rcases u with ⟨i,j|j⟩|⟨z,a⟩ <;> simp [shade] <;> omega
  refine ⟨fun u => decide (G.shade u = 1),fun u v h eq => ?_⟩
  have ne : G.shade u ≠ G.shade v := (G.directed _ h).2
  have := bit u
  have := bit v
  simp only [decide_eq_decide] at eq
  omega

def neighbor (u v : G.Node s) := G.host (u,v) ∨ G.host (v,u)

theorem connected (s : Nat) (u v : G.Node s) (a : G.vertex u) (b : G.vertex v) :
    Reach G.vertex G.neighbor u v := by
  let f : G.Node s → Prop := Reach G.vertex G.neighbor u
  have mono (F : G.Factor s) : F.mono f := by
    intro x y e
    obtain ⟨p,q⟩ := F.endpoints e
    apply propext
    exact ⟨fun r => Reach.trans r ⟨1,.single p (.inl (F.in_host e)) q⟩,
      fun r => Reach.trans r ⟨1,.single q (.inr (F.in_host e)) p⟩⟩
  have opt (i c p) :
      f (.inl (G.input ⟨i,p⟩)) = f (.inl (G.output ⟨i,mate (G.sign i) c p⟩)) :=
    mono (G.embed s (fun _ => c,fun _ => 0)) _ _ ⟨i,p,c,rfl,rfl,by simp [embed]⟩
  have eq (i) (w : Options.Port (G.size i)) :
      f (.inl ⟨i,w⟩) = f (.inl (G.input ⟨i,.box 0 false⟩)) :=
    Options.connected (f := fun p => f (.inl ⟨i,p⟩)) (sign := G.sign i) (opt i) w
  let x : Bits ι := fun _ => false
  have wires := G.transfer (x,fun _ => 0) f (mono _)
  obtain ⟨paint,hit⟩ := G.classify x (fun p => f (.inl p)) (fun i => opt i (x i))
    (fun w => (wires w).1)
  have all (i : ι) : f (.inl (G.input ⟨i,.box 0 false⟩)) = paint none := by
    let o := (G.loc ⟨i,0⟩).1
    have pos : (G.box (o,false)).1 = i := by
      have e := G.literal (G.loc ⟨i,0⟩).1 (G.loc ⟨i,0⟩).2
      rw [Prod.eta,G.place] at e
      exact congrArg Prod.fst e.symm
    have h := (hit (G.point o false false)).1
    rw [key_point] at h
    have k := (eq _ (.inl (.box (G.box (o,false)).2 false))).symm.trans h
    simp only [boxKey,Bool.or_self,Bool.and_false,Bool.false_eq_true,if_false] at k
    let base (i : ι) := f (.inl (G.input ⟨i,.box 0 false⟩))
    exact (congrArg base pos).symm.trans k
  have same (p : G.Node s) (h : G.vertex p) : f p = paint none := by
    rcases p with ⟨i,x⟩|⟨⟨w,j⟩,t⟩
    · exact (eq i x).trans (all i)
    · exact ((wires w).2 j t h).trans ((eq _ (.inr w.2)).trans (all _))
  change f v
  rw [same v b,← same u a]
  exact ⟨0,.nil a⟩

#print axioms Factor.in_host
#print axioms Factor.cord_edge
#print axioms host_vertices
#print axioms simple
#print axioms bipartite
#print axioms connected
end Exchange.Network
