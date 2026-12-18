import Incidence
import Physical

namespace Exchange

theorem Realizes.trans {α β γ : Type} {P : α → Prop} {Q : β → Prop} {T : γ → Prop}
    {R : α → α → Prop} {S : β → β → Prop} {U : γ → γ → Prop} {f : α → β} {g : β → γ}
    (a : Realizes P R Q S f) (b : Realizes Q S T U g) : Realizes P R T U (g ∘ f) where
  legal x := (b.legal _).trans (a.legal x)
  inj _ _ e := a.inj _ _ (b.inj _ _ e)
  onto z h := by
    obtain ⟨y,rfl⟩ := b.onto z h
    obtain ⟨x,rfl⟩ := a.onto y ((b.legal _).mp h)
    exact ⟨x,rfl⟩
  edge x y := (b.edge _ _).trans (a.edge x y)

namespace Network
open Blocks Options
variable {ι : Type} (G : Network ι) {s k : Nat}

/-- A characteristic function on pairs, false off the host. Each edge
is stored once but contributes at both ends by `incidence`. -/
def twoFactor (E : G.Pair s → Bool) :=
  (∀ p, E p = true → G.host p) ∧ ∀ v, G.vertex v → (G.star v).countP E = 2

private def chosen (E : G.Pair s → Bool) (z : G.Slot s) :=
  (available s).filter (E ∘ G.internal z)

theorem count_cons {α : Type} (E : α → Bool) (p : α) (ps : List α) :
    (p::ps).countP E = ps.countP E + (E p).toNat := by
  rw [List.countP_cons]; cases E p <;> rfl

private theorem triple {α : Type} (E : α → Bool) (a b c : α) :
    [a,b,c].countP E = (E c).toNat + (E b).toNat + (E a).toNat := by
  simp only [count_cons,List.countP_nil,Nat.zero_add]

private theorem block_count (E : G.Pair s → Bool) (w : G.Socket) (j : Stage s) (v : Nat) :
    (G.star (.inr ((w,j),v))).countP E =
      deg (G.chosen E (w,j)) v + extra v (E (G.connector w j.castSucc)) (E (G.connector w j.succ)) := by
  have inside : (G.withinBlock (w,j) v).countP E = deg (G.chosen E (w,j)) v := by
    rw [withinBlock,List.countP_map,List.countP_eq_length_filter,deg,chosen,
      List.filter_filter,List.filter_filter]
    simp only [Bool.and_comm]
  simp only [star,extra]
  split
  · rw [count_cons,inside]
  · split <;> simp only [count_cons,inside,Nat.add_zero]

private theorem local_block {es : Edges} {a b : Bool} (h : es.Sublist (available s)) :
    fits s es a b ↔ ∀ v, v < order s → deg es v + extra v a b = 2 := by
  unfold available at h
  unfold fits order
  by_cases z : s = 0
  · rw [if_pos z] at h
    simp only [if_pos z,h,true_and]
    refine ⟨fun d v hv => ?_,fun d => ⟨d 0 (by decide),d 1 (by decide)⟩⟩
    rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
    · exact d.1
    · exact d.2
  · rw [if_neg z] at h
    simp [z,h,patterns]
    constructor
    · intro d v hv
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [extra]
    · intro d
      exact ⟨⟨d 0 (by decide),d 1 (by decide)⟩,d 2 (by decide),d 3 (by decide),
        d 4 (by decide),d 5 (by decide)⟩

namespace Factor
variable {G} (F : G.Factor s)

noncomputable def edges (p : G.Pair s) : Bool := by
  classical exact decide (F.edge p.1 p.2)

@[simp] theorem mem_edges (p : G.Pair s) : F.edges p = true ↔ F.edge p.1 p.2 := by
  simp [edges]

private theorem option_bit (i : ι) (u : Pin (G.size i)) (c : Bool) :
    F.edges (G.optionEdge i u c) = F.take i u c := by
  rw [Bool.eq_iff_iff,mem_edges]
  exact F.selected _ _ _

private theorem cord_bit (w : G.Socket) (j : Join s) : F.edges (G.connector w j) = F.cord w j := by
  rw [Bool.eq_iff_iff,mem_edges,F.cord_edge]

private theorem core_list (z : G.Slot s) : G.chosen F.edges z = F.core z := by
  have h := (F.sub z).filter (F.edges ∘ G.internal z)
  have eq (e) : (F.edges ∘ G.internal z) e = true ↔ e ∈ F.core z :=
    (F.mem_edges _).trans (F.core_edge z e)
  rw [List.filter_eq_self.mpr (fun e m => (eq e).mpr m)] at h
  apply Eq.symm
  apply h.eq_of_length
  exact Nat.le_antisymm h.length_le (lower_card (List.filter_sublist.nodup (available_nodup s))
    (fun e m => (eq e).mp (List.mem_filter.mp m).2))

theorem degree_two : G.twoFactor F.edges := by
  refine ⟨fun p h => F.in_host ((F.mem_edges p).mp h),?_⟩
  rintro (⟨i,u|u⟩|⟨⟨w,j⟩,v⟩) h
  · rw [star,triple,option_bit,option_bit,cord_bit]
    exact F.inputs i u
  · rw [star,triple,option_bit,option_bit,cord_bit]
    exact F.outputs i u
  · rw [block_count,core_list,cord_bit,cord_bit]
    exact (local_block (F.sub (w,j))).mp (F.blocks w j) v h

theorem edges_inj (H : G.Factor s) (e : F.edges = H.edges) : F = H := by
  apply Factor.ext
  · funext i u c; rw [← F.option_bit,e,H.option_bit]
  · funext w j; rw [← F.cord_bit,e,H.cord_bit]
  · funext z; rw [← F.core_list,e,H.core_list]

end Factor

private def unpackEdges (E : G.Pair s → Bool) (h : G.twoFactor E) : G.Factor s where
  take i u c := E (G.optionEdge i u c)
  cord w j := E (G.connector w j)
  core := G.chosen E
  inputs i u := (triple E _ _ _).symm.trans (h.2 (.inl ⟨i,.inl u⟩) trivial)
  outputs i v := (triple E _ _ _).symm.trans (h.2 (.inl ⟨i,.inr v⟩) trivial)
  blocks w j := (local_block List.filter_sublist).mpr fun v hv =>
    (G.block_count E w j v).symm.trans (h.2 (.inr ((w,j),v)) hv)

theorem two_iff (E : G.Pair s → Bool) : G.twoFactor E ↔ ∃ F : G.Factor s, F.edges = E := by
  refine ⟨fun h => ⟨G.unpackEdges E h,?_⟩,?_⟩
  · let F := G.unpackEdges E h
    funext p
    by_cases m : G.host p
    · rcases m with ⟨i,u,c,rfl⟩|⟨w,j,rfl⟩|⟨z,e,g,rfl⟩
      · exact F.option_bit i u c
      · exact F.cord_bit w j
      · rw [Bool.eq_iff_iff,Factor.mem_edges,Factor.core_edge]
        exact ⟨fun a => (List.mem_filter.mp a).2,fun a => List.mem_filter.mpr ⟨g,a⟩⟩
    · rw [Bool.eq_iff_iff,Factor.mem_edges]
      exact ⟨fun a => (m (F.in_host a)).elim,fun a => (m (h.1 p a)).elim⟩
  · rintro ⟨F,rfl⟩; exact F.degree_two

#print axioms Factor.degree_two
#print axioms Factor.edges_inj
#print axioms two_iff

/-- Nonempty and connected on the vertices incident with a difference edge. -/
def joined {V : Type} (P : V → Prop) (D : V → V → Prop) :=
  (∃ a b, D a b) ∧ ∀ a b c d, (D a b ∨ D b a) → (D c d ∨ D d c) →
    Reach P (fun u v => D u v ∨ D v u) a c

theorem piece_iff {V : Type} {P : V → Prop} {D : V → V → Prop}
    (ok : ∀ u v, D u v → P u ∧ P v) : Piece D ↔ joined P D := by
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨ne,fun a b c d ab cd => ?_⟩
    let R := Reach P (fun u v => D u v ∨ D v u) a
    have mono (u v) (e : D u v) : R u ↔ R v := by
      obtain ⟨p,q⟩ := ok u v e
      exact ⟨fun r => Reach.trans r ⟨1,.single p (.inl e) q⟩,
        fun r => Reach.trans r ⟨1,.single q (.inr e) p⟩⟩
    have all (u v) (e : D u v) : R u := by
      rcases ab with j|j
      · exact (h R mono _ _ _ _ j e).mp ⟨0,.nil (ok _ _ j).1⟩
      · exact (h R mono _ _ _ _ j e).mp ⟨1,.single (ok _ _ j).2 (.inr j) (ok _ _ j).1⟩
    rcases cd with j|j
    · exact all _ _ j
    · exact (mono _ _ j).mp (all _ _ j)
  · rintro ⟨ne,h⟩
    refine ⟨ne,fun U mono a b c d ab cd => ?_⟩
    obtain ⟨_,w⟩ := h a b c d (.inl ab) (.inl cd)
    clear ab cd
    induction w with
    | nil => exact Iff.rfl
    | cons _ step _ ih =>
      rcases step with e|e
      · exact (mono _ _ e).trans ih
      · exact (mono _ _ e).symm.trans ih

def trades {α : Type} (E H : α → Bool) (xs : List α) :=
  let lost := xs.countP fun p => E p && !H p
  let gained := xs.countP fun p => H p && !E p
  lost = gained ∧ lost ≤ 1

theorem balanced {α : Type} {E H : α → Bool} {xs : List α}
    (a : xs.countP E = 2) (b : xs.countP H = 2) (d : xs.length ≤ 3) : trades E H xs := by
  have totals (ys : List α) :
      (ys.countP fun p => E p && !H p) + (ys.countP fun p => E p && H p) = ys.countP E ∧
      (ys.countP fun p => H p && !E p) + (ys.countP fun p => E p && H p) = ys.countP H ∧
      (ys.countP fun p => E p && !H p) + ys.countP H ≤ ys.length := by
    induction ys with
    | nil => simp
    | cons p ps ih =>
      simp only [List.countP_cons,List.length_cons]
      cases E p <;> cases H p <;> simp <;> omega
  have := totals xs
  unfold trades
  omega

/-- One nonempty connected difference, with one edge lost and one
gained at each of its vertices and neither at all other vertices. -/
def alternating (E H : G.Pair s → Bool) :=
  joined G.vertex (fun u v => ¬(E (u,v) = true ↔ H (u,v) = true)) ∧
  ∀ v, G.vertex v → trades E H (G.star v)

theorem Factor.exchange {G : Network ι} (F H : G.Factor s) :
    G.alternating F.edges H.edges ↔ F.move H := by
  have local_ok (v) (h : G.vertex (s := s) v) : trades F.edges H.edges (G.star v) := by
    apply balanced (F.degree_two.2 v h) (H.degree_two.2 v h)
    rw [G.degrees v h]
    cases v <;> simp <;> split <;> decide
  rw [alternating,and_iff_left local_ok]
  simp only [Factor.mem_edges,move]
  apply Iff.symm
  apply piece_iff
  intro u v e
  by_cases a : F.edge u v
  · exact F.endpoints a
  · exact H.endpoints (Classical.byContradiction (fun b => e (iff_of_false a b)))

def permitted (k : Nat) (E : G.Pair s → Bool) :=
  G.twoFactor E ∧ ∃ xs : List (G.Node s), xs.length ≤ k ∧
    ∀ v, G.vertex v → ∃ u ∈ xs, Reach G.vertex (fun a b => E (a,b) = true ∨ E (b,a) = true) u v

theorem all_sets (s : Nat) :
    Realizes (fun _ : G.Factor s => True) Factor.move G.twoFactor G.alternating Factor.edges where
  legal F := iff_true_intro F.degree_two
  inj := Factor.edges_inj
  onto E := (G.two_iff E).mp
  edge := Factor.exchange

theorem edge_sets (s k : Nat) :
    Realizes (G.allowed s k) Factor.move (G.permitted k) G.alternating Factor.edges where
  legal F := by
    rw [permitted,and_iff_right F.degree_two]
    simp only [Factor.mem_edges]
    refine ⟨F.least.2 _,fun h => ?_⟩
    obtain ⟨xs,b,c⟩ := F.least.1
    exact ⟨xs,Nat.le_trans b h,c⟩
  inj := Factor.edges_inj
  onto E h := (G.two_iff E).mp h.1
  edge := Factor.exchange

theorem cubic_sets (hk : 1 ≤ k) (hs : k ≤ s) :
    Realizes (fun z => G.formula.bad z.1 ≤ (k-1)/2) (Cart One One)
      (G.permitted k) G.alternating (Factor.edges ∘ G.embed s) :=
  (G.cubic hk hs).trans (G.edge_sets s k)

theorem subcubic_sets (hk : 1 ≤ k) (b : G.Slot 0 → Fin 4) :
    Realizes (fun x => G.formula.bad x ≤ (k-1)/2) One
      (G.permitted k) G.alternating (Factor.edges ∘ G.fixed 0 b) :=
  (G.subcubic hk b).trans (G.edge_sets 0 k)

#print axioms piece_iff
#print axioms Factor.exchange
#print axioms all_sets
#print axioms edge_sets
#print axioms cubic_sets
#print axioms subcubic_sets

end Network
end Exchange
