import Readout

namespace Exchange.Network
open Blocks

variable {ι α : Type} (G : Network ι) {s : Nat}

private theorem small (s : Nat) : 1 < order s := by unfold order; split <;> decide

private def grid {β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (x,·)

private theorem in_grid {β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ grid xs ys ↔ x ∈ xs ∧ y ∈ ys := by simp [grid]

private theorem grid_size {β : Type} {xs : List α} {ys : List β} (d : xs.Nodup) (e : ys.Nodup) :
    (grid xs ys).Nodup ∧ (grid xs ys).length = ys.length * xs.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    obtain ⟨h,l⟩ := ih b
    constructor
    · change (ys.map (x,·) ++ grid xs ys).Nodup
      apply List.pairwise_append.mpr
      refine ⟨distinct_map (fun _ _ eq => (Prod.mk.inj eq).2) e,h,?_⟩
      intro u hu v hv eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
      subst v
      exact a (in_grid.mp hv).1
    · change (ys.map (x,·) ++ grid xs ys).length = _
      rw [List.length_append,List.length_map,l,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem vertices (s : Nat) : ∃ vs : List (G.Node s), ∀ u, G.vertex u → u ∈ vs := by
  obtain ⟨ws,h⟩ := G.sockets
  let slots := grid ws (indices (s-1+1))
  refine ⟨(ws.map fun w => .inl (G.input w)) ++ (ws.map fun w => .inl (G.output w)) ++
    (grid slots (List.range (order s))).map Sum.inr,?_⟩
  rintro (⟨i,u|u⟩|⟨⟨w,j⟩,v⟩) hv
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨⟨i,u⟩,h _,rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨⟨i,u⟩,h _,rfl⟩))
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (in_grid.mpr ⟨in_grid.mpr ⟨h w,listed j⟩,List.mem_range.mpr hv⟩))

namespace Factor
variable {G} (F : G.Factor s)

theorem endpoints {u v} (h : F.edge u v) : G.vertex u ∧ G.vertex v := by
  have lo := small s
  rcases u with u|⟨⟨w,j⟩,a⟩ <;> rcases v with v|⟨⟨r,k⟩,b⟩
  · exact ⟨trivial,trivial⟩
  · exact ⟨trivial,show b < order s by rw [h.2.2.1]; omega⟩
  · exact ⟨show a < order s by rw [h.2.2.1]; omega,trivial⟩
  · rcases h with ⟨_,e⟩|⟨_,_,rfl,rfl,_⟩
    · have ok := F.blocks w j
      change a < order s ∧ b < order s
      unfold fits at ok
      split at ok
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (ok.1.subset e))
        omega
      · rename_i z
        have m := ok.1.subset e
        simp only [order,if_neg z]
        simp [block] at m
        omega
    · exact ⟨lo,Nat.lt_trans (by decide : 0 < 1) lo⟩

def adjacent (u v : G.Node s) := F.edge u v ∨ F.edge v u

/-- At most k ordinary undirected connected components: k roots suffice
to reach every vertex, including the internal vertices of all cables. -/
def covers (k : Nat) := ∃ xs : List (G.Node s), xs.length ≤ k ∧
  ∀ v, G.vertex v → ∃ u ∈ xs, Reach G.vertex F.adjacent u v

private theorem minimum : ∃ k, Minimum F.covers k := by
  obtain ⟨vs,h⟩ := G.vertices s
  exact has_min (P := F.covers) (n := vs.length)
    ⟨vs,Nat.le_refl _,fun v hv => ⟨v,h v hv,0,.nil hv⟩⟩

noncomputable def count : Nat := F.minimum.choose

theorem least : Minimum F.covers F.count := F.minimum.choose_spec

def mono (f : G.Node s → α) := ∀ u v, F.edge u v → f u = f v

theorem colours {f : G.Node s → α} (m : F.mono f) :
    ∃ ys : List α, ys.length ≤ F.count ∧ ∀ v, G.vertex v → f v ∈ ys := by
  obtain ⟨xs,h,c⟩ := F.least.1
  refine ⟨xs.map f,by simpa using h,fun v hv => ?_⟩
  obtain ⟨u,hu,n,w⟩ := c v hv
  refine List.mem_map.mpr ⟨u,hu,?_⟩
  clear hu hv
  induction w with
  | nil => rfl
  | cons _ r _ ih =>
    rcases r with e|e
    · exact (m _ _ e).trans ih
    · exact (m _ _ e).symm.trans ih

/-- For the converse take each vertex's reachable set as its colour. -/
theorem upper (k : Nat) (h : ∀ {α : Type} (f : G.Node s → α), F.mono f →
    ∃ ys : List α, ys.length ≤ k ∧ ∀ v, G.vertex v → f v ∈ ys) : F.count ≤ k := by
  classical
  let f := Reach G.vertex F.adjacent
  have m : F.mono f := by
    intro u v e
    obtain ⟨a,b⟩ := F.endpoints e
    funext z; apply propext
    exact ⟨Reach.trans ⟨1,.single b (.inr e) a⟩,Reach.trans ⟨1,.single a (.inl e) b⟩⟩
  obtain ⟨ys,d,all⟩ := h f m
  let root (y : G.Node s → Prop) :=
    if e : ∃ v, f v = y then e.choose else .inl (G.input (G.point ⟨0,0⟩ false false))
  refine F.least.2 _ ⟨ys.map root,by simpa using d,fun v hv =>
    ⟨root (f v),List.mem_map_of_mem (all v hv),?_⟩⟩
  have eq : f (root (f v)) = f v := by
    have e : ∃ w, f w = f v := ⟨v,rfl⟩
    unfold root; rw [dif_pos e]; exact e.choose_spec
  change f (root (f v)) v
  rw [eq]
  exact ⟨0,.nil hv⟩

#print axioms endpoints
#print axioms least
#print axioms colours
#print axioms upper
end Factor

private def closedRows (r : Readout ι) :=
  (indices (G.m+1)).filter fun j => CNF.closed r (G.clause j)

private def keys (r : Readout ι) : List G.Key :=
  none :: (grid (G.closedRows r) [false,true]).map some

private theorem keys_size (r : Readout ι) :
    (G.keys r).Nodup ∧ (G.keys r).length = 1 + 2*CNF.forced G.formula r := by
  have nd : (G.closedRows r).Nodup := List.filter_sublist.nodup (distinct_indices _)
  obtain ⟨d,e⟩ := grid_size nd (ys := [false,true]) (by decide)
  refine ⟨List.nodup_cons.mpr ⟨by simp,distinct_map (fun _ _ => Option.some.inj) d⟩,?_⟩
  rw [keys,List.length_cons,List.length_map,e,CNF.forced,formula,List.countP_map,
    List.countP_eq_length_filter,Nat.add_comm]
  rfl

private theorem key_in (r : Readout ι) (w) : G.key r w ∈ G.keys r := by
  have hit (q : Box G.size) (s) : G.keyAt r q s ∈ G.keys r := by
    unfold keyAt boxKey
    split
    · rename_i e
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,in_grid.mpr
        ⟨List.mem_filter.mpr ⟨listed _,(Bool.and_eq_true _ _ |>.mp e).1⟩,
          by cases s <;> simp⟩,rfl⟩)
    · exact List.mem_cons_self ..
  rcases w with ⟨i,⟨j,b⟩|j⟩ <;> exact hit _ _

private theorem hits (r : Readout ι) (u) (h : u ∈ G.keys r) : ∃ w, G.key r w = u := by
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨G.point ⟨0,0⟩ false false,by simp [key_point,boxKey]⟩
  obtain ⟨⟨j,b⟩,m,rfl⟩ := List.mem_map.mp h
  have g := (List.mem_filter.mp (in_grid.mp m).1).2
  exact ⟨G.point ⟨j,0⟩ true b,by simp [key_point,boxKey,g]⟩

namespace Factor
variable {G} (F : G.Factor s)

private noncomputable def tag : G.Node s → G.Key ⊕ G.Slot s
  | .inl ⟨i,.inl u⟩ | .inl ⟨i,.inr u⟩ => .inl (G.key F.read ⟨i,u⟩)
  | .inr ((w,j),_) => if F.live w then .inl (G.key F.read w) else .inr (w,j)

private theorem stable : F.mono F.tag := by
  rintro (u|⟨⟨w,j⟩,a⟩) (v|⟨⟨r,k⟩,b⟩) e
  · obtain ⟨i,p,c,rfl,rfl,h⟩ := e
    apply congrArg Sum.inl
    apply G.key_option
    intro x hx
    obtain ⟨f,rfl⟩ := F.known.mp hx
    rw [F.choice f] at h
    exact beq_iff_eq.mp h
  · obtain ⟨rfl,_,_,h⟩ := e
    rw [sync] at h
    simp [tag,output,h]
  · obtain ⟨rfl,_,_,h⟩ := e
    rw [sync] at h
    change _ = Sum.inl (G.key F.read (G.wire w))
    simp [tag,h,key_wire]
  · rcases e with ⟨eq,_⟩|⟨rfl,_,_,_,h⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; rfl
    · rw [sync] at h; simp [tag,h]

/-- One colour for the main circuit, two per forced-false clause,
and one per block of each missing wire. All these colours occur. -/
theorem paid : 1 + s*F.missing.length + 2*CNF.forced G.formula F.read ≤ F.count := by
  obtain ⟨ys,b,h⟩ := F.colours F.stable
  let ks := G.keys F.read
  let ds := grid F.missing (indices (s-1+1))
  let xs : List (G.Key ⊕ G.Slot s) := ks.map Sum.inl ++ ds.map Sum.inr
  obtain ⟨p,q⟩ := G.keys_size F.read
  obtain ⟨d,e⟩ := grid_size F.missing_nodup (distinct_indices (s-1+1))
  have nd : xs.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨distinct_map (fun _ _ => Sum.inl.inj) p,distinct_map (fun _ _ => Sum.inr.inj) d,?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp
  have sub (t) (ht : t ∈ xs) : t ∈ ys := by
    rcases List.mem_append.mp ht with l|l
    · obtain ⟨u,m,rfl⟩ := List.mem_map.mp l
      obtain ⟨w,rfl⟩ := G.hits F.read u m
      exact h (.inl (G.input w)) trivial
    · obtain ⟨⟨w,j⟩,m,rfl⟩ := List.mem_map.mp l
      have z := (F.absent w).mp (in_grid.mp m).1
      simpa only [tag,z,Bool.false_eq_true,if_false] using
        h (.inr ((w,j),0)) (Nat.lt_trans (by decide : 0 < 1) (small s))
  have l := Nat.le_trans (lower_card nd sub) b
  simp only [xs,ks,ds,List.length_append,List.length_map,q,e] at l
  rw [indices,List.length_ofFn] at l
  have := Nat.mul_le_mul_right F.missing.length (show s ≤ s-1+1 by omega)
  omega

#print axioms paid
end Factor

theorem transfer (z : Active ι (G.Slot s)) (f : G.Node s → α)
    (m : (G.embed s z).mono f) (w : G.Socket) :
    f (.inl (G.output w)) = f (.inl (G.input (G.wire w))) ∧
      ∀ (j : Stage s) v, v < order s → f (.inr ((w,j),v)) = f (.inl (G.output w)) := by
  have span (j : Stage s) (v : Nat) (valid : v < order s) :
      f (.inr ((w,j),v)) = f (.inr ((w,j),0)) :=
    Blocks.constant (z.2 (w,j)) (fun a => f (.inr ((w,j),a)))
      (fun _ _ h => m _ _ (.inl ⟨rfl,h⟩)) v valid
  have first (j : Stage s) : f (.inr ((w,j),0)) = f (.inl (G.output w)) := by
    induction j using Fin.induction with
    | zero => exact (m (.inl (G.output w)) (.inr ((w,0),0)) ⟨rfl,rfl,rfl,rfl⟩).symm
    | succ j ih =>
      have next : f (.inr ((w,j.castSucc),1)) = f (.inr ((w,j.succ),0)) :=
        m _ _ (.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)
      exact next.symm.trans ((span _ _ (small s)).trans ih)
  have last : f (.inr ((w,Fin.last _),1)) = f (.inl (G.input (G.wire w))) :=
    m _ _ ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨((span _ _ (small s)).trans (first _)).symm.trans last,
    fun j v h => (span j v h).trans (first j)⟩

theorem active_count (s : Nat) (z : Active ι (G.Slot s)) :
    (G.embed s z).count = 1 + 2*CNF.bad G.formula z.1 := by
  have eq : CNF.forced G.formula (full z.1) = CNF.bad G.formula z.1 := by
    rw [CNF.forced,CNF.bad,funext (full_closed z.1)]
  apply Nat.le_antisymm
  · apply Factor.upper
    intro α f m
    have through := G.transfer z f m
    obtain ⟨paint,hit⟩ := G.classify z.1 (fun v => f (.inl v))
      (fun i u => m _ _ ⟨i,u,z.1 i,rfl,rfl,by simp [embed]⟩) (fun w => (through w).1)
    refine ⟨(G.keys (full z.1)).map paint,by rw [List.length_map,(G.keys_size _).2,eq]; exact Nat.le_refl _,?_⟩
    have ok w : paint (G.key (full z.1) w) ∈ (G.keys (full z.1)).map paint :=
      List.mem_map_of_mem (G.key_in _ w)
    rintro (⟨i,u|u⟩|⟨⟨w,j⟩,v⟩) hv
    · exact (hit ⟨i,u⟩).1.symm ▸ ok ⟨i,u⟩
    · exact (hit ⟨i,u⟩).2.symm ▸ ok ⟨i,u⟩
    · rw [(through w).2 j v hv]; exact (hit w).2.symm ▸ ok w
  · have h := (G.embed s z).paid
    rw [read_embed,eq] at h
    omega

#print axioms active_count
end Exchange.Network
