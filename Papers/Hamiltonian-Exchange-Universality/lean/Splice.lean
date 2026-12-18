import EdgeSets

namespace Exchange
open Blocks

/-- Replace just the last connector of `wire` by `d` cubes in series.
The old network, including every one of its `s` cable blocks, is retained. -/
structure Splice (ι : Type) (s d : Nat) where
  net : Network ι
  wire : net.Socket

namespace Splice
variable {ι : Type} {s d : Nat} (A : Splice ι s d)

abbrev Node := A.net.Node s ⊕ Fin d × Nat
abbrev Pair := A.Node × A.Node
abbrev Set := A.Pair → Bool

def vertex : A.Node → Prop
  | .inl v => A.net.vertex v
  | .inr (_,a) => a < 8

def cut : A.net.Pair s := A.net.connector A.wire (Fin.last _)
def outer (p : A.net.Pair s) : A.Pair := (.inl p.1,.inl p.2)
def inner (i : Fin d) (e : Edge) : A.Pair := (.inr (i,e.1),.inr (i,e.2))
def link (j : Fin (d+1)) : A.Pair :=
  (Fin.cases (.inl A.cut.1) (fun i => .inr (i,1)) j,
   Fin.lastCases (.inl A.cut.2) (fun i => .inr (i,0)) j)

theorem removed : A.net.host A.cut := .inr (.inl ⟨_,_,rfl⟩)

@[simp] theorem start : (A.link 0).1 = .inl A.cut.1 := by simp [link]
@[simp] theorem finish : (A.link (Fin.last d)).2 = .inl A.cut.2 := by simp [link]
@[simp] theorem enter (i : Fin d) : (A.link i.castSucc).2 = .inr (i,0) := by simp [link]
@[simp] theorem leave (i : Fin d) : (A.link i.succ).1 = .inr (i,1) := by simp [link]

theorem src_old (j : Fin (d+1)) (v) :
    (A.link j).1 = .inl v ↔ j = 0 ∧ v = A.cut.1 := by
  cases j using Fin.cases
  · simp [eq_comm]
  · simp [Fin.succ_ne_zero]

theorem dst_old (j : Fin (d+1)) (v) :
    (A.link j).2 = .inl v ↔ j = Fin.last d ∧ v = A.cut.2 := by
  cases j using Fin.lastCases <;> simp [eq_comm,Fin.ext_iff] <;> omega

theorem src_new (j : Fin (d+1)) (i : Fin d) (a) :
    (A.link j).1 = .inr (i,a) ↔ j = i.succ ∧ a = 1 := by
  cases j using Fin.cases
  · simp [Ne.symm (Fin.succ_ne_zero i)]
  · simp [eq_comm]

theorem dst_new (j : Fin (d+1)) (i : Fin d) (a) :
    (A.link j).2 = .inr (i,a) ↔ j = i.castSucc ∧ a = 0 := by
  cases j using Fin.lastCases <;> simp [eq_comm,Fin.ext_iff] <;> omega

theorem old_link {j p} (e : A.link j = A.outer p) : p = A.cut := by
  exact Prod.ext ((A.src_old j p.1).mp (congrArg Prod.fst e)).2
    ((A.dst_old j p.2).mp (congrArg Prod.snd e)).2

theorem not_inner (j i e) : A.link j ≠ A.inner i e := by
  intro h
  have a := ((A.src_new j i e.1).mp (congrArg Prod.fst h)).1
  have b := ((A.dst_new j i e.2).mp (congrArg Prod.snd h)).1
  simp [Fin.ext_iff] at a b; omega

theorem outer_inj {p q} (e : A.outer p = A.outer q) : p = q :=
  Prod.ext (Sum.inl.inj (congrArg Prod.fst e)) (Sum.inl.inj (congrArg Prod.snd e))

theorem inner_inj {i j e f} (h : A.inner i e = A.inner j f) : i = j ∧ e = f := by
  simp only [inner,Prod.mk.injEq,Sum.inr.injEq] at h
  exact ⟨h.1.1,Prod.ext h.1.2 h.2.2⟩

def host (p : A.Pair) :=
  (∃ e, A.net.host e ∧ e ≠ A.cut ∧ p = A.outer e) ∨ (∃ j, p = A.link j) ∨
    ∃ i e, e ∈ Blocks.cube ∧ p = A.inner i e

theorem old_host {p} (h : A.host (A.outer p)) : A.net.host p := by
  rcases h with ⟨e,m,_,r⟩|⟨j,r⟩|⟨i,e,_,r⟩
  · rwa [A.outer_inj r]
  · rw [A.old_link r.symm]; exact A.removed
  · simp [outer,inner] at r

theorem host_vertices (p : A.Pair) (h : A.host p) : A.vertex p.1 ∧ A.vertex p.2 := by
  rcases h with ⟨e,m,_,rfl⟩|⟨j,rfl⟩|⟨i,⟨a,b⟩,m,rfl⟩
  · exact A.net.host_vertices _ m
  · have ok := A.net.host_vertices _ A.removed
    constructor
    · cases j using Fin.cases
      · rw [start]; exact ok.1
      · rw [leave]; exact (by decide : 1 < 8)
    · cases j using Fin.lastCases
      · rw [finish]; exact ok.2
      · rw [enter]; exact (by decide : 0 < 8)
  · change a < 8 ∧ b < 8
    simp [Blocks.cube] at m; omega

private def even (a : Nat) := [0,3,5,6].contains a

theorem bipartite : ∃ f : A.Node → Bool, ∀ u v, A.host (u,v) → f u ≠ f v := by
  obtain ⟨g,h⟩ := A.net.bipartite s
  have ne : g A.cut.1 ≠ g A.cut.2 := h _ _ A.removed
  let f : A.Node → Bool := Sum.elim g fun p => if even p.2 then g A.cut.2 else g A.cut.1
  suffices ∀ p, A.host p → f p.1 ≠ f p.2 from ⟨f,fun u v => this (u,v)⟩
  intro p m
  rcases m with ⟨e,r,_,rfl⟩|⟨j,rfl⟩|⟨i,⟨a,b⟩,r,rfl⟩
  · exact h _ _ r
  · have a : f (A.link j).1 = g A.cut.1 := by cases j using Fin.cases <;> simp only [start,leave] <;> rfl
    have b : f (A.link j).2 = g A.cut.2 := by cases j using Fin.lastCases <;> simp only [finish,enter] <;> rfl
    rwa [a,b]
  · have opp := List.all_eq_true.mp
      (by decide : Blocks.cube.all (fun e => even e.1 != even e.2) = true) (a,b) r
    change (even a != even b) = true at opp
    simp only [f,inner,Sum.elim_inr]
    cases x : even a <;> cases y : even b <;> simp [x,y,ne,ne.symm] at opp ⊢

private theorem rises {i j : Fin d} {a b}
    (h : A.host (.inr (i,a),.inr (j,b))) : i.val < j.val ∨ (i = j ∧ a < b) := by
  rcases h with ⟨_,_,_,q⟩|⟨k,q⟩|⟨l,⟨x,y⟩,m,q⟩
  · simp [outer] at q
  · have u := ((A.src_new k i a).mp (congrArg Prod.fst q.symm)).1
    have v := ((A.dst_new k j b).mp (congrArg Prod.snd q.symm)).1
    simp only [Fin.ext_iff,Fin.val_succ,Fin.coe_castSucc] at u v
    left; omega
  · simp [inner] at q
    simp [Blocks.cube] at m
    right; exact ⟨q.1.1.trans q.2.1.symm,by omega⟩

theorem simple {u v} (h : A.host (u,v)) : u ≠ v ∧ ¬A.host (v,u) := by
  obtain ⟨f,c⟩ := A.bipartite
  refine ⟨fun e => c _ _ h (congrArg f e),fun r => ?_⟩
  rcases u with u|⟨i,a⟩ <;> rcases v with v|⟨j,b⟩
  · exact (A.net.simple (A.old_host (p := (u,v)) h)).2 (A.old_host r)
  · rcases h with ⟨_,_,_,e⟩|⟨k,e⟩|⟨_,_,_,e⟩ <;> try simp [outer,inner] at e
    rcases r with ⟨_,_,_,g⟩|⟨l,g⟩|⟨_,_,_,g⟩ <;> try simp [outer,inner] at g
    have := ((A.dst_new k j b).mp (congrArg Prod.snd e.symm)).2
    have := ((A.src_new l j b).mp (congrArg Prod.fst g.symm)).2
    omega
  · rcases h with ⟨_,_,_,e⟩|⟨k,e⟩|⟨_,_,_,e⟩ <;> try simp [outer,inner] at e
    rcases r with ⟨_,_,_,g⟩|⟨l,g⟩|⟨_,_,_,g⟩ <;> try simp [outer,inner] at g
    have := ((A.src_new k i a).mp (congrArg Prod.fst e.symm)).2
    have := ((A.dst_new l i a).mp (congrArg Prod.snd g.symm)).2
    omega
  · have := A.rises h
    have := A.rises r
    omega

deriving instance DecidableEq for Options.Pin

scoped instance sigmaEq {β : ι → Type} [DecidableEq ι] [∀ i, DecidableEq (β i)] :
    DecidableEq (Sigma β) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    exact if f : x = y then isTrue (f ▸ rfl)
      else isFalse fun h => f (eq_of_heq (Sigma.mk.inj h).2)
  · exact isFalse fun h => e (Sigma.mk.inj h).1

variable [DecidableEq ι]

scoped instance nodeEq (G : Network ι) (n : Nat) : DecidableEq (G.Node n) :=
  inferInstanceAs (DecidableEq (G.Port ⊕ G.Slot n × Nat))

def redirect (u : A.net.Node s) (p : A.net.Pair s) :=
  if p = A.cut then A.link (if u = A.cut.1 then 0 else Fin.last d) else A.outer p

def around (i : Fin d) (v : Nat) :=
  (Blocks.cube.filter fun (a,b) => a == v || b == v).map (A.inner i)

def star : A.Node → List A.Pair
  | .inl v => (A.net.star v).map (A.redirect v)
  | .inr (i,v) =>
    let es := A.around i v
    if v = 0 then A.link i.castSucc :: es
    else if v = 1 then A.link i.succ :: es else es

private theorem both (p) (h : A.host p) : p ∈ A.star p.1 ∧ p ∈ A.star p.2 := by
  rcases h with ⟨e,m,n,rfl⟩|⟨j,rfl⟩|⟨i,⟨a,b⟩,m,rfl⟩
  · constructor
    · exact List.mem_map.mpr ⟨e,(A.net.incidence _ _).mpr ⟨m,.inl rfl⟩,if_neg n⟩
    · exact List.mem_map.mpr ⟨e,(A.net.incidence _ _).mpr ⟨m,.inr rfl⟩,if_neg n⟩
  · constructor
    · cases j using Fin.cases
      · rw [start,star]
        exact List.mem_map.mpr ⟨_,(A.net.incidence _ _).mpr ⟨A.removed,.inl rfl⟩,by simp [redirect]⟩
      · simp [star]
    · cases j using Fin.lastCases
      · rw [finish,star]
        have ne : A.cut.1 ≠ A.cut.2 := (A.net.simple A.removed).1
        exact List.mem_map.mpr ⟨_,(A.net.incidence _ _).mpr ⟨A.removed,.inr rfl⟩,
          by simp [redirect,ne.symm]⟩
      · simp [star]
  · have near (v) (q : a = v ∨ b = v) : A.inner i (a,b) ∈ A.star (.inr (i,v)) := by
      have r : A.inner i (a,b) ∈ A.around i v :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simpa using q⟩)
      simp only [star]
      split
      · exact List.mem_cons_of_mem _ r
      · split
        · exact List.mem_cons_of_mem _ r
        · exact r
    exact ⟨near a (.inl rfl),near b (.inr rfl)⟩

theorem incidence (v) (p) : p ∈ A.star v ↔ A.host p ∧ (v = p.1 ∨ v = p.2) := by
  refine ⟨?_,?_⟩
  · rcases v with u|⟨i,a⟩
    · intro m
      obtain ⟨e,r,rfl⟩ := List.mem_map.mp m
      obtain ⟨h,t⟩ := (A.net.incidence _ _).mp r
      unfold redirect
      split
      · rename_i eq
        subst e
        refine ⟨.inr (.inl ⟨_,rfl⟩),?_⟩
        split
        · exact .inl (by rw [start]; congr 1)
        · exact .inr (by rw [finish]; exact congrArg _ (t.resolve_left (by assumption)))
      · exact ⟨.inl ⟨_,h,by assumption,rfl⟩,t.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · have inside (m : p ∈ A.around i a) : A.host p ∧
          ((.inr (i,a) : A.Node) = p.1 ∨ .inr (i,a) = p.2) := by
        obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp m
        obtain ⟨r,t⟩ := List.mem_filter.mp h
        refine ⟨.inr (.inr ⟨i,_,r,rfl⟩),?_⟩
        simp only [Bool.or_eq_true,beq_iff_eq] at t
        rcases t with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl
      simp only [star]
      split
      · subst a
        intro m
        rcases List.mem_cons.mp m with rfl|r
        · exact ⟨.inr (.inl ⟨_,rfl⟩),.inr (A.enter _).symm⟩
        · exact inside r
      · split
        · subst a
          intro m
          rcases List.mem_cons.mp m with rfl|r
          · exact ⟨.inr (.inl ⟨_,rfl⟩),.inl (A.leave _).symm⟩
          · exact inside r
        · exact inside
  · rintro ⟨h,rfl|rfl⟩
    · exact (A.both p h).1
    · exact (A.both p h).2

theorem distinct_star (v) : (A.star v).Nodup := by
  rcases v with u|⟨i,a⟩
  · apply distinct_map _ (A.net.distinct_star u)
    intro p q
    unfold redirect
    by_cases a : p = A.cut <;> by_cases b : q = A.cut <;> simp only [if_pos,if_neg,a,b]
    · exact id
    · exact fun h => False.elim (by have := A.old_link h; contradiction)
    · exact fun h => False.elim (by have := A.old_link h.symm; contradiction)
    · exact A.outer_inj
  · have nd : (A.around i a).Nodup :=
      distinct_map (fun _ _ e => (A.inner_inj e).2)
        (List.filter_sublist.nodup (by decide : Blocks.cube.Nodup))
    have fresh (j) : A.link j ∉ A.around i a := by
      intro m
      obtain ⟨e,_,r⟩ := List.mem_map.mp m
      exact A.not_inner j i e r.symm
    simp only [star]
    split
    · exact List.nodup_cons.mpr ⟨fresh _,nd⟩
    · split
      · exact List.nodup_cons.mpr ⟨fresh _,nd⟩
      · exact nd

theorem cubic (hs : 1 ≤ s) (v) (h : A.vertex v) : (A.star v).length = 3 := by
  rcases v with u|⟨i,a⟩
  · rw [star,List.length_map,A.net.degrees u h]
    cases u <;> simp [Nat.ne_of_gt hs]
  · have q := (by decide : ∀ x : Fin 8, deg Blocks.cube x + Network.extra x true true = 3) ⟨a,h⟩
    change deg Blocks.cube a + Network.extra a true true = 3 at q
    simp only [star]
    unfold Network.extra at q
    split
    · rename_i e; rw [if_pos e] at q
      rw [List.length_cons,around,List.length_map]; exact q
    · rename_i n; rw [if_neg n] at q
      split
      · rename_i e; rw [if_pos e] at q
        rw [List.length_cons,around,List.length_map]; exact q
      · rename_i m; rw [if_neg m] at q
        rw [around,List.length_map]; exact q

#print axioms host_vertices
#print axioms bipartite
#print axioms simple
#print axioms incidence
#print axioms distinct_star
#print axioms cubic
end Splice
end Exchange
