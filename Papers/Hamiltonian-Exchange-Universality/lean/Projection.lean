import Splice

namespace Exchange
open Blocks

def delta {V : Type} (E H : V × V → Bool) (u v : V) :=
  ¬(E (u,v) = true ↔ H (u,v) = true)

theorem delta_edge {V : Type} {E H : V × V → Bool} {u v} (h : delta E H u v) :
    E (u,v) = true ∨ H (u,v) = true := by
  cases a : E (u,v) <;> cases b : H (u,v) <;> simp_all [delta]

namespace Splice
variable {ι : Type} {s d k : Nat} (A : Splice ι s d)

def adjacent (E : A.Set) (u v : A.Node) := E (u,v) = true ∨ E (v,u) = true
def covers (E : A.Set) (k : Nat) := ∃ xs : List A.Node, xs.length ≤ k ∧
  ∀ v, A.vertex v → ∃ u ∈ xs, Reach A.vertex (A.adjacent E) u v

variable [DecidableEq ι]

def twoFactor (E : A.Set) :=
  (∀ p, E p = true → A.host p) ∧ ∀ v, A.vertex v → (A.star v).countP E = 2

def permitted (k : Nat) (E : A.Set) := A.twoFactor E ∧ A.covers E k

def alternating (E H : A.Set) :=
  Network.joined A.vertex (delta E H) ∧ ∀ v, A.vertex v → Network.trades E H (A.star v)

def down (E : A.Set) (p : A.net.Pair s) := if p = A.cut then E (A.link 0) else E (A.outer p)

def panel (E : A.Set) (i : Fin d) := Blocks.cube.filter (E ∘ A.inner i)

theorem cube_degree (E : A.Set) (i : Fin d) (v : Nat) :
    (A.star (.inr (i,v))).countP E = deg (A.panel E i) v +
      Network.extra v (E (A.link i.castSucc)) (E (A.link i.succ)) := by
  have inside : (A.around i v).countP E = deg (A.panel E i) v := by
    rw [around,List.countP_map,List.countP_eq_length_filter,deg,panel,
      List.filter_filter,List.filter_filter]
    simp only [Bool.and_comm]
  simp only [star,Network.extra]
  split
  · rw [Network.count_cons,inside]
  · split <;> simp only [Network.count_cons,inside,Nat.add_zero]

variable {E H : A.Set}

/-- No hypothesis on which cube interiors, or even which links, are selected. -/
theorem sync (h : A.twoFactor E) (j : Fin (d+1)) : E (A.link j) = E (A.link 0) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have degree (a) (ha : a < 8) := (A.cube_degree E i a).symm.trans (h.2 _ ha)
    have ok : pad (A.panel E i) (E (A.link i.castSucc)) (E (A.link i.succ)) = true := by
      simp [pad,patterns]
      exact ⟨⟨⟨⟨degree 0 (by decide),degree 1 (by decide)⟩,degree 2 (by decide),
        degree 3 (by decide),degree 4 (by decide),degree 5 (by decide)⟩,
        degree 6 (by decide)⟩,degree 7 (by decide)⟩
    have rules := List.all_eq_true.mp padPorts (A.panel E i) (exhaustive List.filter_sublist)
    rw [← ih]
    cases a : E (A.link i.castSucc) <;> cases b : E (A.link i.succ) <;> try rfl
    all_goals rw [a,b] at ok; simp only [ok,Bool.not_true,Bool.false_and,Bool.and_false,
      Bool.false_eq_true] at rules

theorem old_degree (E : A.Set) (eq : ∀ j, E (A.link j) = E (A.link 0)) (u) :
    (A.star (.inl u)).countP E = (A.net.star u).countP (A.down E) := by
  rw [star,List.countP_map]
  apply List.countP_congr
  intro p _
  by_cases e : p = A.cut <;> simp [Function.comp,redirect,down,e,eq]

theorem contract (h : A.twoFactor E) : A.net.twoFactor (A.down E) := by
  refine ⟨fun p e => ?_,fun u hu => (A.old_degree E (A.sync h) u).symm.trans (h.2 _ hu)⟩
  by_cases r : p = A.cut
  · rw [r]; exact A.removed
  · rw [down,if_neg r] at e; exact A.old_host (h.1 _ e)

/-- Contract every new vertex to the left of the insertion. This works
even for detached components: no connectivity of a panel is presumed. -/
def shrink : A.Node → A.net.Node s
  | .inl u => u
  | .inr _ => A.cut.1

private theorem retract (h : A.twoFactor E) (p : A.Pair) (m : E p = true) :
    A.shrink p.1 = A.shrink p.2 ∨ A.down E (A.shrink p.1,A.shrink p.2) = true := by
  rcases h.1 p m with ⟨e,_,n,rfl⟩|⟨j,rfl⟩|⟨_,_,_,rfl⟩
  · right; change A.down E e = true; rwa [down,if_neg n]
  · have left : A.shrink (A.link j).1 = A.cut.1 := by
      cases j using Fin.cases <;> simp [shrink]
    rw [left]
    cases j using Fin.lastCases
    · rw [finish]
      right; change A.down E A.cut = true
      rwa [down,if_pos rfl,← A.sync h (Fin.last d)]
    · rw [enter]; exact .inl rfl
  · exact .inl rfl

theorem project (h : A.permitted k E) : A.net.permitted k (A.down E) := by
  obtain ⟨two,xs,b,cover⟩ := h
  refine ⟨A.contract two,xs.map A.shrink,by simpa using b,fun v hv => ?_⟩
  obtain ⟨u,m,n,w⟩ := cover (.inl v) hv
  let R (u v) := A.down E (u,v) = true ∨ A.down E (v,u) = true
  have valid (a) (ha : A.vertex a) : A.net.vertex (A.shrink a) := by
    cases a
    · exact ha
    · exact (A.net.host_vertices _ A.removed).1
  have step {a b} (t : A.adjacent E a b) :
      A.shrink a = A.shrink b ∨ R (A.shrink a) (A.shrink b) := by
    rcases t with r|r
    · exact (A.retract two (a,b) r).imp id Or.inl
    · exact (A.retract two (b,a) r).imp Eq.symm Or.inr
  obtain ⟨j,p,_⟩ := w.project (S := R) A.shrink (fun _ => 0) valid (fun _ _ h =>
    (step h).imp (fun e => ⟨e,Nat.zero_le _⟩) (fun r => ⟨r,Nat.zero_le _⟩))
  exact ⟨_,List.mem_map_of_mem m,j,p⟩

theorem compulsory_cord (hs : k ≤ s) (h : A.permitted k E) (w : A.net.Socket) (j) :
    A.down E (A.net.connector w j) = true := by
  have a := A.project h
  obtain ⟨F,e⟩ := (A.net.two_iff _).mp a.1
  have l := (A.net.edge_sets s k).legal F
  have live := A.net.protected_wires F (.inr hs) (l.mp (e.symm ▸ a)) w
  rw [← e,Network.Factor.mem_edges,Network.Factor.cord_edge,Network.Factor.sync,live]

theorem compulsory (hs : k ≤ s) (h : A.permitted k E) (j) : E (A.link j) = true := by
  have m : A.down E A.cut = true := A.compulsory_cord hs h A.wire (Fin.last _)
  rwa [A.sync h.1,← show A.down E A.cut = E (A.link 0) by simp [down]]

theorem move (hs : 1 ≤ s) (a : A.twoFactor E) (b : A.twoFactor H) :
    A.alternating E H ↔ Piece (delta E H) := by
  have trades v hv := Network.balanced (a.2 v hv) (b.2 v hv) (Nat.le_of_eq (A.cubic hs v hv))
  rw [alternating,and_iff_left trades]
  apply Iff.symm
  apply Network.piece_iff
  intro u v t
  exact A.host_vertices _ ((delta_edge t).elim (a.1 _) (b.1 _))

/-- With all links fixed, the old and new differences have disjoint vertices. -/
theorem separate (a : A.twoFactor E) (b : A.twoFactor H)
    (same : ∀ j, E (A.link j) = H (A.link j)) :
    delta E H = apart (delta (A.down E) (A.down H))
      (fun u v => delta E H (.inr u) (.inr v)) := by
  have no (u v) (r : delta E H u v) : ∀ j, (u,v) ≠ A.link j := by
    intro j e
    exact r (by rw [e,same])
  have host (u v) (r : delta E H u v) := (delta_edge r).elim (a.1 _) (b.1 _)
  funext u v
  apply propext
  rcases u with u|u <;> rcases v with v|v
  · change delta E H _ _ ↔ delta (A.down E) (A.down H) u v
    by_cases e : (u,v) = A.cut
    · have none : ¬delta E H (.inl u) (.inl v) := by
        intro r
        rcases host _ _ r with ⟨p,_,n,t⟩|⟨j,t⟩|⟨_,_,_,t⟩
        · exact n ((A.outer_inj (p := (u,v)) t).symm.trans e)
        · exact no _ _ r j t
        · simp [inner] at t
      simp [none,show ¬delta (A.down E) (A.down H) u v by simp [delta,down,e,same]]
    · simp [delta,down,e,outer]
  · refine iff_false_intro (fun r => ?_)
    rcases host _ _ r with ⟨_,_,_,t⟩|⟨j,t⟩|⟨_,_,_,t⟩ <;> try simp [outer,inner] at t
    exact no _ _ r j t
  · refine iff_false_intro (fun r => ?_)
    rcases host _ _ r with ⟨_,_,_,t⟩|⟨j,t⟩|⟨_,_,_,t⟩ <;> try simp [outer,inner] at t
    exact no _ _ r j t
  · exact Iff.rfl

omit [DecidableEq ι] in
theorem old_move (F T : A.net.Factor s) : Piece (delta F.edges T.edges) ↔ F.move T := by
  unfold delta
  simp only [Network.Factor.mem_edges,Network.Factor.move]

theorem project_move (hk : 1 ≤ k) (hs : k ≤ s) (a : A.permitted k E) (b : A.permitted k H)
    (h : A.alternating E H) : A.down E = A.down H ∨ A.net.alternating (A.down E) (A.down H) := by
  have p := (A.move (Nat.le_trans hk hs) a.1 b.1).mp h
  rw [A.separate a.1 b.1 (fun j => (A.compulsory hs a j).trans (A.compulsory hs b j).symm),
    apart_iff] at p
  rcases p with ⟨r,_⟩|⟨r,_⟩
  · right
    obtain ⟨F,e⟩ := (A.net.two_iff _).mp (A.contract a.1)
    obtain ⟨T,g⟩ := (A.net.two_iff _).mp (A.contract b.1)
    rw [← e,← g] at r ⊢
    rw [Network.Factor.exchange]
    exact (A.old_move F T).mp r
  · left
    funext ⟨u,v⟩
    exact Bool.eq_iff_iff.mpr (Classical.byContradiction (r u v))

theorem project_walk {m : Nat} (hk : 1 ≤ k) (hs : k ≤ s)
    (w : Walk (A.permitted k) A.alternating E H m) :
    Within (A.net.permitted k) A.net.alternating (A.down E) (A.down H) m := by
  apply w.project A.down (fun _ => 0) (fun _ => A.project)
  intro a b x y r
  exact (A.project_move hk hs x y r).imp (fun e => ⟨e,by decide⟩) (fun t => ⟨t,by decide⟩)

#print axioms sync
#print axioms contract
#print axioms project
#print axioms compulsory_cord
#print axioms compulsory
#print axioms separate
#print axioms project_move
#print axioms project_walk
end Splice
end Exchange
