import Stack

namespace Exchange.Table
variable {α V : Type}

private theorem some_cons (a : α) (us vs : List α) (P : List α → Prop) :
    ((∃ z, z.Sublist vs ∧ P (us ++ z)) ∨ (∃ z, z.Sublist vs ∧ P (us ++ [a] ++ z))) ↔
      ∃ z, z.Sublist (a::vs) ∧ P (us ++ z) := by
  constructor
  · rintro (⟨z,h,t⟩|⟨z,h,t⟩)
    · exact ⟨z,h.cons a,t⟩
    · exact ⟨a::z,h.cons₂ a,by rwa [List.append_cons]⟩
  · rintro ⟨z,h,t⟩
    rcases List.sublist_cons_iff.mp h with r|⟨w,rfl,r⟩
    · exact .inl ⟨z,r,t⟩
    · exact .inr ⟨w,r,by rwa [List.append_cons] at t⟩

private theorem all_cons (a : α) (us vs : List α) (P : List α → Prop) :
    ((∀ z, z.Sublist vs → P (us ++ z)) ∧ (∀ z, z.Sublist vs → P (us ++ [a] ++ z))) ↔
      ∀ z, z.Sublist (a::vs) → P (us ++ z) := by
  constructor
  · intro h z m
    rcases List.sublist_cons_iff.mp m with r|⟨w,rfl,r⟩
    · exact h.1 z r
    · rw [List.append_cons]; exact h.2 w r
  · exact fun h => ⟨fun z r => h z (r.cons a),fun z r => by
      rw [← List.append_cons]; exact h _ (r.cons₂ a)⟩

variable (G : Table V) (k : Nat) [DecidableEq V] {n : Nat}
    (es : G.es.length ≤ n) (vs : G.vs.length ≤ n) (ok : G.well)

include es in
private theorem cuts (t : Test V) (small : t.load ≤ 2*n) (c rest : List V)
    (h : c.length + rest.length ≤ n) :
    G.Computes k n (rest.length+1) (.cuts t c rest)
      (∀ z, z.Sublist rest → G.test t (c ++ z) = true) := by
  induction rest generalizing c with
  | nil =>
    apply Computes.ret es (by simp only [Job.load]; omega) (by rw [next,dispatch])
    simp
  | cons v vs ih =>
    rw [List.length_cons] at h ⊢
    have no := ih c (by omega)
    have yes := ih (c ++ [v]) (by simp; omega)
    exact (Computes.fork (j := .cuts t c (v::vs)) es (by simp [Job.load]; omega)
      (both := true) (by rw [next,dispatch]) no yes).iff (all_cons v c vs (fun z => G.test t z = true))

include es vs

private theorem walls (t : Test V) (small : t.load ≤ 2*n) :
    G.Computes k n (n+1) (.cuts t [] G.vs)
      (∀ z, z.Sublist G.vs → G.test t z = true) := by
  simpa only [List.nil_append] using
    (G.cuts k es t small [] G.vs (by simpa using vs)).weaken (l := n+1) (by omega)

private theorem roots (x : Mask V) (hx : x.length ≤ n) (rs rest : List V)
    (h : rs.length + rest.length ≤ n) :
    G.Computes k n (n+2+rest.length) (.roots x rs rest)
      (∃ z, z.Sublist rest ∧ (rs ++ z).length ≤ k ∧
        ∀ c, c.Sublist G.vs → G.wall x (rs ++ z) c = true) := by
  induction rest generalizing rs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,List.sublist_nil,exists_eq_left,List.append_nil] at h ⊢
    by_cases b : rs.length ≤ k
    · rw [and_iff_right b]
      exact Computes.call es (by simp [Job.load]; omega) (by rw [next,dispatch,if_pos b])
        (G.walls k es vs (.roots x rs) (by rw [Test.load]; omega))
    · exact Computes.ret es (by simp [Job.load]; omega) (by rw [next,dispatch,if_neg b]) (by simp [b])
  | cons v vs ih =>
    rw [List.length_cons] at h ⊢
    have no := ih rs (by omega)
    have yes := ih (rs ++ [v]) (by simp; omega)
    exact (Computes.fork (j := .roots x rs (v::vs)) es (by simp [Job.load]; omega)
      (both := false) (by rw [next,dispatch]) no yes).iff (some_cons v rs vs
        (fun u => u.length ≤ k ∧ ∀ c : List V, c.Sublist G.vs → G.wall x u c = true))

include ok

private theorem check_cover (x : Mask V) (hx : x.length ≤ n) (support : G.supports (mark x)) :
    G.Computes k n (2*n+2) (.roots x [] G.vs) (G.covered (mark x) k) := by
  rw [G.cover_iff ok support]
  simpa only [List.nil_append] using
    (G.roots k es vs x hx [] G.vs (by simpa using vs)).weaken (l := 2*n+2) (by omega)

private theorem edge (x y : Mask V) (hx : x.length ≤ n) (hy : y.length ≤ n)
    (a : G.supports (mark x)) (b : G.supports (mark y)) :
    G.Computes k n (n+2) (.edge x y) (mark x = mark y ∨ G.move (mark x) (mark y)) := by
  rw [← same_iff,G.move_iff ok a b]
  have small : (Job.edge (V := V) x y).load ≤ 4*n := by rw [Job.load]; omega
  cases h : same x y
  · cases r : G.localMove x y
    · exact Computes.ret (v := false) es small (by simp [next,dispatch,h,r]) (by simp)
    · simp only [Bool.false_eq_true,false_or,true_and]
      exact Computes.call es small (by simp [next,dispatch,h,r])
        (G.walls k es vs (.cycle x y) (by rw [Test.load]; omega))
  · exact Computes.ret (v := true) es small (by simp [next,dispatch,h]) (by simp)

def height (n i : Nat) := 2*n+3 + i*(n+2)

private theorem base (x y : Mask V) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    G.Computes k n (height n 0) (.search 0 x y) (G.query k x y 0) := by
  rw [height,Nat.zero_mul,Nat.add_zero,query,Nat.pow_zero,one_step,allowed,allowed]
  have small : (Job.search (V := V) 0 x y).load ≤ 4*n := by rw [Job.load]; omega
  by_cases e : (G.degree x && G.degree y) = true
  · obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
    have f := (G.degree_iff _).mp a
    have g := (G.degree_iff _).mp b
    rw [and_iff_right f,and_iff_right g]
    exact Computes.three es small (by rw [next,dispatch,if_pos e])
      (G.check_cover k es vs ok x hx f.1) (G.check_cover k es vs ok y hy g.1)
      ((G.edge k es vs ok x y hx hy f.1 g.1).weaken (by omega))
  · apply Computes.ret es small (by rw [next,dispatch,if_neg e])
    exact iff_of_false (by decide) (fun h => e ((Bool.and_eq_true _ _).mpr
      ⟨(G.degree_iff _).mpr h.1.1,(G.degree_iff _).mpr h.2.1.1⟩))

omit ok vs in
private theorem mids (i : Nat) (hi : i ≤ n) (x y : Mask V) (hx : x.length ≤ n) (hy : y.length ≤ n)
    (ih : ∀ a b : Mask V, a.length ≤ n → b.length ≤ n →
      G.Computes k n (height n i) (.search i a b) (G.query k a b i))
    (z rest : Mask V) (h : z.length + rest.length ≤ n) :
    G.Computes k n (height n i+1+rest.length) (.mids i x y z rest)
      (∃ u, u.Sublist rest ∧ G.query k x (z ++ u) i ∧ G.query k (z ++ u) y i) := by
  induction rest generalizing z with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,List.sublist_nil,exists_eq_left,List.append_nil] at h ⊢
    exact Computes.fork (both := true) es (by simp [Job.load]; omega) (by rw [next,dispatch])
      (ih _ _ hx h) (ih _ _ h hy)
  | cons e rest ih' =>
    rw [List.length_cons] at h ⊢
    have no := ih' z (by omega)
    have yes := ih' (z ++ [e]) (by simp; omega)
    exact (Computes.fork (j := .mids i x y z (e::rest)) es (by simp [Job.load]; omega)
      (both := false) (by rw [next,dispatch]) no yes).iff
      (some_cons e z rest (fun u => G.query k x u i ∧ G.query k u y i))

theorem search (i : Nat) (hi : i ≤ n) (x y : Mask V) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    G.Computes k n (height n i) (.search i x y) (G.query k x y i) := by
  induction i generalizing x y with
  | zero => exact G.base k es vs ok x y hx hy
  | succ i ih =>
    have l : i ≤ n := by omega
    have sub := G.mids k es i l x y hx hy (ih l) [] G.es (by simpa using es)
    have r := Computes.call (j := .search (i+1) x y) es (by rw [Job.load]; omega)
      (by rw [next,dispatch]) sub
    rw [G.halve]
    simpa only [List.nil_append] using r.weaken (l := height n (i+1))
      (by unfold height; rw [Nat.succ_mul i (n+2)]; omega)

omit es vs ok
def input (x y : Mask V) := G.vs.length + G.es.length + x.length + y.length
def space (n : Nat) := height n n * width n

def decideReach (x y : Mask V) :=
  let n := G.input x y
  G.run k (height n n) (space n) (.search G.es.length x y)

include ok in
/-- The resource-limited interpreter returns a bit, never an overflow.
This is membership for explicit graph tables, without a hardness premise. -/
theorem membership (x y : Mask V) :
    ∃ b, G.decideReach k x y = some b ∧
      (b = true ↔ Reach (G.allowed k) G.move (mark x) (mark y)) := by
  let n := G.input x y
  have m : G.es.length ≤ n := by unfold n input; omega
  have r := G.search k (n := n) m (by unfold n input; omega) ok _ m x y
    (by unfold n input; omega) (by unfold n input; omega)
  have t : height n G.es.length ≤ height n n :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ m) _
  rw [G.bound]
  exact (r.weaken t).value _ _ (Nat.le_refl _) (Nat.le_refl _)

/-- Reserve two more cells per input record for building the address lists. -/
def storage (n : Nat) := 2*n + space n

theorem polynomial (n : Nat) : storage n ≤ 96*(n+1)^3 := by
  have depth : height n n ≤ 3*(n+1)^2 := by
    simp only [height,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have frame : 2*n + width n ≤ 32*(n+1) := by unfold width; omega
  have h : 0 < height n n := by unfold height; omega
  apply Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left (2*n) h)
    (Nat.le_refl (space n)))
  rw [space,← Nat.mul_add]
  refine Nat.le_trans (Nat.mul_le_mul depth frame) ?_
  rw [Nat.mul_mul_mul_comm,← Nat.pow_succ]; exact Nat.le_refl _

#print axioms search
#print axioms membership
#print axioms polynomial
end Exchange.Table
