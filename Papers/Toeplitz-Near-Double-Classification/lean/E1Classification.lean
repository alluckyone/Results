import TwoFactors
import Std.Tactic
set_option maxHeartbeats 4000000

namespace E1Classification
open TwoJump

def L (a : Nat) := 3*a-1
def B (a : Nat) := 2*a-1

/-- Exactly the ordinary-difference graph; no periodic wrap edges are added. -/
def rowAdj (a r s p q : Nat) : Prop :=
  (r+a < L a ∧ s=r+a ∧ (q=p ∨ q+1=p)) ∨
  (L a ≤ r+a ∧ s=r+a-L a ∧ (q=p+1 ∨ q=p))

def level (a r p : Nat) := r+p*L a

/-- Directed forward seam geometry, in both directions. -/
theorem forward_seam (a r s p q : Nat) (ha : 4 ≤ a)
    (hr : r < L a) (hs : s < L a)
    (hnext : s = (r+a) % L a) :
    Adj a (B a) (level a r p) (level a s q) ↔ rowAdj a r s p q := by
  have hL : 0 < L a := by unfold L; omega
  have hLt : a < L a := by unfold L; omega
  have hBL : B a+a=L a := by unfold B L; omega
  have le_mul (x y : Nat) (h : x ≤ y) : x * L a ≤ y * L a :=
    Nat.mul_le_mul_right _ h
  have step (x : Nat) : (x+1)*L a=x*L a+L a := by rw [Nat.add_mul]; simp
  by_cases h : r+a < L a
  · rw [Nat.mod_eq_of_lt h] at hnext
    subst s
    simp only [rowAdj, h, true_and, false_and, or_false]
    unfold Adj level
    have hnot : ¬ L a ≤ r+a := by omega
    simp only [hnot, false_and, or_false]
    constructor
    · intro H
      rcases Nat.lt_trichotomy p q with hp | hp | hp
      · have e := le_mul (p+1) q (by omega)
        rw [step] at e
        rcases H with H|H|H|H <;> omega
      · exact Or.inl hp.symm
      · by_cases e : q+1=p
        · exact Or.inr e
        · have e2 := le_mul (q+2) p (by omega)
          rw [show q+2=(q+1)+1 by omega, step, step] at e2
          rcases H with H|H|H|H <;> omega
    · rintro (rfl|e)
      · left; omega
      · right; right; right
        rw [← e, step]
        omega
  · have hge : L a ≤ r+a := by omega
    have he : (r+a) % L a = r+a-L a := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [he] at hnext
    subst s
    simp only [rowAdj, h, false_and, false_or, hge, true_and]
    unfold Adj level
    constructor
    · intro H
      rcases Nat.lt_trichotomy p q with hp | hp | hp
      · by_cases e : q=p+1
        · exact Or.inl e
        · have e2 := le_mul (p+2) q (by omega)
          rw [show p+2=(p+1)+1 by omega, step, step] at e2
          rcases H with H|H|H|H <;> omega
      · exact Or.inr hp.symm
      · have e := le_mul (q+1) p (by omega)
        rw [step] at e
        rcases H with H|H|H|H <;> omega
    · rintro (e|rfl)
      · left; rw [e, step]; omega
      · right; right; right; omega

/-- The successor permutation of residues is explicit: (x,x+a,x+2a)
for x < a-1, then (a-1,2a-1), returning to 0. -/
theorem successor_triple (a x : Nat) (ha : 4 ≤ a) (hx : x < a-1) :
    (x+a) % L a = x+a ∧
    (x+a+a) % L a = x+2*a ∧
    (x+2*a+a) % L a=x+1 := by
  unfold L
  refine ⟨Nat.mod_eq_of_lt (by omega), ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem successor_pair (a : Nat) (ha : 4 ≤ a) :
    (a-1+a) % L a = 2*a-1 ∧ (2*a-1+a) % L a=0 := by
  unfold L
  rw [Nat.mod_eq_of_lt (by omega), show 2*a-1+a=3*a-1 by omega, Nat.mod_self]
  omega

/-- Every residue lies in exactly one of the three bands of the word. -/
theorem residue_bands (a r : Nat) (ha : 4 ≤ a) (hr : r < L a) :
    (∃ x, x<a ∧ r=x) ∨ (∃ x, x<a ∧ r=x+a) ∨
      (∃ x, x<a-1 ∧ r=x+2*a) := by
  unfold L at hr
  by_cases h : r<a
  · exact Or.inl ⟨r,h,rfl⟩
  · by_cases h' : r<2*a
    · exact Or.inr (Or.inl ⟨r-a,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨r-2*a,by omega,by omega⟩)

/-- For n=qL+s a column has q or q+1 levels, no hidden assumption on the graph. -/
theorem height (a r p q s : Nat) (ha : 4 ≤ a) (hr : r<L a) (hs : s<L a) :
    level a r p < q*L a+s ↔ p<q ∨ (p=q ∧ r<s) := by
  have hL : 0<L a := by unfold L; omega
  have step (x : Nat) : (x+1)*L a=x*L a+L a := by rw [Nat.add_mul]; simp
  unfold level
  rcases Nat.lt_trichotomy p q with h|h|h
  · have e := Nat.mul_le_mul_right (L a) (show p+1≤q by omega)
    rw [step] at e
    simp [h]; omega
  · subst p; simp; omega
  · have e := Nat.mul_le_mul_right (L a) (show q+1≤p by omega)
    rw [step] at e
    constructor
    · intro H; omega
    · intro H; omega

/-- If s=ja+t, the j-th band alone depends on x<t. -/
theorem threshold (a x i j t : Nat) (_ha : 4 ≤ a) (hx : x<a)
    (ht : t<a) :
    x+i*a < j*a+t ↔ i<j ∨ (i=j ∧ x<t) := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have e := Nat.mul_le_mul_right a (show i+1≤j by omega)
    rw [Nat.add_mul] at e
    simp at e
    simp [h]; omega
  · subst i; simp; omega
  · have e := Nat.mul_le_mul_right a (show j+1≤i by omega)
    rw [Nat.add_mul] at e
    simp at e
    constructor
    · intro H; omega
    · intro H; omega

/-- Below L, either vertex 0 or vertex a-1 has degree at most 1,
so no spanning 2-factor exists (positive orders only). -/
theorem belowL_no_factor (a n : Nat) (ha : 4≤a) (hn : 0<n) (h : n<L a) :
    ¬ TwoFactor a (B a) n := by
  rintro ⟨A,C,hA,hC,hd⟩
  have H : ∀ x, n≤x+a → A x=false := by
    intro x hx; cases e : A x <;> simp
    have := hA x e; omega
  have K : ∀ x, n≤x+B a → C x=false := by
    intro x hx; cases e : C x <;> simp
    have := hC x e; omega
  unfold L at h
  by_cases hn2 : n≤a-1
  · have D := hd 0 hn
    have e1 := H 0 (by omega)
    have e2 := K 0 (by unfold B; omega)
    have na : ¬ a≤0 := by omega
    have nb : ¬ B a≤0 := by unfold B; omega
    simp [deg2,e1,e2,na,nb] at D
  · have D := hd (a-1) (by omega)
    have e2 := K (a-1) (by unfold B; omega)
    have na : ¬ a≤a-1 := by omega
    have nb : ¬ B a≤a-1 := by unfold B; omega
    simp [deg2,e2,na,nb] at D
    cases e : A (a-1) <;> simp [e] at D

/-- Unique row/residue representation of every original vertex. -/
theorem coord_roundtrip (a x : Nat) :
    level a (x % L a) (x / L a) = x := by
  unfold level
  rw [Nat.mul_comm (x / L a), Nat.mod_add_div]

theorem coord_inverse (a r p : Nat) (ha : 4≤a) (hr : r<L a) :
    level a r p % L a = r ∧ level a r p / L a = p := by
  have hL : 0<L a := by unfold L; omega
  unfold level
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, Nat.zero_add]
  exact ⟨rfl,rfl⟩

/-- Exact bidirectional graph translation: every original edge is a
forward or backward seam, and no spurious wraparound edge is introduced. -/
theorem edge_seams (a x y : Nat) (ha : 4≤a) :
    Adj a (B a) x y ↔
    rowAdj a (x % L a) (y % L a) (x / L a) (y / L a) ∨
    rowAdj a (y % L a) (x % L a) (y / L a) (x / L a) := by
  have hL : 0<L a := by unfold L; omega
  have hb : B a+a=L a := by unfold B L; omega
  have hx := Nat.mod_lt x hL
  have hy := Nat.mod_lt y hL
  have H (x y : Nat) (h : Adj a (B a) x y)
      (he : y % L a = (x % L a+a) % L a) :
      rowAdj a (x % L a) (y % L a) (x/L a) (y/L a) := by
    apply (forward_seam a _ _ _ _ ha (Nat.mod_lt x hL) (Nat.mod_lt y hL) he).mp
    simpa only [coord_roundtrip] using h
  constructor
  · intro h
    rcases h with h|h|h|h
    · exact Or.inl (H x y (Or.inl h) (by rw [Nat.mod_add_mod,h]))
    · exact Or.inr (H y x (Or.inl h) (by rw [Nat.mod_add_mod,h]))
    · refine Or.inr (H y x (Or.inr (Or.inr (Or.inr h))) ?_)
      rw [Nat.mod_add_mod, ←h, Nat.add_assoc, hb, Nat.add_mod_right]
    · refine Or.inl (H x y (Or.inr (Or.inr (Or.inr h))) ?_)
      rw [Nat.mod_add_mod, ←h, Nat.add_assoc, hb, Nat.add_mod_right]
  · intro h
    have next (r s p q : Nat) (hr : r<L a) (hs : s<L a)
      (h : rowAdj a r s p q) : s = (r+a)%L a := by
      rcases h with ⟨h1,h2,_⟩|⟨h1,h2,_⟩
      · rw [Nat.mod_eq_of_lt h1]; exact h2
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; exact h2
    rcases h with h|h
    · have e := (forward_seam a _ _ _ _ ha hx hy (next _ _ _ _ hx hy h)).mpr h
      simpa only [coord_roundtrip] using e
    · have e := (forward_seam a _ _ _ _ ha hy hx (next _ _ _ _ hy hx h)).mpr h
      simp only [coord_roundtrip, Adj] at e ⊢
      omega

/-- The verdict table on reduced words, before finite-state verification. -/
def tableHam (q j t u : Nat) : Prop :=
  if q=1 then j=0 ∧ t=0
  else if q=2 ∧ j=0 then t=0 ∨ t=2 ∨ u=0
  else if q=2 ∧ j=1 then t%2=1 ∨ u=1
  else if q=3 ∧ j=1 then t%2=1 ∨ u%2=1
  else t%2=0 ∨ u%2=0

def tableGap (q j t u : Nat) : Prop :=
  (q=2 ∧ j=0 ∧ 4≤t ∧ t%2=0 ∧ 1≤u) ∨
  (q=2 ∧ j=1 ∧ t%2=0 ∧ 3≤u ∧ u%2=1)

def claimedHam (a n : Nat) : Prop :=
  n=L a ∨
  (a%2=1 ∧ n%2=0 ∧ 3*B a<n ∧
      ¬(∃ c, n=3*B a+c ∧ c%2=1 ∧ 5≤c ∧ c≤a-2)) ∨
  (a%2=0 ∧ (4*B a≤n ∨ n=3*B a+1 ∨ n=3*B a+3 ∨
    ∃ c, n=3*B a+c ∧ c%2=0 ∧ a≤c ∧ c<B a))

def claimedGap (a n : Nat) : Prop :=
  ∃ c, n=3*B a+c ∧ c%2=1 ∧ 5≤c ∧
    ((a%2=1 ∧ c≤a-2) ∨ (a%2=0 ∧ c≤2*a-3))

theorem claimedHam_arith (a n : Nat) :
    claimedHam a n ↔
    n=L a ∨
      (a%2=1 ∧ n%2=0 ∧ 3*B a<n ∧
       ¬((n-3*B a)%2=1 ∧ 5≤n-3*B a ∧ n-3*B a≤a-2)) ∨
      (a%2=0 ∧ (4*B a≤n ∨ n=3*B a+1 ∨ n=3*B a+3 ∨
       (3*B a≤n ∧ (n-3*B a)%2=0 ∧ a≤n-3*B a ∧ n-3*B a<B a))) := by
  have H1 : (∃ c, n=3*B a+c ∧ c%2=1 ∧ 5≤c ∧ c≤a-2) ↔
      ((n-3*B a)%2=1 ∧ 5≤n-3*B a ∧ n-3*B a≤a-2) := by
    constructor
    · rintro ⟨c,h,h1,h2,h3⟩; have e : n-3*B a=c := by omega
      rw [e]; exact ⟨h1,h2,h3⟩
    · rintro ⟨h1,h2,h3⟩; exact ⟨n-3*B a,by omega,h1,h2,h3⟩
  have H2 : (∃ c, n=3*B a+c ∧ c%2=0 ∧ a≤c ∧ c<B a) ↔
      (3*B a≤n ∧ (n-3*B a)%2=0 ∧ a≤n-3*B a ∧ n-3*B a<B a) := by
    constructor
    · rintro ⟨c,h,h1,h2,h3⟩; have e : n-3*B a=c := by omega
      exact ⟨by omega,by simpa [e],by simpa [e],by simpa [e]⟩
    · rintro ⟨h,h1,h2,h3⟩; exact ⟨n-3*B a,by omega,h1,h2,h3⟩
  simp only [claimedHam,H1,H2]

theorem claimedGap_arith (a n : Nat) :
    claimedGap a n ↔
      (n-3*B a)%2=1 ∧ 5≤n-3*B a ∧
      ((a%2=1 ∧ n-3*B a≤a-2) ∨ (a%2=0 ∧ n-3*B a≤2*a-3)) := by
  unfold claimedGap
  constructor
  · rintro ⟨c,h,h1,h2,h3⟩; have e : n-3*B a=c := by omega
    rw [e]; exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨n-3*B a,by omega,h1,h2,h3⟩

/-- All arithmetic branches of the classification follow from the table
for every valid parameter (not just finitely sampled orders). -/
theorem table_to_claim (a n q j t u : Nat)
    (ha : 4≤a) (hq : 1≤q ∧ q≤3) (hj : j≤2)
    (ht : t+u=a-1) (hs : j=2 → 1≤u)
    (hn : n=q*L a+j*a+t) :
    (tableHam q j t u ↔ claimedHam a n) ∧
    (tableGap q j t u ↔ claimedGap a n) := by
  rw [claimedHam_arith, claimedGap_arith]
  have qc : q=1 ∨ q=2 ∨ q=3 := by omega
  have jc : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases qc with rfl|rfl|rfl <;> rcases jc with rfl|rfl|rfl <;>
    simp only [tableHam,tableGap,L,B] at *
  all_goals
    subst n
    simp at *
    all_goals omega

/-- Reduction retaining small exceptions, parity, and feasibility. -/
def reduce (x : Nat) : Nat := if x<6 then x else 6+x%2

theorem reduce_bounds (x : Nat) :
    reduce x<8 ∧ (reduce x=0 ↔ x=0) ∧ (reduce x=1 ↔ x=1) ∧
    (reduce x=2 ↔ x=2) ∧ (reduce x%2=x%2) ∧ (3≤reduce x ↔ 3≤x) ∧
    (4≤reduce x ↔ 4≤x) := by
  unfold reduce
  split <;> omega

theorem reduction_preserves_validity (t u j : Nat) :
    (3≤t+u ∧ (j=2 → 1≤u)) ↔
      (3≤reduce t+reduce u ∧ (j=2 → 1≤reduce u)) := by
  unfold reduce; split <;> split <;> omega

theorem table_reduce (q j t u : Nat) :
    (tableHam q j t u ↔ tableHam q j (reduce t) (reduce u)) ∧
    (tableGap q j t u ↔ tableGap q j (reduce t) (reduce u)) := by
  rcases reduce_bounds t with ⟨_,ht0,ht1,ht2,htp,ht3,ht4⟩
  rcases reduce_bounds u with ⟨_,hu0,hu1,hu2,hup,hu3,hu4⟩
  have huPos : 1≤reduce u ↔ 1≤u := by omega
  simp only [tableHam,tableGap,ht0,ht1,ht2,htp,ht3,ht4,hu0,hu1,hu2,hup,hu3,hu4,huPos]
  exact ⟨trivial,trivial⟩

def iterate {α : Type} (f : α → α) (s : α) : Nat → α
  | 0 => s
  | n+1 => f (iterate f s n)

theorem period_step {α : Type} (f : α→α) (s : α) (h : iterate f s 6 = iterate f s 8)
    (k : Nat) : iterate f s (6+k) = iterate f s (8+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Nat.add_succ, iterate]
    exact congrArg f ih

theorem orbit_reduce {α : Type} (f : α→α) (s : α)
    (h : iterate f s 6 = iterate f s 8) (n : Nat) :
    iterate f s n = iterate f s (reduce n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n<8
    · have e : reduce n=n := by unfold reduce; split <;> omega
      rw [e]
    · have p := period_step f s h (n-8)
      have e1 : 6+(n-8)=n-2 := by omega
      have e2 : 8+(n-8)=n := by omega
      rw [e1,e2] at p
      have e3 : reduce (n-2)=reduce n := by unfold reduce; split <;> split <;> omega
      rw [← p,ih (n-2) (by omega),e3]

/-- A finite certificate with all representative first orbits and all
representative second orbits suffices for every (possibly unbounded) exponent.
The particular functions and verdicts must still be verified separately. -/
theorem two_orbit_reduction {α : Type} (f g : α→α) (s : α)
    (Hf : iterate f s 6=iterate f s 8)
    (Hg : ∀ t, t<8 → iterate g (iterate f s t) 6=iterate g (iterate f s t) 8)
    (t u : Nat) :
    iterate g (iterate f s t) u =
      iterate g (iterate f s (reduce t)) (reduce u) := by
  rw [orbit_reduce f s Hf t]
  exact orbit_reduce g _ (Hg _ (reduce_bounds t).1) u

end E1Classification
#print axioms E1Classification.forward_seam
#print axioms E1Classification.successor_triple
#print axioms E1Classification.successor_pair
#print axioms E1Classification.residue_bands
#print axioms E1Classification.height
#print axioms E1Classification.threshold
#print axioms E1Classification.belowL_no_factor

#print axioms E1Classification.coord_roundtrip
#print axioms E1Classification.coord_inverse
#print axioms E1Classification.edge_seams
#print axioms E1Classification.table_to_claim

#print axioms E1Classification.reduce_bounds
#print axioms E1Classification.reduction_preserves_validity
#print axioms E1Classification.table_reduce
#print axioms E1Classification.orbit_reduce
#print axioms E1Classification.two_orbit_reduction
