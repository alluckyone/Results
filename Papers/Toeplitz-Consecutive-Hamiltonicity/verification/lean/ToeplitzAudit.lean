import Std

set_option autoImplicit false

namespace ToeplitzAudit

/-- Sections 2 and 6: a generic degree-count obstruction, at the level
    of the degree-sum identities. Counts are integers to avoid truncation. -/
theorem no_factor_of_partition_counts
    (P Q ePP eQQ ePQ gPP : Int)
    (hp : 2*P = 2*ePP+ePQ) (hq : 2*Q = 2*eQQ+ePQ)
    (hn : 0 ≤ eQQ) (hu : ePP ≤ gPP) : P-Q ≤ gPP := by
  omega

theorem tight_partition_forces_counts
    (P Q ePP eQQ ePQ gPP : Int)
    (hp : 2*P = 2*ePP+ePQ) (hq : 2*Q = 2*eQQ+ePQ)
    (hn : 0 ≤ eQQ) (hu : ePP ≤ gPP) (ht : P-Q = gPP) :
    ePP = gPP ∧ eQQ = 0 := by
  omega

/-- The three arithmetic certificate endpoints in Section 2. The geometric
    statements establishing the edge counts are not hypotheses proved here. -/
theorem small_remainder_gap (q r : Int) (hr : 0 < r) :
    q + r > q := by omega

theorem middle_remainder_gap (a q lp lq : Int) (h : q < a) :
    a + lp - lq > lp + q - lq := by omega

theorem large_remainder_gap (q m r : Int) (hr : r < m) :
    q + 1 + m - r > q + 1 := by omega

/-- The paper's two partial reflections are represented by their full integer
    extensions; being a legal partial move is an additional restriction. -/
def A (c d : Int) : Int := c - d
def B (c s d : Int) : Int := c - 2*s - d

theorem A_involutive (c d : Int) : A c (A c d) = d := by
  unfold A; omega

theorem B_involutive (c s d : Int) : B c s (B c s d) = d := by
  unfold B; omega

theorem A_no_fixed (k d : Int) : A (2*k+1) d ≠ d := by
  unfold A; omega

theorem B_no_fixed (k s d : Int) : B (2*k+1) s d ≠ d := by
  unfold B; omega

theorem AB_shift (c s d : Int) : A c (B c s d) = d + 2*s := by
  unfold A B; omega

theorem BA_shift (c s d : Int) : B c s (A c d) = d - 2*s := by
  unfold A B; omega

def iterate (f : Int → Int) : Nat → Int → Int
  | 0, d => d
  | n+1, d => f (iterate f n d)

theorem iterate_increases (f : Int → Int) (hf : ∀ x, x < f x) (d : Int) :
    ∀ n : Nat, d < iterate f (n+1) d := by
  intro n
  induction n with
  | zero => exact hf d
  | succ n ih =>
    exact Int.lt_trans ih (hf (iterate f (n+1) d))

theorem iterate_decreases (f : Int → Int) (hf : ∀ x, f x < x) (d : Int) :
    ∀ n : Nat, iterate f (n+1) d < d := by
  intro n
  induction n with
  | zero => exact hf d
  | succ n ih =>
    exact Int.lt_trans (hf (iterate f (n+1) d)) ih

/-- Section 4.4: a nonempty even-length alternating walk in the abstract
    two-reflection model cannot return to its start, in either phase. -/
theorem alternating_no_return (c s d : Int) (hs : 0 < s) (n : Nat) :
    iterate (fun x => A c (B c s x)) (n+1) d ≠ d ∧
    iterate (fun x => B c s (A c x)) (n+1) d ≠ d := by
  have h₁ : ∀ x : Int, x < A c (B c s x) := by
    intro x; rw [AB_shift]; omega
  have h₂ : ∀ x : Int, B c s (A c x) < x := by
    intro x; rw [BA_shift]; omega
  have h₃ := iterate_increases _ h₁ d n
  have h₄ := iterate_decreases _ h₂ d n
  omega

/-- Degree-one stubs numbered consecutively around the square. -/
def terminalIndex (L U s i : Int) : Int :=
  if i < s then U-i else L+i-s

/-- The arithmetic bridge between cyclic stub order and the routing orbit. -/
theorem terminal_index_bridge (L U c s i : Int) (h : L+U=c-s) :
    terminalIndex L U s i = U-i ∨
    terminalIndex L U s i = A c (U-i)-2*s := by
  unfold terminalIndex A
  split <;> omega

/-- The predicted endpoint label solves the unwrapped reflection equation. -/
theorem reflection_label_identity (U c i j : Int) :
    U-j = A c (U-i) ↔ j = 2*U-c-i := by
  unfold A; omega

/-- Section 3: these are the distances of the removed and inserted edges.
    This arithmetic lemma does not formalize path connectivity after splicing. -/
theorem splice_edge_lengths (a n : Int) :
    (n-1)-(n-1-a) = a ∧ (n+a)-n = a ∧
    n-(n-1-a) = a+1 ∧ (n+a)-(n-1) = a+1 := by
  omega

/-- The undirected edge relation on the intended finite graph. -/
abbrev adj (a : Nat) (x y : Nat) : Prop :=
  x-y = a ∨ y-x = a ∨ x-y = a+1 ∨ y-x = a+1

/-- Explicit cycle certificate: every vertex is a label in range, there
    are no repeated vertices, all vertices in the range occur, and each
    consecutive edge (including the wrap) has an allowed length. -/
def edgeOK (a : Nat) (xy : Nat × Nat) : Bool :=
  decide (adj a xy.1 xy.2)

def checkCycle (a n : Nat) (l : List Nat) : Bool :=
  (3 ≤ n) && (l.length == n) && decide l.Nodup &&
  l.all (fun v => v < n) && (List.range n).all (fun v => l.contains v) &&
  (l.zip (l.drop 1 ++ l.take 1)).all (edgeOK a)

theorem central_a2_certificate :
    checkCycle 2 12 [0,2,5,7,10,8,11,9,6,4,1,3] = true := by decide

theorem later_central_a1_certificate :
    checkCycle 1 7 [0,1,3,5,6,4,2] = true := by decide

#print axioms no_factor_of_partition_counts
#print axioms tight_partition_forces_counts
#print axioms alternating_no_return
#print axioms terminal_index_bridge
#print axioms reflection_label_identity
#print axioms splice_edge_lengths
#print axioms central_a2_certificate
#print axioms later_central_a1_certificate

/-- The residue orbit of an index under reflection; the period is 2*s
    when applying this definition to the paper. -/
def Orbit (c m x y : Int) : Prop :=
  y % m = x % m ∨ y % m = (c-x) % m

theorem mod_reflect (c m x y : Int) (h : x % m = y % m) :
    (c-x) % m = (c-y) % m := by
  rw [Int.sub_emod c x m, Int.sub_emod c y m, h]

theorem orbit_symm (c m x y : Int) (h : Orbit c m x y) : Orbit c m y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · have h' := mod_reflect c m y (c-x) h
    have hh : c-(c-x) = x := by omega
    rw [hh] at h'
    exact Or.inr h'.symm

theorem orbit_trans (c m x y z : Int) (h : Orbit c m x y)
    (k : Orbit c m y z) : Orbit c m x z := by
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (k.trans h)
  · exact Or.inr (k.trans (mod_reflect c m y x h))
  · exact Or.inr (k.trans h)
  · have v := k.trans (mod_reflect c m y (c-x) h)
    have hh : c-(c-x) = x := by omega
    rw [hh] at v
    exact Or.inl v

theorem sub_period (x m : Int) : (x-m) % m = x % m := by
  have hh : x-m = x + m * (-1) := by omega
  rw [hh, Int.add_mul_emod_self_left]

theorem terminal_orbit (L U c s i : Int) (h : L+U=c-s) :
    Orbit c (2*s) (U-i) (terminalIndex L U s i) := by
  rcases terminal_index_bridge L U c s i h with k | k
  · exact Or.inl (congrArg (fun v : Int => v % (2*s)) k)
  · apply Or.inr
    rw [k, sub_period]
    rfl

theorem A_preserves_orbit (c s d : Int) : Orbit c (2*s) d (A c d) := by
  exact Or.inr rfl

theorem B_preserves_orbit (c s d : Int) : Orbit c (2*s) d (B c s d) := by
  apply Or.inr
  have h : B c s d = c-d-2*s := by unfold B; omega
  rw [h, sub_period]

/-- Exact terminal pairing formula from the paper (equation 5),
    conditional on the geometric port correspondence and same-orbit result. -/
theorem terminal_pairing (L U c s i j : Int) (h : L+U=c-s)
    (hi : 0 ≤ i ∧ i < 2*s) (hj : 0 ≤ j ∧ j < 2*s) (hd : i ≠ j)
    (ho : Orbit c (2*s) (terminalIndex L U s i) (terminalIndex L U s j)) :
    j = (2*U-c-i) % (2*s) := by
  have li := terminal_orbit L U c s i h
  have lj := terminal_orbit L U c s j h
  have H := orbit_trans c (2*s) (U-i) (terminalIndex L U s j) (U-j)
    (orbit_trans c (2*s) (U-i) (terminalIndex L U s i) (terminalIndex L U s j) li ho)
    (orbit_symm c (2*s) (U-j) (terminalIndex L U s j) lj)
  rcases H with H | H
  · have k := mod_reflect U (2*s) (U-j) (U-i) H
    have h1 : U-(U-j)=j := by omega
    have h2 : U-(U-i)=i := by omega
    rw [h1, h2, Int.emod_eq_of_lt hj.1 hj.2, Int.emod_eq_of_lt hi.1 hi.2] at k
    exact False.elim (hd k.symm)
  · have k := mod_reflect U (2*s) (U-j) (c-(U-i)) H
    have h1 : U-(U-j)=j := by omega
    have h2 : U-(c-(U-i))=2*U-c-i := by omega
    rw [h1, h2, Int.emod_eq_of_lt hj.1 hj.2] at k
    exact k

theorem later_central_a2_certificate :
    checkCycle 2 17 [0,3,1,4,6,9,12,15,13,16,14,11,8,10,7,5,2] = true := by decide

#print axioms terminal_pairing
#print axioms later_central_a2_certificate

/-- Lower-cap endpoint formula in the routing coordinates. The fact that the
    geometry follows this path is separate from these checked equations. -/
theorem lower_cap_port_arithmetic (p W I J : Int)
    (hp : p = 0 ∨ p = 1) (hI : 1 ≤ I ∧ I ≤ W)
    (phase : I % 2 = p) (jdef : J = I-2+2*p) :
    0 ≤ J ∧ J < W-1+2*p ∧ J % 2 = p ∧
    (1-J-p)/2 = A (1-2*p) ((I-p)/2) := by
  unfold A
  rcases hp with rfl | rfl <;> omega

/-- Upper-cap correspondence of the two routing-band output indices. -/
theorem upper_cap_port_arithmetic (a p s h R I J : Int)
    (hh : h = a+1-p-s) (hR : R = a+s+p)
    (phase : (I+R-p) % 2 = 0) (jdef : J = I+2*s-1) :
    (h-J-p)/2 + (I-R-p)/2 = 1-2*p-2*s := by
  omega

/-- The degree-count obstruction applies whenever either certificate side
    strictly beats the graph's number of edges internal to P. -/
theorem degree_certificate_rules_out_factor
    (P Q ePP eQQ ePQ gPP : Int)
    (hp : 2*P = 2*ePP+ePQ) (hq : 2*Q = 2*eQQ+ePQ)
    (hn : 0 ≤ eQQ) (hu : ePP ≤ gPP) (hgap : gPP < P-Q) : False := by
  have h := no_factor_of_partition_counts P Q ePP eQQ ePQ gPP hp hq hn hu
  omega

/-- Translate a successful finite checker run to a semantic statement about
    the list of labels and consecutive (including last-to-first) edges. -/
theorem checkCycle_sound (a n : Nat) (l : List Nat)
    (h : checkCycle a n l = true) :
    3 ≤ n ∧ l.length = n ∧ l.Nodup ∧
    (∀ v : Nat, v ∈ l → v < n) ∧
    (∀ v : Nat, v < n → v ∈ l) ∧
    (∀ e : Nat × Nat, e ∈ l.zip (l.drop 1 ++ l.take 1) → adj a e.1 e.2) := by
  simp only [checkCycle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, List.contains_iff_mem, edgeOK] at h
  rcases h with ⟨⟨⟨⟨⟨hn, hl⟩, hd⟩, hv⟩, hc⟩, he⟩
  exact ⟨hn, hl, hd, hv, hc, he⟩

#print axioms lower_cap_port_arithmetic
#print axioms upper_cap_port_arithmetic
#print axioms checkCycle_sound

def refl (z m x : Int) := (z-x) % m

inductive Reach (z m : Int) : Int → Prop where
  | zero : Reach z m 0
  | first {x : Int} : Reach z m x → Reach z m (refl z m x)
  | second {x : Int} : Reach z m x → Reach z m (refl (z+2) m x)

theorem refl_combo (z m x : Int) :
    refl (z+2) m (refl z m x) = (x+2) % m := by
  unfold refl
  rw [Int.sub_emod_emod]
  have h : z+2-(z-x)=x+2 := by omega
  rw [h]

theorem refl_twice (z m x : Int) : refl z m (refl z m x) = x % m := by
  unfold refl
  rw [Int.sub_emod_emod]
  have h : z-(z-x)=x := by omega
  rw [h]

theorem reach_even (z m : Int) (k : Nat) : Reach z m ((2*(k : Int)) % m) := by
  induction k with
  | zero => simpa using (Reach.zero (z := z) (m := m))
  | succ k ih =>
    have H := Reach.second (Reach.first ih)
    rw [refl_combo, Int.emod_add_emod] at H
    have hk : 2*((k+1 : Nat) : Int) = 2*(k : Int)+2 := by omega
    rw [hk]
    exact H

theorem reach_even_label (z m x : Int) (hx : 0 ≤ x ∧ x < m)
    (he : x % 2 = 0) : Reach z m x := by
  have hk : 0 ≤ x / 2 := by omega
  let k := (x / 2).toNat
  have hcast : (k : Int) = x / 2 := Int.toNat_of_nonneg hk
  have hsize : 2*(k : Int) = x := by omega
  have h := reach_even z m k
  rw [hsize, Int.emod_eq_of_lt hx.1 hx.2] at h
  exact h

/-- Every bounded label is reachable from zero via the matching edges
    R_z and R_(z+2) on residues modulo 2*s. This is the abstract
    connectivity step, separate from constructing the two matchings. -/
theorem two_reflection_matchings_connected
    (z s x : Int) (hz : z % 2 = 1) (hx : 0 ≤ x ∧ x < 2*s) :
    Reach z (2*s) x := by
  by_cases h : x % 2 = 0
  · exact reach_even_label z (2*s) x hx h
  · let y := refl z (2*s) x
    have hm : 0 < 2*s := by omega
    have yd : 0 ≤ y ∧ y < 2*s :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
    have he : y % 2 = 0 := by
      change (z-x) % (2*s) % 2 = 0
      rw [Int.emod_emod_of_dvd (z-x) (show (2:Int) ∣ 2*s from ⟨s, rfl⟩)]
      omega
    have H := Reach.first (reach_even_label z (2*s) y yd he)
    change Reach z (2*s) (refl z (2*s) (refl z (2*s) x)) at H
    rw [refl_twice, Int.emod_eq_of_lt hx.1 hx.2] at H
    exact H

#print axioms two_reflection_matchings_connected

theorem signed_negative_certificate :
    checkCycle 3 22 [0, 4, 1, 5, 2, 6, 9, 13, 10, 14, 18, 21, 17, 20, 16, 19, 15, 12, 8, 11, 7, 3] = true := by decide

#print axioms signed_negative_certificate

theorem signed_positive_certificate :
    checkCycle 3 25 [0, 4, 1, 5, 2, 6, 9, 13, 16, 12, 8, 11, 15, 18, 22, 19, 23, 20, 24, 21, 17, 14, 10, 7, 3] = true := by decide

#print axioms signed_positive_certificate

theorem later_central_a3_certificate :
    checkCycle 3 31 [0, 4, 1, 5, 2, 6, 9, 12, 8, 11, 15, 19, 22, 18, 21, 24, 28, 25, 29, 26, 30, 27, 23, 20, 16, 13, 17, 14, 10, 7, 3] = true := by decide

#print axioms later_central_a3_certificate

end ToeplitzAudit
