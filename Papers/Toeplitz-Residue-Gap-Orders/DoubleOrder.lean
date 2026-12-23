/-
Two-jump Toeplitz graphs at order twice the longer jump.

`T_n(a,b)` has vertices `0, …, n-1` and an edge `{x,y}` when `|x-y| ∈ {a,b}`,
with no wraparound. A Hamiltonian cycle is an ordered list of all labels
without repeats, with every consecutive pair and the closing pair adjacent.

Main theorem (`not_hamiltonian_double`): if `2 ≤ a < b` and `a` does not
divide `b`, then `T_{2b}(a,b)` has no Hamiltonian cycle. In particular this holds
for every coprime pair `2 ≤ a < b`.
-/
namespace TwoJump

def Adj (a b x y : Nat) : Prop :=
  x+a = y ∨ y+a = x ∨ x+b = y ∨ y+b = x

/-- Consecutive adjacency followed by the closing edge to `target`. -/
def Route (a b target : Nat) (start : Nat) : List Nat → Prop
  | [] => Adj a b start target
  | y::ys => Adj a b start y ∧ Route a b target y ys

/-- The complete vertex set, exactly once, with the closing edge checked. -/
def Hamiltonian (a b n : Nat) : Prop :=
  ∃ start tail, 3 ≤ n ∧ (start::tail).Nodup ∧
    (∀ v, v ∈ start::tail ↔ v < n) ∧ Route a b start start tail

/-! ### Sums along a list and along a cyclic route -/

def lsum (w : Nat → Int) : List Nat → Int
  | [] => 0
  | x::xs => w x + lsum w xs

theorem lsum_append (w : Nat → Int) (l r : List Nat) :
    lsum w (l ++ r) = lsum w l + lsum w r := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => simp only [List.cons_append, lsum, ih]; omega

theorem lsum_perm (w : Nat → Int) {l r : List Nat} (h : l.Perm r) :
    lsum w l = lsum w r := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_of_nodup_members (xs ys : List Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ v, v ∈ xs ↔ v ∈ ys) : xs.Perm ys := by
  have C (l : List Nat) (v : Nat) (H : l.Nodup) :
      l.count v = if v ∈ l then 1 else 0 := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have ⟨hd,ht⟩ := List.nodup_cons.1 H
      by_cases E : z=v
      · subst z
        simp [List.count_cons, ih ht, hd]
      · have E' : v ≠ z := Ne.symm E
        simp [List.count_cons, ih ht, E, E']
  exact List.perm_iff_count.2 (fun v => by rw [C xs v hx, C ys v hy]; simp [h v])

/-- Sum of `w x + w y` over consecutive pairs, including the closing pair. -/
def pairSum (w : Nat → Int) (target : Nat) : Nat → List Nat → Int
  | x, [] => w x + w target
  | x, y::ys => (w x + w y) + pairSum w target y ys

theorem pairSum_eq (w : Nat → Int) (t x : Nat) (l : List Nat) :
    pairSum w t x l = 2 * lsum w (x::l) - w x + w t := by
  induction l generalizing x with
  | nil => simp only [pairSum, lsum]; omega
  | cons y ys ih => simp only [pairSum, lsum, ih] at *; omega

/-- If every edge has nonpositive weight, and zero weight only between vertices
with the same value of `Q`, then a route of total weight zero keeps `Q` constant. -/
theorem route_constant (a b N : Nat) (w : Nat → Int) (Q : Nat → Prop)
    (hstep : ∀ u v, u < N → v < N → Adj a b u v →
      w u + w v ≤ 0 ∧ (w u + w v = 0 → (Q u ↔ Q v)))
    (t : Nat) (ht : t < N) :
    ∀ (l : List Nat) (x : Nat), (∀ v, v ∈ x::l → v < N) → Route a b t x l →
      pairSum w t x l ≤ 0 ∧
      (pairSum w t x l = 0 → ∀ v, v ∈ x::l → (Q v ↔ Q x)) := by
  intro l
  induction l with
  | nil =>
    intro x hb hr
    have H := hstep x t (hb x (List.mem_cons_self ..)) ht hr
    refine ⟨by simpa [pairSum] using H.1, ?_⟩
    intro _ v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact Iff.rfl
  | cons y ys ih =>
    intro x hb hr
    have hx := hb x (List.mem_cons_self ..)
    have hy := hb y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have H := hstep x y hx hy hr.1
    have I := ih y (fun v hv => hb v (List.mem_cons_of_mem _ hv)) hr.2
    simp only [pairSum]
    refine ⟨by omega, ?_⟩
    intro hz v hv
    have h1 : w x + w y = 0 := by omega
    have h2 : pairSum w t y ys = 0 := by omega
    have exy := H.2 h1
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Iff.rfl
    · exact (I.2 h2 v hv).trans exy.symm

/-! ### Ladder coordinates for order `2b` -/

def col (b x : Nat) : Nat := if x < b then x else x - b
def row (b x : Nat) : Nat := if x < b then 0 else 1

/-- Membership in the ladder of columns congruent to `s` modulo `a`. -/
def InL (a b s x : Nat) : Prop := col b x % a = s

/-- Checkerboard sign on the ladder, zero elsewhere. -/
def wt (a b s x : Nat) : Int :=
  if col b x % a = s then (if (col b x / a + row b x) % 2 = 0 then 1 else -1) else 0

theorem mod_shift_ne (a b c x : Nat) (ha : 0 < a) (hb : b % a ≠ 0)
    (hc : c + b = x + a) : c % a ≠ x % a := by
  intro E
  have K : (c + b) % a = (x + a) % a := by rw [hc]
  rw [Nat.add_mod_right, Nat.add_mod, E] at K
  have r1 := Nat.mod_lt x ha
  have r2 := Nat.mod_lt b ha
  by_cases L : x % a + b % a < a
  · rw [Nat.mod_eq_of_lt L] at K; omega
  · have e : (x % a + b % a) % a = x % a + b % a - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at K; omega

theorem pair_zero (P : Prop) [Decidable P] (i j : Nat) (h : i % 2 = 0 ↔ ¬ j % 2 = 0) :
    ((if P then (if i % 2 = 0 then (1:Int) else -1) else 0) +
      (if P then (if j % 2 = 0 then (1:Int) else -1) else 0)) = 0 := by
  by_cases hp : P
  · simp only [hp, if_true]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [hi, hj] at h ⊢
  · simp [hp]

/-- The edge rule: each edge has weight 0 inside or outside the ladder and -1 across. -/
theorem edge_rule (a b s : Nat) (ha : 2 ≤ a) (hb : b % a ≠ 0)
    (htop : ∀ c, c < b → c % a = s → b ≤ c + a → (c / a) % 2 = 1)
    (u v : Nat) (hu : u < 2*b) (hv : v < 2*b) (hadj : Adj a b u v) :
    wt a b s u + wt a b s v ≤ 0 ∧
      (wt a b s u + wt a b s v = 0 → (InL a b s u ↔ InL a b s v)) := by
  have ha0 : 0 < a := by omega
  -- reduce to an ordered pair x < y with y = x + a or y = x + b
  suffices S : ∀ x y, x < 2*b → y < 2*b → (x + a = y ∨ x + b = y) →
      wt a b s x + wt a b s y ≤ 0 ∧
      (wt a b s x + wt a b s y = 0 → (InL a b s x ↔ InL a b s y)) by
    unfold Adj at hadj
    rcases hadj with h | h | h | h
    · exact S u v hu hv (Or.inl h)
    · have := S v u hv hu (Or.inl h)
      exact ⟨by omega, fun z => (this.2 (by omega)).symm⟩
    · exact S u v hu hv (Or.inr h)
    · have := S v u hv hu (Or.inr h)
      exact ⟨by omega, fun z => (this.2 (by omega)).symm⟩
  intro x y hx hy hxy
  unfold wt InL
  rcases hxy with h | h
  · -- a-edge
    by_cases X : x < b
    · by_cases Y : y < b
      · -- same row 0
        have cx : col b x = x := by unfold col; split <;> omega
        have cy : col b y = x + a := by unfold col; split <;> omega
        have rx : row b x = 0 := by unfold row; split <;> omega
        have ry : row b y = 0 := by unfold row; split <;> omega
        rw [cx, cy, rx, ry, Nat.add_mod_right, Nat.add_div_right _ ha0]
        rw [pair_zero _ _ _ (by omega)]
        exact ⟨by omega, fun _ => Iff.rfl⟩
      · -- crossing from row 0 to row 1
        have cx : col b x = x := by unfold col; split <;> omega
        have cy : col b y = x + a - b := by unfold col; split <;> omega
        have rx : row b x = 0 := by unfold row; split <;> omega
        have ry : row b y = 1 := by unfold row; split <;> omega
        have hne := mod_shift_ne a b (x + a - b) x ha0 hb (by omega)
        have yl : (x + a - b) / a = 0 := Nat.div_eq_of_lt (by omega)
        rw [cx, cy, rx, ry, yl]
        by_cases E : x % a = s
        · have T := htop x X E (by omega)
          have : ¬ (x + a - b) % a = s := by omega
          simp only [E, this, if_true, if_false]
          rw [show x / a + 0 = x / a by omega, T]
          simp
        · by_cases F : (x + a - b) % a = s
          · simp only [E, F, if_true, if_false]; simp
          · simp only [E, F, if_false]; simp
    · -- same row 1
      have Y : ¬ y < b := by omega
      have cx : col b x = x - b := by unfold col; split <;> omega
      have cy : col b y = (x - b) + a := by unfold col; split <;> omega
      have rx : row b x = 1 := by unfold row; split <;> omega
      have ry : row b y = 1 := by unfold row; split <;> omega
      rw [cx, cy, rx, ry, Nat.add_mod_right, Nat.add_div_right _ ha0]
      rw [pair_zero _ _ _ (by omega)]
      exact ⟨by omega, fun _ => Iff.rfl⟩
  · -- b-edge (rung)
    have X : x < b := by omega
    have Y : ¬ y < b := by omega
    have cx : col b x = x := by unfold col; split <;> omega
    have cy : col b y = x := by unfold col; split <;> omega
    have rx : row b x = 0 := by unfold row; split <;> omega
    have ry : row b y = 1 := by unfold row; split <;> omega
    rw [cx, cy, rx, ry]
    rw [pair_zero _ _ _ (by omega)]
    exact ⟨by omega, fun _ => Iff.rfl⟩

/-- Each column contributes zero: its two vertices have opposite signs. -/
theorem rung_zero (a b s c : Nat) (hc : c < b) :
    wt a b s c + wt a b s (b + c) = 0 := by
  unfold wt
  have cx : col b c = c := by unfold col; split <;> omega
  have cy : col b (b + c) = c := by unfold col; split <;> omega
  have rx : row b c = 0 := by unfold row; split <;> omega
  have ry : row b (b + c) = 1 := by unfold row; split <;> omega
  rw [cx, cy, rx, ry]
  exact pair_zero _ _ _ (by omega)

theorem lsum_range_add (w : Nat → Int) (b : Nat) :
    ∀ k, lsum w (List.range (b + k)) =
      lsum w (List.range b) + lsum (fun c => w (b + c)) (List.range k) := by
  intro k
  induction k with
  | zero => simp [lsum]
  | succ k ih =>
    rw [show b + (k+1) = (b + k).succ by omega, List.range_succ, lsum_append, ih,
      List.range_succ, lsum_append]
    simp only [lsum]; omega

theorem lsum_pairs (w : Nat → Int) (b : Nat) :
    ∀ k, k ≤ b → lsum w (List.range k) + lsum (fun c => w (b + c)) (List.range k) =
      lsum (fun c => w c + w (b + c)) (List.range k) := by
  intro k _
  induction k with
  | zero => simp [lsum]
  | succ k ih =>
    rw [List.range_succ, lsum_append, lsum_append, lsum_append, ← ih (by omega)]
    simp only [lsum]; omega

theorem lsum_zero_on (w : Nat → Int) (n : Nat) (h : ∀ c, c < n → w c = 0) :
    lsum w (List.range n) = 0 := by
  induction n with
  | zero => simp [lsum]
  | succ n ih =>
    rw [List.range_succ, lsum_append, ih (fun c hc => h c (by omega))]
    simp [lsum, h n (by omega)]

theorem total_zero (a b s : Nat) : lsum (wt a b s) (List.range (2*b)) = 0 := by
  rw [show 2*b = b + b by omega, lsum_range_add, lsum_pairs _ _ _ (Nat.le_refl b)]
  exact lsum_zero_on _ _ (fun c hc => rung_zero a b s c hc)

/-- The ladder argument with a chosen residue whose top column has odd index. -/
theorem not_hamiltonian_of_ladder (a b s : Nat) (ha : 2 ≤ a) (hb : b % a ≠ 0)
    (hs : s < a) (hsb : s < b)
    (htop : ∀ c, c < b → c % a = s → b ≤ c + a → (c / a) % 2 = 1) :
    ¬ Hamiltonian a b (2*b) := by
  rintro ⟨x, l, _, hd, hm, hr⟩
  have perm := perm_of_nodup_members (x::l) (List.range (2*b)) hd List.nodup_range
    (fun v => by rw [hm v, List.mem_range])
  have hsum : pairSum (wt a b s) x x l = 0 := by
    rw [pairSum_eq, lsum_perm _ perm, total_zero]; omega
  have hx : x < 2*b := (hm x).1 (List.mem_cons_self ..)
  have R := route_constant a b (2*b) (wt a b s) (InL a b s)
    (fun u v hu hv h => edge_rule a b s ha hb htop u v hu hv h) x hx l x
    (fun v hv => (hm v).1 hv) hr
  have C := R.2 hsum
  -- the ladder contains `s`, while some other column below `a` lies outside
  let o := if s = 0 then 1 else 0
  have ho : o < a := by dsimp [o]; split <;> omega
  have hob : o < b := by
    have : a ≤ b ∨ b < a := by omega
    rcases this with h | h
    · omega
    · -- if b < a then b % a = b, so b ≠ 0 and `o ≤ 1 ≤ b`
      have : b ≠ 0 := by intro e; subst e; simp at hb
      dsimp [o]; split <;> omega
  have Cs := C s ((hm s).2 (by omega))
  have Co := C o ((hm o).2 (by omega))
  have inS : InL a b s s := by
    unfold InL; simp [col, hsb, Nat.mod_eq_of_lt hs]
  have notO : ¬ InL a b s o := by
    unfold InL; simp only [col, hob, if_true, Nat.mod_eq_of_lt ho]
    dsimp [o]; split <;> omega
  exact notO (Co.2 (Cs.1 inS))

/-- Main theorem: `T_{2b}(a,b)` is not Hamiltonian when `2 ≤ a < b` and `a ∤ b`. -/
theorem not_hamiltonian_double (a b : Nat) (ha : 2 ≤ a) (hab : a < b) (hb : b % a ≠ 0) :
    ¬ Hamiltonian a b (2*b) := by
  have ha0 : 0 < a := by omega
  have D := Nat.div_add_mod b a
  have r1 := Nat.mod_lt b ha0
  generalize hq : b / a = q at D
  generalize hr : b % a = r at D r1 hb
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; rw [Nat.mul_zero] at D; omega
    · exact h
  have haq : a ≤ a * q := Nat.le_mul_of_pos_right a hq1
  rcases Nat.mod_two_eq_zero_or_one q with E | O
  · -- even quotient: residue `r`, whose top column is `a*(q-1)+r`
    apply not_hamiltonian_of_ladder a b r ha (by rw [hr]; exact hb) r1 (by omega)
    intro c hc hcs hca
    have Dc := Nat.div_add_mod c a
    rw [hcs] at Dc
    generalize hi : c / a = i at Dc
    have L1 : a * i < a * q := by omega
    have L2 : a * q < a * (i + 2) := by rw [Nat.mul_add]; omega
    have I1 := Nat.lt_of_mul_lt_mul_left L1
    have I2 := Nat.lt_of_mul_lt_mul_left L2
    omega
  · -- odd quotient: residue `0`, whose top column is `a*q`
    apply not_hamiltonian_of_ladder a b 0 ha (by rw [hr]; exact hb) ha0 (by omega)
    intro c hc hcs hca
    have Dc := Nat.div_add_mod c a
    rw [hcs] at Dc
    generalize hi : c / a = i at Dc
    have L1 : a * i < a * (q + 1) := by rw [Nat.mul_succ]; omega
    have L2 : a * q < a * (i + 1) := by rw [Nat.mul_succ]; omega
    have I1 := Nat.lt_of_mul_lt_mul_left L1
    have I2 := Nat.lt_of_mul_lt_mul_left L2
    omega

/-- Every coprime pair `2 ≤ a < b` is covered. -/
theorem not_hamiltonian_double_coprime (a b : Nat) (ha : 2 ≤ a) (hab : a < b)
    (hg : Nat.gcd a b = 1) : ¬ Hamiltonian a b (2*b) := by
  apply not_hamiltonian_double a b ha hab
  intro h
  have : Nat.gcd a b = a := by
    rw [Nat.gcd_rec, h, Nat.gcd_zero_left]
  omega

/-! ### Model checks: the cycle predicate is satisfiable and the hypotheses matter -/

/-- With `a = 1` the order `2b` can be Hamiltonian: `T_6(1,3)`. -/
theorem jump_one_example : Hamiltonian 1 3 6 := by
  refine ⟨0, [1,2,5,4,3], by decide, by decide, fun v => ?_, by simp [Route, Adj]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- A nontrivial Hamiltonian cycle: `T_10(2,3)`. -/
theorem two_three_ten : Hamiltonian 2 3 10 := by
  refine ⟨0, [2,5,8,6,9,7,4,1,3], by decide, by decide, fun v => ?_, by simp [Route, Adj]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The theorem specializes to `T_6(2,3)`, `T_10(2,5)` and `T_14(4,7)`. -/
example : ¬ Hamiltonian 2 3 6 := not_hamiltonian_double 2 3 (by decide) (by decide) (by decide)
example : ¬ Hamiltonian 2 5 10 := not_hamiltonian_double 2 5 (by decide) (by decide) (by decide)
example : ¬ Hamiltonian 4 7 14 := not_hamiltonian_double 4 7 (by decide) (by decide) (by decide)

#print axioms jump_one_example
#print axioms two_three_ten

#print axioms not_hamiltonian_double
#print axioms not_hamiltonian_double_coprime

end TwoJump
