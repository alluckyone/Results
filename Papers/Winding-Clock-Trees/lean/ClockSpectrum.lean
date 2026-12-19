import ClockMetric

namespace Exchange.Seam.Clock.Spectrum

section Ticks
variable {X : Type} {M : Space X} {f : Nat → X} {m : Nat}

/-- A repeated lift of an isometric cycle is geodesic on every half-arc.
The lift itself need not close. -/
structure Arcs (M : Space X) (f : Nat → X) (m : Nat) : Prop where
  step : ∀ i, M.edge (f i) (f (i+1))
  short : ∀ i j : Nat, delta i j ≤ m →
    M.same (f i) (f j) ∧ M.dist (f i) (f j) = delta i j

variable (a : Arcs M f m) (p : Port M)
include a

private theorem after {i j : Nat} (d : p.val (f (i+1)) < p.val (f i))
    (l : i < j) (r : j ≤ i+m) : p.val (f j) ≤ p.val (f (i+1)) := by
  obtain ⟨c,u⟩ := a.short i j (by unfold delta; omega)
  have v := (a.short (i+1) j (by unfold delta; omega)).2
  have := p.speed (a.step i)
  have := p.signed (a.step i) c (by omega)
  unfold delta at *
  omega

private theorem before {i j : Nat} (d : p.val (f (i+1)) < p.val (f i))
    (l : j ≤ i) (r : i+1 ≤ j+m) : p.val (f i) ≤ p.val (f j) := by
  obtain ⟨c,u⟩ := a.short (i+1) j (by unfold delta; omega)
  have v := (a.short i j (by unfold delta; omega)).2
  have := p.speed (a.step i)
  have := p.signed (M.symm (a.step i)) c (by omega)
  unfold delta at *
  omega

/-- A tick against the drift would leave at most two places for all
the positive progress, even for an odd cycle. -/
theorem directed {n : Nat} {w : Int} (size : 2*m ≤ n) (half : n ≤ 2*m+1) (big : 1 ≤ m)
    (rise : 3 ≤ w) (drift : ∀ i, p.val (f (i+n)) = p.val (f i) + w) (i : Nat) :
    p.val (f i) ≤ p.val (f (i+1)) := by
  by_cases d : p.val (f (i+1)) < p.val (f i)
  · have copy : p.val (f (i+n+1)) < p.val (f (i+n)) := by
      rw [show i+n+1 = i+1+n by omega,drift,drift]; omega
    have b := before a p copy (j := i+n+1-m) (by omega) (by omega)
    have u := after a p d (j := i+m) (by omega) (by omega)
    have s := p.speed (a.step (i+m))
    have t := p.speed (a.step (i+m+1))
    have eq : i+n+1-m = i+m+1 ∨ i+n+1-m = i+m+1+1 := by omega
    unfold delta at s t
    rw [drift] at b
    rcases eq with e|e <;> rw [e] at b <;> omega
  · omega

private theorem still (loop : ∀ i, p.val (f (i+2*m)) = p.val (f i)) {i j : Nat}
    (d : p.val (f (i+1)) < p.val (f i)) (l : i < j) (r : j < i+m) :
    p.val (f j) = p.val (f (j+1)) := by
  have copy : p.val (f (i+2*m+1)) < p.val (f (i+2*m)) := by
    rw [show i+2*m+1 = i+1+2*m by omega,loop,loop]; exact d
  have b := before a p copy (j := i+m+1) (by omega) (by omega)
  rw [loop] at b
  have u := after a p d l (by omega)
  have s := p.speed (a.step (i+m))
  unfold delta at s
  by_cases h : p.val (f (j+1)) < p.val (f j)
  · have := after a p h (j := i+m) (by omega) (by omega)
    omega
  by_cases k : p.val (f j) < p.val (f (j+1))
  · have v := before a (p.orient true 0) (i := j) (j := i)
      (by simp only [Port.orient,if_true]; omega) (by omega) (by omega)
    simp only [Port.orient,if_true] at v
    omega
  omega

/-- In zero winding no two moves of one half can use the same clock. -/
theorem disjoint (loop : ∀ i, p.val (f (i+2*m)) = p.val (f i)) {i j : Nat}
    (d : p.val (f i) ≠ p.val (f (i+1))) (l : i < j) (r : j < i+m) :
    p.val (f j) = p.val (f (j+1)) := by
  by_cases h : p.val (f (i+1)) < p.val (f i)
  · exact still a p loop h l r
  have := still a (p.orient true 0) (fun k => by simp [Port.orient,loop])
    (by simp only [Port.orient,if_true]; omega) l r
  simp only [Port.orient,if_true] at this
  omega

#print axioms directed
#print axioms disjoint
end Ticks

/-- Orient each residual coordinate so that a deck step adds `pitch`. -/
structure Axis where
  pitch : Nat
  val : Nat → Int

def Axis.gap (a : Axis) (i m : Nat) := a.val (i+m) - a.val i

def cost (xs : List Axis) (i m : Nat) (k : Int) :=
  (xs.map fun a => (a.gap i m - k*a.pitch).natAbs).sum

def period (xs : List Axis) := (xs.map Axis.pitch).sum

structure Tracks (a : Axis) (n k : Nat) : Prop where
  unit : ∀ i, 0 ≤ a.gap i 1 ∧ a.gap i 1 ≤ 1
  drift : ∀ i, a.gap i n = ((k*a.pitch : Nat) : Int)

variable {n m k : Nat} {xs : List Axis}

private theorem cover {a : Axis} (t : Tracks a n k) (turns : 2 ≤ k)
    (size : 2*m ≤ n) (half : n ≤ 2*m+1) (i : Nat) :
    0 ≤ a.gap i m ∧ 0 ≤ a.gap (i+m) m ∧
    2*(a.pitch : Int) ≤ a.gap i m + a.gap (i+m) m + 1 := by
  have mono (j l : Nat) : 0 ≤ a.gap j l := by
    induction l with
    | zero => simp [Axis.gap]
    | succ l ih =>
      have h := (t.unit (j+l)).1
      simp only [Axis.gap,Nat.add_assoc] at h ih ⊢
      omega
  refine ⟨mono _ _,mono _ _,?_⟩
  have h := Nat.mul_le_mul_right a.pitch turns
  have u := t.drift i
  have v := (t.unit (i+m+m)).2
  unfold Axis.gap at u v ⊢
  have eq : i+n = i+m+m ∨ i+n = i+m+m+1 := by omega
  rcases eq with e|e <;> rw [e] at u <;> omega

private theorem two_arcs (t : ∀ a ∈ xs, Tracks a n k) (turns : 2 ≤ k)
    (size : 2*m ≤ n) (half : n ≤ 2*m+1) (i : Nat) :
    cost xs i m 1 + cost xs (i+m) m 1 ≤ cost xs i m 0 + cost xs (i+m) m 0 := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp t
    have := ih v
    obtain ⟨h,l,r⟩ := cover u turns size half i
    simp only [cost,List.map_cons,List.sum_cons,Int.one_mul,Int.zero_mul,Int.sub_zero] at this ⊢
    omega

/-- Two or more turns contradict the one-period shortcut comparison
on some half-arc. The root axis must have pitch at least three. -/
theorem primitive {a : Axis} (root : 3 ≤ a.pitch) (pos : 1 ≤ k)
    (size : 2*m ≤ n) (half : n ≤ 2*m+1)
    (t : ∀ b ∈ a::xs, Tracks b n k)
    (best : ∀ i, cost (a::xs) i m 0 ≤ cost (a::xs) i m 1) : k = 1 := by
  by_cases turns : 2 ≤ k
  · obtain ⟨u,v⟩ := List.forall_mem_cons.mp t
    have split (i : Nat) :
        (a.gap i m = 0 ∧ 2 ≤ a.gap (i+m) m) ∨ (2 ≤ a.gap i m ∧ a.gap (i+m) m = 0) := by
      have w := two_arcs v turns size half i
      have b := best i
      have c := best (i+m)
      obtain ⟨h,l,r⟩ := cover u turns size half i
      simp only [cost,List.map_cons,List.sum_cons,Int.one_mul,Int.zero_mul,Int.sub_zero] at w b c
      omega
    have stable (i : Nat) : a.gap i m = 0 ↔ a.gap 0 m = 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have s := split i
        have z := split (i+1)
        have x := u.unit i
        have y := u.unit (i+m)
        rw [← ih]
        simp only [Axis.gap,show i+1+m = i+m+1 by omega] at s z x y ⊢
        omega
    have s := split 0
    rw [Nat.zero_add] at s
    have := stable m
    omega
  · omega

/-- If the omitted edge of an odd primitive cycle is a cable, the
two half-arcs divide the entire period evenly. -/
theorem bisect {i : Nat} (full : ∀ a ∈ xs, a.gap i m + a.gap (i+m) m = a.pitch ∧
    0 ≤ a.gap i m ∧ 0 ≤ a.gap (i+m) m)
    (left : cost xs i m 0 ≤ cost xs i m 1) (right : cost xs (i+m) m 0 ≤ cost xs (i+m) m 1) :
    period xs = 2 * cost xs i m 0 := by
  suffices cost xs i m 0 = cost xs (i+m) m 1 ∧ cost xs (i+m) m 0 = cost xs i m 1 ∧
      period xs = cost xs i m 0 + cost xs (i+m) m 0 by omega
  clear left right
  induction xs with
  | nil => simp [cost,period]
  | cons a xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp full
    have := ih t
    simp only [cost,period,List.map_cons,List.sum_cons,Int.one_mul,Int.zero_mul,Int.sub_zero] at this ⊢
    omega

/-- Unit switches with small signed imbalance cannot be shortened by
wrapping around the clock, even if their entire cube is not isometric. -/
theorem balanced {i m : Nat}
    (small : cost xs i m 0 + (xs.map (fun a : Axis => a.gap i m)).sum.natAbs ≤ period xs)
    (j : Int) : cost xs i m 0 ≤ cost xs i m j := by
  by_cases h : j = 0
  · rw [h]; exact Nat.le_refl _
  have est (l : List Axis) :
      ((l.map (fun a : Axis => a.gap i m)).sum - j*period l).natAbs ≤ cost l i m j := by
    induction l with
    | nil => simp [cost,period]
    | cons a l ih =>
      simp only [cost,period,List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add] at ih ⊢
      have := Int.natAbs_add_le (a.gap i m - j*a.pitch)
        ((l.map (fun b : Axis => b.gap i m)).sum - j*(l.map Axis.pitch).sum)
      rw [show a.gap i m - j*a.pitch + ((l.map (fun b : Axis => b.gap i m)).sum - j*(l.map Axis.pitch).sum) =
        a.gap i m + (l.map (fun b : Axis => b.gap i m)).sum - (j*a.pitch + j*(l.map Axis.pitch).sum)
        by omega] at this
      omega
  have lower := Nat.le_mul_of_pos_left (period xs) (Int.natAbs_pos.mpr h)
  have mul : (j * period xs).natAbs = j.natAbs * period xs := by rw [Int.natAbs_mul]; rfl
  have := est xs
  omega

#print axioms primitive
#print axioms bisect
#print axioms balanced
end Exchange.Seam.Clock.Spectrum
