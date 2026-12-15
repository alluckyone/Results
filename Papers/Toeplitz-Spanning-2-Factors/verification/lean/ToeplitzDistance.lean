import Std
namespace ToeplitzDistance

def In (L u : Int) : Prop := 0 ≤ u ∧ u < L

/-- A walk with exactly the given numbers of the two allowed signed steps. -/
inductive Counts (L A B : Int) : Int → Int → Nat → Nat → Prop where
  | empty {u} : In L u → Counts L A B u u 0 0
  | stepA {u v p q} : In L u → Counts L A B (u+A) v p q → Counts L A B u v (p+1) q
  | stepB {u v p q} : In L u → Counts L A B (u+B) v p q → Counts L A B u v p (q+1)

private theorem forward_one (L A B u v : Int) (p : Nat)
    (hu : In L u) (hv : In L v) (ha : 0 ≤ A)
    (h : u + (p:Int)*A = v) : Counts L A B u v p 0 := by
  induction p generalizing u with
  | zero =>
    have e : u=v := by simpa using h
    rw [← e]
    exact .empty hu
  | succ p ih =>
    have e : u+A+(p:Int)*A=v := by
      simpa [Int.natCast_succ, Int.add_mul, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h
    have hp : 0≤(p:Int)*A := Int.mul_nonneg (by omega) ha
    have hNew : In L (u+A) := by unfold In at *; omega
    exact .stepA hu (ih (u+A) hNew e)

private theorem backward_one (L A B u v : Int) (q : Nat)
    (hu : In L u) (hv : In L v) (hb : B ≤ 0)
    (h : u+(q:Int)*B=v) : Counts L A B u v 0 q := by
  induction q generalizing u with
  | zero =>
    have e : u=v := by simpa using h
    rw [← e]
    exact .empty hu
  | succ q ih =>
    have e : u+B+(q:Int)*B=v := by
      simpa [Int.natCast_succ, Int.add_mul, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h
    have hq : (q:Int)*B≤0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hb
    have hNew : In L (u+B) := by unfold In at *; omega
    exact .stepB hu (ih (u+B) hNew e)

/-- Opposite-direction steps can be scheduled inside the interval. -/
theorem opposite_schedule (L A B u v : Int) (p q : Nat)
    (hu : In L u) (hv : In L v) (ha : 0 ≤ A) (hb : B ≤ 0)
    (hwidth : A-B ≤ L) (h : u+(p:Int)*A+(q:Int)*B=v) :
    Counts L A B u v p q := by
  cases p with
  | zero =>
    apply backward_one L A B u v q hu hv (by omega)
    simpa using h
  | succ p =>
    cases q with
    | zero =>
      apply forward_one L A B u v (p+1) hu hv (by omega)
      simpa using h
    | succ q =>
      by_cases hx : u+A<L
      · have hNew : In L (u+A) := by unfold In at *; omega
        have e : u+A+(p:Int)*A+((q+1:Nat):Int)*B=v := by
          simpa [Int.natCast_succ, Int.add_mul, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h
        exact .stepA hu (opposite_schedule L A B (u+A) v p (q+1) hNew hv ha hb hwidth e)
      · have hNew : In L (u+B) := by unfold In at *; omega
        have e : u+B+((p+1:Nat):Int)*A+(q:Int)*B=v := by
          simpa [Int.natCast_succ, Int.add_mul, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h
        exact .stepB hu (opposite_schedule L A B (u+B) v (p+1) q hNew hv ha hb hwidth e)
termination_by p+q
decreasing_by all_goals omega

#print axioms opposite_schedule

theorem Counts.reflect {L A B u v : Int} {p q : Nat}
    (w : Counts L A B u v p q) :
    Counts L (-A) (-B) (L-1-u) (L-1-v) p q := by
  induction w with
  | empty hu => exact .empty (by unfold In at *; omega)
  | @stepA u v p q hu w ih =>
    apply Counts.stepA (by unfold In at *; omega)
    rw [show L-1-u + -A = L-1-(u+A) by omega]
    exact ih
  | @stepB u v p q hu w ih =>
    apply Counts.stepB (by unfold In at *; omega)
    rw [show L-1-u + -B = L-1-(u+B) by omega]
    exact ih

theorem upward_schedule (L A B u v : Int) (p q : Nat)
    (hu : In L u) (hv : In L v) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : u+(p:Int)*A+(q:Int)*B=v) : Counts L A B u v p q := by
  induction p generalizing u with
  | zero =>
    induction q generalizing u with
    | zero =>
      have e : u=v := by simpa using h
      rw [← e]
      exact .empty hu
    | succ q ih =>
      have e : u+B+(0:Nat)*A+(q:Int)*B=v := by
        simpa [Int.natCast_succ, Int.add_mul, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h
      have hq : 0≤(q:Int)*B := Int.mul_nonneg (by omega) hb
      have hNew : In L (u+B) := by unfold In at *; simp at e; omega
      exact .stepB hu (ih (u+B) hNew e)
  | succ p ih =>
    have e : u+A+(p:Int)*A+(q:Int)*B=v := by
      simpa [Int.natCast_succ, Int.add_mul, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h
    have hp : 0≤(p:Int)*A := Int.mul_nonneg (by omega) ha
    have hq : 0≤(q:Int)*B := Int.mul_nonneg (by omega) hb
    have hNew : In L (u+A) := by unfold In at *; omega
    exact .stepA hu (ih (u+A) hNew e)

theorem schedule (L A B u v : Int) (p q : Nat)
    (hu : In L u) (hv : In L v) (hwidth : (A.natAbs+B.natAbs:Int) ≤ L)
    (h : u+(p:Int)*A+(q:Int)*B=v) : Counts L A B u v p q := by
  have reflection (W : Counts L (-A) (-B) (L-1-u) (L-1-v) p q) :
      Counts L A B u v p q := by
    have H := W.reflect
    simpa only [Int.neg_neg, show L-1-(L-1-u)=u by omega,
      show L-1-(L-1-v)=v by omega] using H
  have huR : In L (L-1-u) := by unfold In at *; omega
  have hvR : In L (L-1-v) := by unfold In at *; omega
  have hR : (L-1-u)+(p:Int)*(-A)+(q:Int)*(-B)=L-1-v := by
    simp only [Int.mul_neg]; omega
  by_cases ha : 0 ≤ A <;> by_cases hb : 0 ≤ B
  · exact upward_schedule L A B u v p q hu hv ha hb h
  · apply opposite_schedule L A B u v p q hu hv _ (by omega) _ h
    · exact ha
    · rw [Int.natAbs_of_nonneg ha, Int.ofNat_natAbs_of_nonpos (by omega : B≤0)] at hwidth
      omega
  · apply reflection
    apply opposite_schedule L (-A) (-B) _ _ p q huR hvR (by omega) _ _ hR
    · omega
    · rw [Int.ofNat_natAbs_of_nonpos (by omega : A≤0), Int.natAbs_of_nonneg hb] at hwidth
      omega
  · exact reflection (upward_schedule L (-A) (-B) _ _ p q huR hvR (by omega) (by omega) hR)

#print axioms schedule

/-- An ordinary non-wraparound walk on labels 0 through L-1. -/
inductive Walk (L a b : Int) : Int → Int → Nat → Prop where
  | empty {u} : In L u → Walk L a b u u 0
  | step {u v z k} : In L u → (v=u+a ∨ v=u-a ∨ v=u+b ∨ v=u-b) →
      Walk L a b v z k → Walk L a b u z (k+1)

def signed (a x : Int) : Int := if x<0 then -a else a

theorem signed_mag (a x : Int) :
    signed a x * (x.natAbs:Int) = a*x := by
  unfold signed
  split <;> rename_i hn
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : x≤0), Int.neg_mul_neg]
  · rw [Int.natAbs_of_nonneg (by omega : 0≤x)]

theorem Counts.toWalk {L A B a b u v : Int} {p q : Nat}
    (w : Counts L A B u v p q) (hA : A=a ∨ A= -a) (hB : B=b ∨ B= -b) :
    Walk L a b u v (p+q) := by
  induction w with
  | empty hu => exact .empty hu
  | @stepA u v p q hu w ih =>
    rw [show p+1+q = p+q+1 by omega]
    apply Walk.step hu _ ih
    rcases hA with hA|hA <;> omega
  | @stepB u v p q hu w ih =>
    rw [show p+(q+1) = p+q+1 by omega]
    apply Walk.step hu _ ih
    rcases hB with hB|hB <;> omega

theorem Walk.netCounts {L a b u v : Int} {k : Nat} (w : Walk L a b u v k) :
    ∃ x y : Int, a*x+b*y=v-u ∧ (x+y-(k:Int))%2=0 ∧ x.natAbs+y.natAbs≤k := by
  induction w with
  | empty hu => exact ⟨0,0,by simp,by simp,by simp⟩
  | @step u v z k hu hs w ih =>
    obtain ⟨x,y,hd,hp,hl⟩ := ih
    rcases hs with hx|hx|hy|hy
    · have H := Int.natAbs_add_le x 1
      refine ⟨x+1,y,?_,?_,?_⟩
      · simp only [Int.mul_add, Int.mul_one]; omega
      · omega
      · change (x+1).natAbs ≤ x.natAbs+1 at H
        omega
    · have H := Int.natAbs_add_le x (-1)
      refine ⟨x+(-1),y,?_,?_,?_⟩
      · simp only [Int.mul_add, Int.mul_neg, Int.mul_one]; omega
      · omega
      · change (x+(-1)).natAbs ≤ x.natAbs+1 at H
        omega
    · have H := Int.natAbs_add_le y 1
      refine ⟨x,y+1,?_,?_,?_⟩
      · simp only [Int.mul_add, Int.mul_one]; omega
      · omega
      · change (y+1).natAbs ≤ y.natAbs+1 at H
        omega
    · have H := Int.natAbs_add_le y (-1)
      refine ⟨x,y+(-1),?_,?_,?_⟩
      · simp only [Int.mul_add, Int.mul_neg, Int.mul_one]; omega
      · omega
      · change (y+(-1)).natAbs ≤ y.natAbs+1 at H
        omega

theorem abs_parity (x : Int) : ((x.natAbs:Int)-x)%2=0 := by
  by_cases hx : 0≤x
  · rw [Int.natAbs_of_nonneg hx]; omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : x≤0)]; omega

/-- Bounded parity walk iff bounded integer net counts, at width at least a+b-1. -/
theorem lengthParity_iff_counts (L a b u v e : Int) (K : Nat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : a+b≤L) (hu : In L u) (hv : In L v) :
    (∃ k : Nat, k≤K ∧ ((k:Int)-e)%2=0 ∧ Walk L a b u v k) ↔
    (∃ x y : Int, a*x+b*y=v-u ∧ (x+y-e)%2=0 ∧ x.natAbs+y.natAbs≤K) := by
  constructor
  · rintro ⟨k,hk,he,w⟩
    obtain ⟨x,y,hd,hp,hl⟩ := w.netCounts
    exact ⟨x,y,hd,by omega,by omega⟩
  · rintro ⟨x,y,hd,he,hK⟩
    have hA : signed a x = a ∨ signed a x = -a := by unfold signed; split <;> simp
    have hB : signed b y = b ∨ signed b y = -b := by unfold signed; split <;> simp
    have hAabs : ((signed a x).natAbs:Int)=a := by
      rcases hA with hx|hx <;> rw [hx] <;> simp [Int.natAbs_of_nonneg ha]
    have hBabs : ((signed b y).natAbs:Int)=b := by
      rcases hB with hy|hy <;> rw [hy] <;> simp [Int.natAbs_of_nonneg hb]
    have EQ : u+(x.natAbs:Int)*signed a x+(y.natAbs:Int)*signed b y=v := by
      rw [Int.mul_comm _ (signed a x), Int.mul_comm _ (signed b y), signed_mag, signed_mag]
      omega
    have P := schedule L (signed a x) (signed b y) u v x.natAbs y.natAbs hu hv
      (by simpa only [hAabs,hBabs] using hL) EQ
    have hx := abs_parity x
    have hy := abs_parity y
    exact ⟨x.natAbs+y.natAbs,hK,by omega,P.toWalk hA hB⟩

#print axioms lengthParity_iff_counts

theorem diamond_box (x y K : Int) :
    ((x.natAbs:Int)+(y.natAbs:Int)≤K) ↔
    (-K≤x+y ∧ x+y≤K ∧ -K≤x-y ∧ x-y≤K) := by
  by_cases hx : 0≤x <;> by_cases hy : 0≤y
  · rw [Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy]; omega
  · rw [Int.natAbs_of_nonneg hx, Int.ofNat_natAbs_of_nonpos (by omega : y≤0)]; omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : x≤0), Int.natAbs_of_nonneg hy]; omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : x≤0), Int.ofNat_natAbs_of_nonpos (by omega : y≤0)]; omega

theorem change_coords (a b x y : Int) :
    (a+b)*(x+y)+(a-b)*(x-y)=2*(a*x+b*y) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  omega

theorem bounded_counts_iff_box (a b d e K : Int) :
    (∃ x y : Int, a*x+b*y=d ∧ (x+y-e)%2=0 ∧
      (x.natAbs:Int)+(y.natAbs:Int)≤K) ↔
    (∃ h s : Int, (a+b)*s+(a-b)*h=2*d ∧
      (s-e)%2=0 ∧ (h-e)%2=0 ∧ -K≤s ∧ s≤K ∧ -K≤h ∧ h≤K) := by
  constructor
  · rintro ⟨x,y,hd,hp,hK⟩
    refine ⟨x-y,x+y,?_,hp,by omega,(diamond_box x y K).1 hK⟩
    rw [change_coords, hd]
  · rintro ⟨h,s,hd,hs,hh,bounds⟩
    let x := (s+h)/2
    let y := (s-h)/2
    have X : x+y=s := by dsimp [x,y]; omega
    have Y : x-y=h := by dsimp [x,y]; omega
    refine ⟨x,y,?_,by omega,(diamond_box x y K).2 (by rwa [X,Y])⟩
    have E := change_coords a b x y
    rw [X,Y,hd] at E
    omega

/-- Fully expanded box criterion for bounded parity walks in a finite interval. -/
theorem lengthParity_iff_box (L a b u v e : Int) (K : Nat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : a+b≤L) (hu : In L u) (hv : In L v) :
    (∃ k : Nat, k≤K ∧ ((k:Int)-e)%2=0 ∧ Walk L a b u v k) ↔
    (∃ h s : Int, (a+b)*s+(a-b)*h=2*(v-u) ∧
      (s-e)%2=0 ∧ (h-e)%2=0 ∧ -(K:Int)≤s ∧ s≤K ∧ -(K:Int)≤h ∧ h≤K) := by
  rw [lengthParity_iff_counts L a b u v e K ha hb hL hu hv]
  simpa only [← Int.natCast_add, Int.ofNat_le] using (bounded_counts_iff_box a b (v-u) e K)

#print axioms lengthParity_iff_box

/-- Independent box extrema maximize the doubled displacement. -/
theorem largest_box_displacement (m c h H s S : Int)
    (hm : 0≤m) (hc : c≤0) (hh : H≤h) (hs : s≤S) :
    m*s+c*h≤m*S+c*H := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hs hm
  have h₂ := Int.mul_le_mul_of_nonneg_left hh (by omega : 0≤ -c)
  simp only [Int.neg_mul] at h₂
  omega

/-- A chosen real-then-antisymmetric extension satisfies the scaled signed edge bound.
Here fp/fm are values on the positive/negative copies before division by 2. -/
theorem antisymmetrize_edge (M fpU fmU fpV fmV : Int)
    (hplus : -M≤fpU-fmV ∧ fpU-fmV≤M)
    (hminus : -M≤fpV-fmU ∧ fpV-fmU≤M) :
    -(2*M)≤(fpU-fmU)+(fpV-fmV) ∧ (fpU-fmU)+(fpV-fmV)≤2*M := by
  omega

#print axioms largest_box_displacement
#print axioms antisymmetrize_edge
end ToeplitzDistance
