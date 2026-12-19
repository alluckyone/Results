import ClockRotor

namespace Exchange.Seam.Clock.Arithmetic

private theorem bezout (a b : Nat) : ∃ u v : Int, (a:Int)*u+(b:Int)*v = (a.gcd b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases h : a = 0
    · subst a; exact ⟨0,1,by simp⟩
    obtain ⟨u,v,e⟩ := ih (b%a) (Nat.mod_lt _ (by omega)) a
    refine ⟨v - ((b/a:Nat):Int)*u,u,?_⟩
    rw [Nat.gcd_rec,← e]
    have sum : ((b%a:Nat):Int) + (a:Int)*((b/a:Nat):Int) = (b:Int) := by
      exact_mod_cast Nat.mod_add_div b a
    have := congrArg (· * u) sum
    simp only [Int.add_mul,Int.mul_assoc] at this
    rw [Int.mul_sub]
    omega

private theorem kernel {a q u v j z : Int} (b : a*u+q*v=1) (pos : 0 < q) :
    a*j = q*z ↔ ∃ t, j=q*t ∧ z=a*t := by
  constructor
  · intro h
    let t := u*z+v*j
    have l : j=q*t := calc
      j = (a*u+q*v)*j := by rw [b,Int.one_mul]
      _ = q*t := by
        simp only [t,Int.add_mul,Int.mul_add,Int.mul_assoc]
        rw [Int.mul_left_comm a u,h,Int.mul_left_comm u q]
    refine ⟨t,l,Int.eq_of_mul_eq_mul_left (show q ≠ 0 by omega) ?_⟩
    rw [← h,l,Int.mul_left_comm]
  · rintro ⟨t,rfl,rfl⟩; rw [Int.mul_left_comm]

private theorem origin {d a q u v : Int} (b : a*u+q*v=1) (pos : 0 < q) (c : Int) :
    ∃ f g, 0 ≤ f ∧ f < q ∧ c+d*a*f-d*q*g=c%d := by
  let x := u * -(c/d)
  let z := v * (c/d)
  have eq : c+d*a*x-d*q*z=c%d := by
    have h := congrArg (fun i => d*i*(c/d)) b
    simp only [Int.mul_add,Int.add_mul,Int.mul_one,Int.mul_assoc] at h
    simp only [x,z,Int.mul_neg,Int.mul_assoc]
    rw [Int.emod_def]; omega
  refine ⟨x%q,z-a*(x/q),Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos,?_⟩
  rw [Int.emod_def x,Int.mul_sub,Int.mul_sub]
  simp only [Int.mul_assoc] at eq ⊢
  rw [Int.mul_left_comm a q]
  omega

/-- Given the old period parameter j, solve for the new shift z.
There is exactly one admissible digit, and *all* solutions for that
digit form the stated affine line. The upper winding may be negative. -/
theorem row (m b c : Int) (pos : 0 < b) :
    let d := (m.gcd b : Int)
    let a := m/d
    let q := b/d
    0 < d ∧ 0 < q ∧ ∃ f g, 0 ≤ f ∧ f < q ∧ ∀ j z r, 0 ≤ r → r < d →
      (c+m*j-b*z=r ↔ r=c%d ∧ ∃ t, j=f+q*t ∧ z=g+a*t) := by
  intro d a q
  have dp : 0 < d := by
    have := Nat.gcd_pos_of_pos_right m.natAbs (show 0 < b.natAbs by omega)
    unfold d Int.gcd; omega
  have qp : 0 < q := Int.ediv_pos_of_pos_of_dvd pos (by omega) Int.gcd_dvd_right
  have da : d*a=m := Int.mul_ediv_cancel' Int.gcd_dvd_left
  have dq : d*q=b := Int.mul_ediv_cancel' Int.gcd_dvd_right
  have coprime : ∃ u v, a*u+q*v=1 := by
    obtain ⟨u,v,h⟩ := bezout m.natAbs b.natAbs
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ b)] at h
    have raw : ∃ w, m*w+b*v=d := by
      rcases Int.natAbs_eq m with e|e
      · exact ⟨u,by rw [e]; exact h⟩
      · exact ⟨-u,by rw [e,Int.neg_mul_neg]; exact h⟩
    obtain ⟨w,e⟩ := raw
    refine ⟨w,v,Int.eq_of_mul_eq_mul_left (show d ≠ 0 by omega) ?_⟩
    rw [Int.mul_add,← Int.mul_assoc,← Int.mul_assoc,da,dq,Int.mul_one,e]
  obtain ⟨u,v,h⟩ := coprime
  obtain ⟨f,g,lo,hi,e⟩ := origin (d := d) h qp c
  rw [da,dq] at e
  refine ⟨dp,qp,f,g,lo,hi,?_⟩
  intro j z r s t
  have line : c+m*j-b*z=c%d ↔ ∃ i, j=f+q*i ∧ z=g+a*i := by
    have equiv : c+m*j-b*z=c%d ↔ a*(j-f)=q*(z-g) := by
      rw [← Int.mul_eq_mul_left_iff (a := a*(j-f)) (show d ≠ 0 by omega),← Int.mul_assoc,
        ← Int.mul_assoc,da,dq,Int.mul_sub,Int.mul_sub]
      omega
    rw [equiv,kernel h qp]
    constructor <;> rintro ⟨i,l,k⟩ <;> exact ⟨i,by omega,by omega⟩
  constructor
  · intro sol
    have x : r=c+d*(a*j-q*z) := by
      rw [Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc,da,dq]; omega
    have rem : r=c%d := by
      calc
        r = r%d := (Int.emod_eq_of_lt s t).symm
        _ = c%d := by rw [x,Int.add_mul_emod_self_left]
    exact ⟨rem,line.mp (sol.trans rem)⟩
  · rintro ⟨rfl',f'⟩; exact (line.mpr f').trans rfl'.symm

theorem residual {r} (s : Slow r) (x y) :
    delta x y - delta (r x) (r y) = delta (x-r x) (y-r y) := by
  have := s x y
  have := s y x
  unfold delta; omega

/-- Replace a fractional breakpoint by two integer atoms without
changing any integer cost. -/
theorem split (k n q r : Int) (p : 0 ≤ r) (b : r < q) :
    (q*(n-k)-r).natAbs = (q-r).natAbs*delta n k+r.natAbs*delta n (k+1) := by
  unfold delta
  rw [← Int.natAbs_mul,← Int.natAbs_mul]
  have e : q*(n-k)-r=(q-r)*(n-k)+r*(n-(k+1)) := by
    rw [Int.sub_mul,show n-(k+1) = n-k-1 by omega,Int.mul_sub r _ 1,Int.mul_one]; omega
  by_cases h : n ≤ k
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q-r by omega) (show n-k ≤ 0 by omega)
    have := Int.mul_nonpos_of_nonneg_of_nonpos p (show n-(k+1) ≤ 0 by omega)
    omega
  · have := Int.mul_nonneg (show 0 ≤ q-r by omega) (show 0 ≤ n-k by omega)
    have := Int.mul_nonneg p (show 0 ≤ n-(k+1) by omega)
    omega

abbrev Events := List (Int × Nat)
def mass (p : Int → Bool) (l : Events) := ((l.filter fun x => p x.1).map Prod.snd).sum
def cost (l : Events) (n : Int) := (l.map fun x => x.2 * delta n x.1).sum

private theorem estimate (l : Events) (n m : Int) (p : Int → Bool)
    (grow : ∀ x, p x → delta m x = delta n x + delta n m) :
    cost l n + 2 * mass p l * delta n m ≤ cost l m + (l.map Prod.snd).sum * delta n m := by
  induction l with
  | nil => simp [mass,cost]
  | cons x l ih =>
    obtain ⟨x,w⟩ := x
    simp only [cost,mass,List.filter_cons,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    split
    · next h =>
      simp only [grow x h,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
      rw [Nat.mul_assoc] at ih
      omega
    · have t : delta n x ≤ delta m x + delta n m := by unfold delta; omega
      have := Nat.mul_le_mul_left w t
      rw [Nat.mul_add] at this; omega

theorem median (l : Events) (n : Int)
    (left : (l.map Prod.snd).sum ≤ 2 * mass (fun x => decide (x ≤ n)) l)
    (right : (l.map Prod.snd).sum ≤ 2 * mass (fun x => decide (n ≤ x)) l) :
    ∀ m, cost l n ≤ cost l m := by
  intro m
  by_cases h : n ≤ m
  · have := estimate l n m (fun x => decide (x ≤ n)) (by
      simp only [decide_eq_true_eq,delta]; intro x e; omega)
    have := Nat.mul_le_mul_right (delta n m) left; omega
  · have := estimate l n m (fun x => decide (n ≤ x)) (by
      simp only [decide_eq_true_eq,delta]; intro x e; omega)
    have := Nat.mul_le_mul_right (delta n m) right; omega

#print axioms row
#print axioms residual
#print axioms split
#print axioms median
end Exchange.Seam.Clock.Arithmetic
