import Std

namespace Toeplitz

structure Point where
  i : Int
  j : Int
  deriving DecidableEq, Repr

def width (a : Int) (neg : Bool) : Int := if neg then a else a + 1

def stride (a : Int) (neg : Bool) : Int := if neg then a + 1 else a

def label (a : Int) (neg : Bool) (P : Point) : Int :=
  stride a neg * P.i + width a neg * P.j - (if neg then 1 else 0)

def height (a s : Int) (neg : Bool) : Int :=
  if neg then 2*a*(a+1)-s else 2*a*(a+1)+s

def level (P : Point) : Int := P.i + P.j

def domain (a s : Int) (neg : Bool) (P : Point) : Prop :=
  1 ≤ P.i ∧ P.i ≤ width a neg ∧ 0 ≤ label a neg P ∧
  label a neg P < height a s neg

def decode (a : Int) (neg : Bool) (x : Int) : Point :=
  let W := width a neg
  if neg then ⟨1+x%W, x/W-(1+x%W)⟩ else ⟨W-x%W, x/W+1-(W-x%W)⟩

theorem label_pos (a : Int) (P : Point) :
    label a false P = (a+1)*level P-P.i := by
  simp [label, stride, width, level, Int.mul_add, Int.add_mul]
  omega

theorem label_neg (a : Int) (P : Point) :
    label a true P = a*level P+P.i-1 := by
  simp [label, stride, width, level, Int.mul_add, Int.add_mul]
  omega

theorem label_decode (a x : Int) (neg : Bool) :
    label a neg (decode a neg x) = x := by
  cases neg
  · rw [label_pos]
    have ht : level (decode a false x) = x/(a+1)+1 := by
      simp only [level, decode, Bool.false_eq_true, ↓reduceIte, width]
      omega
    rw [ht]
    simp only [decode, width, Bool.false_eq_true, ↓reduceIte, Int.mul_add, Int.mul_one]
    have h := Int.emod_add_ediv x (a+1)
    omega
  · rw [label_neg]
    have ht : level (decode a true x) = x/a := by
      simp only [level, decode, ↓reduceIte, width]
      omega
    rw [ht]
    simp only [decode, width, ↓reduceIte]
    have h := Int.emod_add_ediv x a
    omega

theorem decode_column (a x : Int) (neg : Bool) (ha : 0 < a) :
    1 ≤ (decode a neg x).i ∧ (decode a neg x).i ≤ width a neg := by
  cases neg
  · simp only [decode, width, Bool.false_eq_true, ↓reduceIte]
    have hg := Int.emod_nonneg x (by omega : a+1 ≠ 0)
    have hl := Int.emod_lt_of_pos x (by omega : 0 < a+1)
    omega
  · simp only [decode, width, ↓reduceIte]
    have hg := Int.emod_nonneg x (by omega : a ≠ 0)
    have hl := Int.emod_lt_of_pos x ha
    omega

def east (a : Int) (neg : Bool) (P : Point) : Point :=
  if P.i = width a neg then ⟨1, P.j + stride a neg⟩ else ⟨P.i + 1, P.j⟩

def north (P : Point) : Point := ⟨P.i, P.j+1⟩

theorem label_north (a : Int) (neg : Bool) (P : Point) :
    label a neg (north P) = label a neg P + width a neg := by
  simp only [label, north, Int.mul_add, Int.mul_one]
  omega

theorem label_east (a : Int) (neg : Bool) (P : Point) :
    label a neg (east a neg P) = label a neg P + stride a neg := by
  unfold east
  split
  · rename_i hh
    simp only [label, Int.mul_one, Int.mul_add]
    rw [hh, Int.mul_comm (stride a neg) (width a neg)]
    omega
  · simp only [label, Int.mul_add, Int.mul_one]
    omega

theorem decode_in_domain (a s x : Int) (neg : Bool) (ha : 0 < a)
    (hx : 0 ≤ x) (hx' : x < height a s neg) : domain a s neg (decode a neg x) := by
  obtain ⟨hl, hr⟩ := decode_column a x neg ha
  exact ⟨hl, hr, by simpa [label_decode] using hx, by simpa [label_decode] using hx'⟩

private theorem affine_ediv (w k b : Int) (hw : 0 < w) (hb : 0 ≤ b ∧ b < w) :
    (w*k+b)/w = k := by
  rw [Int.add_comm, Int.add_mul_ediv_left b k (by omega : w ≠ 0),
    Int.ediv_eq_zero_of_lt hb.1 hb.2, Int.zero_add]

private theorem affine_emod (w k b : Int) (hb : 0 ≤ b ∧ b < w) :
    (w*k+b)%w = b := by
  rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb.1 hb.2]

private theorem affine_nonneg (w k b : Int) (hw : 0 < w) (hb : 0 ≤ b ∧ b < w) :
    0 ≤ w*k+b ↔ 0 ≤ k := by
  constructor
  · intro H
    by_cases hk : 0 ≤ k
    · exact hk
    have hh := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ w by omega)
    rw [Int.mul_neg, Int.mul_one] at hh
    omega
  · intro h
    have hh := Int.mul_nonneg (show 0 ≤ w by omega) h
    omega

private theorem affine_lt (w k b t d : Int) (hw : 0 < w)
    (hb : 0 ≤ b ∧ b < w) (hd : 0 ≤ d ∧ d ≤ w) :
    w*k+b < w*t+d ↔ k < t ∨ (k=t ∧ b<d) := by
  have LOW (h : k < t) : w*k+w ≤ w*t := by
    simpa only [Int.mul_add, Int.mul_one] using
      Int.mul_le_mul_of_nonneg_left (show k+1 ≤ t by omega) (show 0 ≤ w by omega)
  have HIGH (h : t < k) : w*t+w ≤ w*k := by
    simpa only [Int.mul_add, Int.mul_one] using
      Int.mul_le_mul_of_nonneg_left (show t+1 ≤ k by omega) (show 0 ≤ w by omega)
  rcases Int.lt_trichotomy k t with h|rfl|h
  · have := LOW h
    omega
  · omega
  · have := HIGH h
    omega

private theorem label_pos_affine (a : Int) (P : Point) :
    label a false P = (a+1)*(level P-1) + (a+1-P.i) := by
  rw [label_pos, Int.mul_sub, Int.mul_one]
  omega

theorem decode_label (a : Int) (neg : Bool) (P : Point) (ha : 0 < a)
    (h : 1 ≤ P.i ∧ P.i ≤ width a neg) : decode a neg (label a neg P) = P := by
  rcases P with ⟨i,j⟩
  cases neg
  · rw [label_pos_affine]
    simp only [decode, width, Bool.false_eq_true, ↓reduceIte] at *
    rw [affine_ediv _ _ _ (by omega) (by omega), affine_emod _ _ _ (by omega)]
    simp [level]
    congr 1 <;> omega
  · rw [label_neg]
    have h' : a * level ⟨i,j⟩ + (⟨i,j⟩ : Point).i - 1 =
        a * level ⟨i,j⟩ + (i-1) := by simp only; omega
    rw [h']
    simp only [decode, width, ↓reduceIte] at *
    rw [affine_ediv _ _ _ (by omega) (by omega), affine_emod _ _ _ (by omega)]
    simp [level]
    congr 1 <;> omega

theorem domain_pos (a s : Int) (P : Point) (ha : 0 < a) (hs : 1 ≤ s ∧ s ≤ a)
    (h : 1 ≤ P.i ∧ P.i ≤ a+1) :
    domain a s false P ↔ 1 ≤ level P ∧
      (level P ≤ 2*a ∨ (level P = 2*a+1 ∧ a+1-s < P.i)) := by
  have H : height a s false = (a+1)*(2*a)+s := by
    simp only [height, Bool.false_eq_true, ↓reduceIte, Int.mul_comm (a+1) (2*a)]
  simp only [domain, width, Bool.false_eq_true, ↓reduceIte, H, label_pos_affine]
  rw [affine_nonneg _ _ _ (by omega) (by omega),
    affine_lt _ _ _ _ _ (by omega) (by omega) (by omega)]
  omega

theorem domain_neg (a s : Int) (P : Point) (ha : 0 < a) (hs : 1 ≤ s ∧ s < a)
    (h : 1 ≤ P.i ∧ P.i ≤ a) :
    domain a s true P ↔ 0 ≤ level P ∧
      (level P ≤ 2*a ∨ (level P = 2*a+1 ∧ P.i ≤ a-s)) := by
  have H : height a s true = a*(2*a+1)+(a-s) := by
    simp only [height, ↓reduceIte, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul,
      ← Int.mul_assoc, Int.mul_comm a 2]
    omega
  simp only [domain, width, ↓reduceIte, H, label_neg, Int.add_sub_assoc]
  rw [affine_nonneg _ _ _ (by omega) (by omega),
    affine_lt _ _ _ _ _ (by omega) (by omega) (by omega)]
  omega

#print axioms label_decode
#print axioms decode_label
#print axioms label_east
#print axioms domain_pos
#print axioms domain_neg


def band (h R : Int) (P : Point) : Prop :=
  1 ≤ P.i ∧ P.i ≤ h ∧ 0 ≤ P.j ∧ P.j < R

def index (p : Int) (P : Point) : Int := (P.i-P.j-p)/2

def bandNext (p : Int) (P : Point) : Point :=
  if level P % 2 = p then ⟨P.i+1,P.j⟩ else ⟨P.i,P.j+1⟩

def bandPrev (p : Int) (P : Point) : Point :=
  if level P % 2 = p then ⟨P.i,P.j-1⟩ else ⟨P.i-1,P.j⟩

theorem band_next_rises (p : Int) (P : Point) :
    level (bandNext p P) = level P + 1 := by
  simp only [bandNext]; split <;> simp only [level] <;> omega

theorem band_prev_falls (p : Int) (P : Point) :
    level (bandPrev p P) = level P - 1 := by
  simp only [bandPrev]; split <;> simp only [level] <;> omega

theorem band_prev_next (p : Int) (P : Point) (hp : 0 ≤ p ∧ p ≤ 1) :
    bandPrev p (bandNext p P) = P := by
  unfold bandPrev
  rw [band_next_rises]
  rcases P with ⟨i,j⟩
  simp only [bandNext,level]
  split <;> split <;> simp_all <;> omega

theorem band_next_prev (p : Int) (P : Point) (hp : 0 ≤ p ∧ p ≤ 1) :
    bandNext p (bandPrev p P) = P := by
  unfold bandNext
  rw [band_prev_falls]
  rcases P with ⟨i,j⟩
  simp only [bandPrev,level]
  split <;> split <;> simp_all <;> omega

theorem band_index_invariant (p : Int) (P : Point) (hp : 0 ≤ p ∧ p ≤ 1) :
    index p (bandNext p P) = index p P := by
  unfold bandNext
  split <;> simp only [index, level] at * <;> omega

def input (p h R : Int) (P : Point) : Prop :=
  band h R P ∧
  ((P.j=0 ∧ P.i%2=p) ∨ (P.i=1 ∧ P.j%2=p))

def output (p h R : Int) (P : Point) : Prop :=
  band h R P ∧
  ((P.i=h ∧ (h+P.j)%2=p) ∨ (P.j=R-1 ∧ (P.i+R)%2=p))

theorem band_input_iff (p h R : Int) (P : Point) (hp : 0 ≤ p ∧ p ≤ 1)
    (hb : band h R P) : input p h R P ↔ ¬ band h R (bandPrev p P) := by
  unfold input bandPrev
  simp only [band, level] at *
  split <;> simp only <;> omega

theorem band_output_iff (p h R : Int) (P : Point) (hp : 0 ≤ p ∧ p ≤ 1)
    (hb : band h R P) : output p h R P ↔ ¬ band h R (bandNext p P) := by
  unfold output bandNext
  simp only [band, level] at *
  split <;> simp only <;> omega

def lowerIndex (p R : Int) : Int := -p-(R-1-p)/2
def upperIndex (p h : Int) : Int := (h-p)/2

theorem input_index_range (p h R : Int) (P : Point)
    (_hp : 0 ≤ p ∧ p ≤ 1) (H : input p h R P) :
    lowerIndex p R ≤ index p P ∧ index p P ≤ upperIndex p h := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := H
  rcases h5 with ⟨hj,hi⟩|⟨hi,hj⟩ <;>
    simp only [index, lowerIndex, upperIndex] <;> omega

theorem input_index_injective (p h R : Int) (P Q : Point)
    (_hp : 0 ≤ p ∧ p ≤ 1) (H : input p h R P) (K : input p h R Q)
    (eq : index p P = index p Q) : P = Q := by
  rcases P with ⟨i,j⟩
  rcases Q with ⟨k,l⟩
  obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := H
  obtain ⟨⟨k1,k2,k3,k4⟩,k5⟩ := K
  simp only [index] at *
  congr 1 <;> omega

theorem input_index_surjective (p h R d : Int)
    (hp : 0 ≤ p ∧ p ≤ 1) (hh : 1 ≤ h) (hr : 1 ≤ R)
    (hd : lowerIndex p R ≤ d ∧ d ≤ upperIndex p h) :
    ∃ P, input p h R P ∧ index p P = d := by
  simp only [lowerIndex, upperIndex] at hd
  by_cases H : 1 ≤ 2*d+p
  · refine ⟨⟨2*d+p,0⟩,?_⟩
    simp only [input, band,index]
    exact ⟨⟨⟨H,by omega,by omega,hr⟩,Or.inl ⟨True.intro,by omega⟩⟩,by omega⟩
  · refine ⟨⟨1,-p-2*d⟩,?_⟩
    simp only [input, band,index]
    exact ⟨⟨⟨by omega,hh,by omega,by omega⟩,Or.inr ⟨True.intro,by omega⟩⟩,by omega⟩

theorem band_inside (a s : Int) (neg : Bool) (P : Point)
    (ha : 0 < a) (hs : 1 ≤ s ∧ s ≤ width a neg - 1)
    (hb : band (width a neg-s) (a+s+(if neg then 1 else 0)) P) :
    domain a s neg P := by
  obtain ⟨h1,h2,h3,h4⟩ := hb
  cases neg
  · simp only [width, Bool.false_eq_true, ↓reduceIte] at *
    apply (domain_pos a s P ha (by omega) ⟨h1,by omega⟩).2
    unfold level
    omega
  · simp only [width, ↓reduceIte] at *
    apply (domain_neg a s P ha (by omega) ⟨h1,by omega⟩).2
    unfold level
    omega

#print axioms band_index_invariant
#print axioms input_index_surjective
#print axioms band_inside


theorem output_index_range (p h R : Int) (P : Point)
    (_hp : 0 ≤ p ∧ p ≤ 1) (H : output p h R P) :
    lowerIndex p R ≤ index p P ∧ index p P ≤ upperIndex p h := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := H
  rcases h5 with ⟨hi,hj⟩|⟨hj,hi⟩ <;>
    simp only [index, lowerIndex, upperIndex] <;> omega

theorem output_index_injective (p h R : Int) (P Q : Point)
    (H : output p h R P) (K : output p h R Q)
    (eq : index p P = index p Q) : P = Q := by
  rcases P with ⟨i,j⟩
  rcases Q with ⟨k,l⟩
  obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := H
  obtain ⟨⟨k1,k2,k3,k4⟩,k5⟩ := K
  simp only [index] at *
  congr 1 <;> omega

theorem output_index_surjective (p h R d : Int)
    (hp : 0 ≤ p ∧ p ≤ 1) (hh : 1 ≤ h) (hr : 1 ≤ R)
    (hd : lowerIndex p R ≤ d ∧ d ≤ upperIndex p h) :
    ∃ P, output p h R P ∧ index p P = d := by
  simp only [lowerIndex, upperIndex] at hd
  by_cases H : h-p-2*d < R
  · refine ⟨⟨h,h-p-2*d⟩,?_⟩
    simp only [output, band,index]
    exact ⟨⟨⟨hh,by omega,by omega,H⟩,Or.inl ⟨True.intro,by omega⟩⟩,by omega⟩
  · refine ⟨⟨2*d+R+p,R-1⟩,?_⟩
    simp only [output, band,index]
    exact ⟨⟨⟨by omega,by omega,by omega,by omega⟩,Or.inr ⟨True.intro,by omega⟩⟩,by omega⟩

theorem index_interval_sum (a s p : Int) (hp : p = 0 ∨ p = 1) :
    lowerIndex p (a+s+p) + upperIndex p (a+1-p-s) = 1-2*p-s := by
  rcases hp with rfl|rfl <;> simp only [lowerIndex,upperIndex] <;> omega

#print axioms output_index_surjective
#print axioms index_interval_sum

end Toeplitz
