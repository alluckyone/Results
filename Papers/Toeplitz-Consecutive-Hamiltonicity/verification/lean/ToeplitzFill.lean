import Std

namespace Toeplitz

def absI (x : Int) : Int := if x < 0 then -x else x

theorem absI_cases (x : Int) : (x≤0 ∧ absI x = -x) ∨ (0≤x ∧ absI x=x) := by
  unfold absI
  split <;> omega

theorem absI_sum (s c j : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    absI (j-c)+absI (j-(s-1-c))≤s-1 := by
  rcases absI_cases (j-c) with ⟨h,h'⟩|⟨h,h'⟩ <;>
    rcases absI_cases (j-(s-1-c)) with ⟨k,k'⟩|⟨k,k'⟩ <;> omega

def fillLo (c i j : Int) : Int := (i+absI (j-c))/2
def fillHi (s c i j : Int) : Int := (i+s-absI (j-(s-1-c)))/2

/-- Rank of a vertex in the direct reflection filling. Equal-rank neighbors
are the selected grid edges. This construction does not invoke gyration. -/
def fillRank (s c i j : Int) : Int := max (fillLo c i j) (min i (fillHi s c i j))

theorem lo_le_hi (s c i j : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    fillLo c i j≤fillHi s c i j := by
  have H := absI_sum s c j hc hj
  unfold fillLo fillHi
  omega

theorem fill_rank_bounds (s c i j : Int) (hc : 0≤c ∧ c<s)
    (hi : 0≤i ∧ i<s) (hj : 0≤j ∧ j<s) :
    0≤fillRank s c i j ∧ fillRank s c i j < s := by
  have H := absI_sum s c j hc hj
  have A := absI_cases (j-c)
  have B := absI_cases (j-(s-1-c))
  unfold fillRank fillLo fillHi
  by_cases A1 : (i+absI (j-c))/2 ≤ min i ((i+s-absI (j-(s-1-c)))/2)
  · rw [Int.max_eq_right A1]
    by_cases B1 : i≤(i+s-absI (j-(s-1-c)))/2
    · rw [Int.min_eq_left B1]; omega
    · rw [Int.min_eq_right (by omega : (i+s-absI (j-(s-1-c)))/2 ≤ i)]; omega
  · rw [Int.max_eq_left (by omega : min i ((i+s-absI (j-(s-1-c)))/2) ≤ (i+absI (j-c))/2)]
    omega

theorem rank_left (s c i j k : Int) (hik : i<k) :
    fillRank s c i j=k ↔ (2*k-i ≤ absI (j-c) ∧ absI (j-c)≤2*k+1-i) := by
  have K : min i (fillHi s c i j) ≤ i := Int.min_le_left _ _
  unfold fillRank fillLo
  by_cases H : min i (fillHi s c i j) ≤ (i+absI (j-c))/2
  · rw [Int.max_eq_left H]
    omega
  · rw [Int.max_eq_right (by omega : (i+absI (j-c))/2 ≤ min i (fillHi s c i j))]
    omega

theorem rank_right (s c i j k : Int) (hik : k<i)
    (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    fillRank s c i j=k ↔
      (i+s-2*k-1 ≤ absI (j-(s-1-c)) ∧ absI (j-(s-1-c))≤i+s-2*k) := by
  have L := lo_le_hi s c i j hc hj
  unfold fillRank
  by_cases H : fillHi s c i j≤i
  · rw [Int.min_eq_right H,Int.max_eq_right L]
    unfold fillHi
    omega
  · rw [Int.min_eq_left (by omega : i≤fillHi s c i j)]
    have K : i≤max (fillLo c i j) i := Int.le_max_right _ _
    unfold fillHi at H
    omega

theorem rank_center (s c j k : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    fillRank s c k j=k ↔
      (absI (j-c)≤k+1 ∧ absI (j-(s-1-c))≤s-k) := by
  have L := lo_le_hi s c k j hc hj
  unfold fillRank
  by_cases H : fillHi s c k j<k
  · rw [Int.min_eq_right (by omega : fillHi s c k j≤k),Int.max_eq_right L]
    unfold fillHi at *
    omega
  · rw [Int.min_eq_left (by omega : k≤fillHi s c k j)]
    by_cases F : fillLo c k j≤k
    · rw [Int.max_eq_right F]
      unfold fillLo fillHi at *
      omega
    · rw [Int.max_eq_left (by omega : k≤fillLo c k j)]
      unfold fillLo fillHi at *
      omega


theorem absI_iff (x d : Int) : absI x≤d ↔ -d≤x ∧ x≤d := by
  rcases absI_cases x with ⟨h,h'⟩|⟨h,h'⟩ <;> omega

def Square (s i j : Int) : Prop := 0≤i ∧ i<s ∧ 0≤j ∧ j<s

def Near (P Q : Int × Int) : Prop :=
  (P.1=Q.1 ∧ (P.2+1=Q.2 ∨ Q.2+1=P.2)) ∨
  (P.2=Q.2 ∧ (P.1+1=Q.1 ∨ Q.1+1=P.1))

def InRank (s c k : Int) (P : Int × Int) := Square s P.1 P.2 ∧ fillRank s c P.1 P.2=k

inductive FillReach (s c k : Int) : (Int × Int) → (Int × Int) → Prop
  | refl {p} : InRank s c k p → FillReach s c k p p
  | edge {p q} : InRank s c k p → InRank s c k q → Near p q → FillReach s c k p q
  | trans {p q r} : FillReach s c k p q → FillReach s c k q r → FillReach s c k p r

theorem FillReach.symm {s c k : Int} {p q : Int × Int}
    (h : FillReach s c k p q) : FillReach s c k q p := by
  induction h with
  | refl H => exact FillReach.refl H
  | edge P Q h =>
    apply FillReach.edge Q P
    simp only [Near] at *
    omega
  | trans H K IH IK => exact FillReach.trans IK IH

theorem closer (s c j u : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s)
    (h : absI (j-c)=u+1) (hu : 0≤u) :
    ∃ j', (0≤j' ∧ j'<s) ∧ absI (j'-c)=u ∧ (j'+1=j ∨ j+1=j') := by
  rcases absI_cases (j-c) with ⟨H,J⟩|⟨H,J⟩
  · refine ⟨j+1,by omega,?_,Or.inr rfl⟩
    rcases absI_cases (j+1-c) with ⟨K,L⟩|⟨K,L⟩ <;> omega
  · refine ⟨j-1,by omega,?_,Or.inl (by omega)⟩
    rcases absI_cases (j-1-c) with ⟨K,L⟩|⟨K,L⟩ <;> omega

theorem reach_center_left (s c k : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s)
    (i j : Int) (p : InRank s c k (i,j)) (hi : i≤k) :
    ∃ y, InRank s c k (k,y) ∧ FillReach s c k (i,j) (k,y) := by
  suffices H : ∀ d : Nat, ∀ i j : Int, (k-i).toNat=d → i≤k →
      InRank s c k (i,j) → ∃ y, InRank s c k (k,y) ∧ FillReach s c k (i,j) (k,y) from
    H _ i j rfl hi p
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hd hi P
    by_cases H : i=k
    · subst i; exact ⟨j,P,FillReach.refl P⟩
    have P' : fillRank s c i j=k := P.2
    have ⟨i0,is,j0,js⟩ := P.1
    have J : absI (j-c)=2*k-i ∨ absI (j-c)=2*k+1-i := by
      have K := (rank_left s c i j k (by omega)).1 P'
      omega
    have G : ∃ j', (0≤j' ∧ j'<s) ∧ absI (j'-c)=2*k-i ∧
        FillReach s c k (i,j) (i,j') := by
      rcases J with J|J
      · exact ⟨j,⟨j0,js⟩,J,FillReach.refl P⟩
      · obtain ⟨z,hz,E,W⟩ := closer s c j (2*k-i) hc ⟨j0,js⟩ (by omega) (by omega)
        refine ⟨z,hz,E,FillReach.edge P ⟨⟨i0,is,hz.1,hz.2⟩,?_⟩ (Or.inl ⟨rfl,W.symm⟩)⟩
        exact (rank_left s c i z k (by omega)).2 (by omega)
    obtain ⟨z,hz,ez,R⟩ := G
    have Q : InRank s c k (i+1,z) := by
      refine ⟨⟨by omega,by omega,hz.1,hz.2⟩,?_⟩
      change fillRank s c (i+1) z=k
      by_cases K : i+1=k
      · rw [K]
        apply (rank_center s c z k hc hz).2
        have B := absI_sum s c z hc hz
        omega
      · exact (rank_left s c (i+1) z k (by omega)).2 (by omega)
    have T : InRank s c k (i,z) := ⟨⟨i0,is,hz.1,hz.2⟩,
      (rank_left s c i z k (by omega)).2 (by omega)⟩
    obtain ⟨y,hy,HR⟩ := ih (k-(i+1)).toNat (by omega) (i+1) z rfl (by omega) Q
    exact ⟨y,hy,R.trans ((FillReach.edge T Q (Or.inr ⟨rfl,Or.inl rfl⟩)).trans HR)⟩

theorem reach_center_right (s c k : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s)
    (i j : Int) (p : InRank s c k (i,j)) (hi : k≤i) :
    ∃ y, InRank s c k (k,y) ∧ FillReach s c k (i,j) (k,y) := by
  suffices H : ∀ d : Nat, ∀ i j : Int, (i-k).toNat=d → k≤i →
      InRank s c k (i,j) → ∃ y, InRank s c k (k,y) ∧ FillReach s c k (i,j) (k,y) from
    H _ i j rfl hi p
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hd hi P
    by_cases H : i=k
    · subst i; exact ⟨j,P,FillReach.refl P⟩
    have P' : fillRank s c i j=k := P.2
    have ⟨i0,is,j0,js⟩ := P.1
    let c' := s-1-c
    let u := i+s-2*k-1
    have J : absI (j-c')=u ∨ absI (j-c')=u+1 := by
      have K := (rank_right s c i j k (by omega) hc ⟨j0,js⟩).1 P'
      unfold u c'
      omega
    have G : ∃ z, (0≤z ∧ z<s) ∧ absI (z-c')=u ∧ FillReach s c k (i,j) (i,z) := by
      rcases J with J|J
      · exact ⟨j,⟨j0,js⟩,J,FillReach.refl P⟩
      · obtain ⟨z,hz,E,W⟩ := closer s c' j u (by unfold c'; omega) ⟨j0,js⟩ J (by unfold u; omega)
        refine ⟨z,hz,E,FillReach.edge P ⟨⟨i0,is,hz.1,hz.2⟩,?_⟩ (Or.inl ⟨rfl,W.symm⟩)⟩
        apply (rank_right s c i z k (by omega) hc hz).2
        unfold c' u at E
        omega
    obtain ⟨z,hz,ez,R⟩ := G
    unfold c' u at ez
    have Q : InRank s c k (i-1,z) := by
      refine ⟨⟨by omega,by omega,hz.1,hz.2⟩,?_⟩
      change fillRank s c (i-1) z=k
      by_cases K : i-1=k
      · rw [K]
        apply (rank_center s c z k hc hz).2
        have B := absI_sum s c z hc hz
        omega
      · exact (rank_right s c (i-1) z k (by omega) hc hz).2 (by omega)
    have T : InRank s c k (i,z) := ⟨⟨i0,is,hz.1,hz.2⟩,
      (rank_right s c i z k (by omega) hc hz).2 (by omega)⟩
    obtain ⟨y,hy,HR⟩ := ih ((i-1)-k).toNat (by omega) (i-1) z rfl (by omega) Q
    exact ⟨y,hy,R.trans ((FillReach.edge T Q (Or.inr ⟨rfl,Or.inr (by omega)⟩)).trans HR)⟩

theorem center_interval (s c k x y z : Int) (hc : 0≤c ∧ c<s)
    (X : InRank s c k (k,x)) (Y : InRank s c k (k,y)) (hx : x≤z) (hy : z≤y) :
    InRank s c k (k,z) := by
  obtain ⟨⟨k0,ks,x0,xs⟩,A⟩ := X
  obtain ⟨⟨_,_,y0,ys⟩,B⟩ := Y
  have H := (rank_center s c x k hc ⟨x0,xs⟩).1 A
  have J := (rank_center s c y k hc ⟨y0,ys⟩).1 B
  rw [absI_iff,absI_iff] at H J
  have Z : 0≤z ∧ z<s := by omega
  refine ⟨⟨k0,ks,Z.1,Z.2⟩, (rank_center s c z k hc Z).2 ?_⟩
  rw [absI_iff,absI_iff]
  omega

theorem center_connected (s c k x y : Int) (hc : 0≤c ∧ c<s)
    (X : InRank s c k (k,x)) (Y : InRank s c k (k,y)) :
    FillReach s c k (k,x) (k,y) := by
  suffices H : ∀ d : Nat, ∀ u v : Int, u≤v → (v-u).toNat=d →
      InRank s c k (k,u) → InRank s c k (k,v) → FillReach s c k (k,u) (k,v) by
    by_cases E : x≤y
    · exact H _ x y E rfl X Y
    · exact (H _ y x (by omega) rfl Y X).symm
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u v huv hd hu hv
    by_cases E : u=v
    · subst v; exact FillReach.refl hu
    have pivot := center_interval s c k u v (u+1) hc hu hv (by omega) (by omega)
    exact (FillReach.edge hu pivot (Or.inl ⟨rfl,Or.inl rfl⟩)).trans
      (ih (v-(u+1)).toNat (by omega) (u+1) v (by omega) rfl pivot hv)

theorem rank_connected (s c k : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s)
    (i j u v : Int) (P : InRank s c k (i,j)) (Q : InRank s c k (u,v)) :
    FillReach s c k (i,j) (u,v) := by
  have H (x y : Int) (V : InRank s c k (x,y)) :
      ∃ z, InRank s c k (k,z) ∧ FillReach s c k (x,y) (k,z) := by
    by_cases E : x≤k
    · exact reach_center_left s c k hc hk x y V E
    · exact reach_center_right s c k hc hk x y V (by omega)
  obtain ⟨x,X,A⟩ := H i j P
  obtain ⟨y,Y,B⟩ := H u v Q
  exact A.trans ((center_connected s c k x y hc X Y).trans B.symm)

#print axioms rank_connected


theorem absI_add (x : Int) (h : 0≤x) : absI (x+1)=absI x+1 := by
  simp [absI, Int.not_lt.mpr h,show ¬ x+1<0 by omega]
theorem absI_sub (x : Int) (h : x≤0) : absI (x-1)=absI x+1 := by
  rcases absI_cases x with ⟨_,A⟩|⟨_,A⟩ <;>
    rw [A] <;> simp [absI,show x-1<0 by omega] <;> omega
theorem absI_inLeft (x : Int) (h : x<0) : absI (x+1)=absI x-1 := by
  rcases absI_cases (x+1) with ⟨_,A⟩|⟨_,A⟩ <;>
    rw [A] <;> simp [absI,h] <;> omega
theorem absI_inRight (x : Int) (h : 0<x) : absI (x-1)=absI x-1 := by
  simp [absI,show ¬ x<0 by omega,show ¬ x-1<0 by omega]

def activeL (s c k i j : Int) : Prop :=
  if i=0 then absI (j-c)%2=1 else fillRank s c (i-1) j=k
def activeR (s c k i j : Int) : Prop :=
  if i=s-1 then (2*s-absI (j-(s-1-c)))%2=1 else fillRank s c (i+1) j=k
def activeB (s c k i j : Int) : Prop :=
  if j=0 then (i+c+1)%2=1 else fillRank s c i (j-1)=k
def activeT (s c k i j : Int) : Prop :=
  if j=s-1 then (s+i-c)%2=1 else fillRank s c i (j+1)=k

def xorP (A B : Prop) : Prop := (A ∧ ¬ B) ∨ (B ∧ ¬ A)

theorem left_lr (s c k i j : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s)
    (P : InRank s c k (i,j)) (hk' : i<k) :
    (activeL s c k i j ↔ absI (j-c)=2*k+1-i) ∧
    (activeR s c k i j ↔ absI (j-c)=2*k-i) := by
  rcases P with ⟨⟨i0,is,j0,js⟩,P⟩
  have W : fillRank s c i j=k := P
  have D := (rank_left s c i j k hk').1 W
  constructor
  · unfold activeL
    split
    · rename_i E
      omega
    · rw [rank_left s c (i-1) j k (by omega)]
      omega
  · unfold activeR
    rw [if_neg (by omega : i≠ s-1)]
    by_cases T : i+1=k
    · rw [T,rank_center s c j k hc ⟨j0,js⟩]
      have E := absI_sum s c j hc ⟨j0,js⟩
      omega
    · rw [rank_left s c (i+1) j k (by omega)]
      omega

theorem left_bt (s c k i j : Int) (hc : 0≤c ∧ c<s) (hk' : i<k)
    (P : InRank s c k (i,j)) :
    xorP (activeB s c k i j) (activeT s c k i j) := by
  rcases P with ⟨⟨i0,is,j0,js⟩,P⟩
  have W : fillRank s c i j=k := P
  have D := (rank_left s c i j k hk').1 W
  by_cases C : j<c
  · have X : absI (j-c)=c-j := by simp [absI, show j-c<0 by omega]; omega
    have E : (activeB s c k i j ↔ absI (j-c)=2*k-i) := by
      unfold activeB
      split
      · omega
      · rw [rank_left s c i (j-1) k hk']
        have A := absI_sub (j-c) (by omega)
        have K : j-1-c=j-c-1 := by omega
        rw [K,A]
        omega
    have F : (activeT s c k i j ↔ absI (j-c)=2*k+1-i) := by
      unfold activeT
      rw [if_neg (by omega : j≠s-1),rank_left s c i (j+1) k hk']
      have A := absI_inLeft (j-c) (by omega)
      have K : j+1-c=j-c+1 := by omega
      rw [K,A]
      omega
    unfold xorP
    rw [E,F]
    omega
  · have X : absI (j-c)=j-c := by simp [absI, show ¬j-c<0 by omega]
    have E : (activeB s c k i j ↔ absI (j-c)=2*k+1-i) := by
      unfold activeB
      rw [if_neg (by omega : j≠0),rank_left s c i (j-1) k hk']
      have A := absI_inRight (j-c) (by omega)
      have K : j-1-c=j-c-1 := by omega
      rw [K,A]
      omega
    have F : (activeT s c k i j ↔ absI (j-c)=2*k-i) := by
      unfold activeT
      split
      · omega
      · rw [rank_left s c i (j+1) k hk']
        have A := absI_add (j-c) (by omega)
        have K : j+1-c=j-c+1 := by omega
        rw [K,A]
        omega
    unfold xorP
    rw [E,F]
    omega

theorem rank_reflect (s c i j : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    fillRank s (s-1-c) (s-1-i) j = s-1-fillRank s c i j := by
  have H := lo_le_hi s c i j hc hj
  have E : fillLo (s-1-c) (s-1-i) j = s-1-fillHi s c i j := by
    unfold fillLo fillHi
    omega
  have F : fillHi s (s-1-c) (s-1-i) j = s-1-fillLo c i j := by
    unfold fillLo fillHi
    have L : s-1-(s-1-c)=c := by omega
    rw [L]
    omega
  unfold fillRank
  rw [E,F]
  by_cases L : i≤fillLo c i j
  · rw [Int.min_eq_left (by omega : i≤fillHi s c i j),Int.max_eq_left L,
      Int.min_eq_right (by omega : s-1-fillLo c i j≤s-1-i),
      Int.max_eq_right (by omega : s-1-fillHi s c i j≤s-1-fillLo c i j)]
  · by_cases R : fillHi s c i j≤i
    · rw [Int.min_eq_right R,Int.max_eq_right H,
        Int.min_eq_left (by omega : s-1-i≤s-1-fillLo c i j),
        Int.max_eq_left (by omega : s-1-i≤s-1-fillHi s c i j)]
    · rw [Int.min_eq_left (by omega : i≤fillHi s c i j),
        Int.max_eq_right (by omega : fillLo c i j≤i),
        Int.min_eq_left (by omega : s-1-i≤s-1-fillLo c i j),
        Int.max_eq_right (by omega : s-1-fillHi s c i j≤s-1-i)]

theorem reflect_lr (s c k i j : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    (activeL s (s-1-c) (s-1-k) (s-1-i) j ↔ activeR s c k i j) ∧
    (activeR s (s-1-c) (s-1-k) (s-1-i) j ↔ activeL s c k i j) := by
  constructor
  · unfold activeL activeR
    by_cases E : i=s-1
    · rw [if_pos (by omega : s-1-i=0),if_pos E]
      omega
    · rw [if_neg (by omega : s-1-i≠0),if_neg E,
        show s-1-i-1=s-1-(i+1) by omega,rank_reflect s c (i+1) j hc hj]
      omega
  · unfold activeR activeL
    by_cases E : i=0
    · rw [if_pos (by omega : s-1-i=s-1),if_pos E,show s-1-(s-1-c)=c by omega]
      omega
    · rw [if_neg (by omega : s-1-i≠s-1),if_neg E,
        show s-1-i+1=s-1-(i-1) by omega,rank_reflect s c (i-1) j hc hj]
      omega

theorem reflect_bt (s c k i j : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    (activeB s (s-1-c) (s-1-k) (s-1-i) j ↔ activeB s c k i j) ∧
    (activeT s (s-1-c) (s-1-k) (s-1-i) j ↔ activeT s c k i j) := by
  constructor
  · unfold activeB
    split
    · omega
    · rw [rank_reflect s c i (j-1) hc (by omega)]
      omega
  · unfold activeT
    split
    · omega
    · rw [rank_reflect s c i (j+1) hc (by omega)]
      omega

theorem fill_off_center (s c k i j : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s)
    (P : InRank s c k (i,j)) (h : i≠k) :
    xorP (activeL s c k i j) (activeR s c k i j) ∧
    xorP (activeB s c k i j) (activeT s c k i j) := by
  by_cases H : i<k
  · obtain ⟨A,B⟩ := left_lr s c k i j hc hk P H
    refine ⟨?_, left_bt s c k i j hc H P⟩
    have W : fillRank s c i j=k := P.2
    have D := (rank_left s c i j k H).1 W
    unfold xorP
    rw [A,B]
    omega
  · obtain ⟨⟨i0,is,j0,js⟩,F⟩ := P
    have F' : fillRank s c i j=k := F
    have P' : InRank s (s-1-c) (s-1-k) (s-1-i,j) := by
      refine ⟨⟨by omega,by omega,j0,js⟩,?_⟩
      change fillRank s (s-1-c) (s-1-i) j=s-1-k
      rw [rank_reflect s c i j hc ⟨j0,js⟩,F']
    have hc' : 0≤s-1-c ∧ s-1-c<s := by omega
    have K' : 0≤s-1-k ∧ s-1-k<s := by omega
    have lt : s-1-i<s-1-k := by omega
    have ⟨A,B⟩ := left_lr s (s-1-c) (s-1-k) (s-1-i) j hc' K' P' lt
    have C := left_bt s (s-1-c) (s-1-k) (s-1-i) j hc' lt P'
    have ⟨U,V⟩ := reflect_lr s c k i j hc ⟨j0,js⟩
    have ⟨W,Z⟩ := reflect_bt s c k i j hc ⟨j0,js⟩
    have FR : fillRank s (s-1-c) (s-1-i) j=s-1-k := P'.2
    have D := (rank_left s (s-1-c) (s-1-i) j (s-1-k) lt).1 FR
    refine ⟨?_,by rwa [W,Z] at C⟩
    rw [U] at A
    rw [V] at B
    unfold xorP
    rw [A,B]
    omega

#print axioms fill_off_center


theorem center_lr (s c k j : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s)
    (P : InRank s c k (k,j)) :
    (activeL s c k k j ↔ (j=c-k-1 ∨ j=c+k+1)) ∧
    (activeR s c k k j ↔ (j=(s-1-c)-(s-k) ∨ j=(s-1-c)+(s-k))) := by
  obtain ⟨⟨_,_,j0,js⟩,P⟩ := P
  have J : 0≤j ∧ j<s := ⟨j0,js⟩
  have P' : fillRank s c k j=k := P
  have ⟨L,R⟩ := (rank_center s c j k hc J).1 P'
  have A := absI_cases (j-c)
  have B := absI_cases (j-(s-1-c))
  constructor
  · unfold activeL
    split
    · omega
    · rw [rank_left s c (k-1) j k (by omega)]
      omega
  · unfold activeR
    split
    · omega
    · rw [rank_right s c (k+1) j k (by omega) hc J]
      omega

theorem center_bt (s c k j : Int) (hc : 0≤c ∧ c<s) (_hk : 0≤k ∧ k<s)
    (P : InRank s c k (k,j)) :
    (activeB s c k k j ↔ (j≠c-k-1 ∧ j≠(s-1-c)-(s-k))) ∧
    (activeT s c k k j ↔ (j≠c+k+1 ∧ j≠(s-1-c)+(s-k))) := by
  obtain ⟨⟨_,_,j0,js⟩,P⟩ := P
  have J : 0≤j ∧ j<s := ⟨j0,js⟩
  have P' : fillRank s c k j=k := P
  have ⟨L,R⟩ := (rank_center s c j k hc J).1 P'
  rw [absI_iff] at L R
  constructor
  · unfold activeB
    split
    · omega
    · rw [rank_center s c (j-1) k hc (by omega),absI_iff,absI_iff]
      omega
  · unfold activeT
    split
    · omega
    · rw [rank_center s c (j+1) k hc (by omega),absI_iff,absI_iff]
      omega

noncomputable def indicator (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

theorem indicator_true {P : Prop} (h : P) : indicator P = 1 := by
  classical
  simp [indicator,h]

theorem indicator_false {P : Prop} (h : ¬ P) : indicator P = 0 := by
  classical
  simp [indicator,h]

theorem xor_weight {P Q : Prop} (h : xorP P Q) : indicator P+indicator Q=1 := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · rw [indicator_true h,indicator_false h']
  · rw [indicator_true h,indicator_false h']

theorem separate_degree (A B C D L R S T : Prop)
    (h₁ : ¬(A ∧ B)) (h₂ : ¬ (C ∧ D)) (h₃ : ¬ (A ∧ C)) (h₄ : ¬ (B ∧ D))
    (hl : L ↔ A∨B) (hr : R ↔ C∨D) (hs : S ↔ ¬ A ∧ ¬ C) (ht : T ↔ ¬ B ∧ ¬ D) :
    indicator L+indicator R+indicator S+indicator T=2 := by
  classical
  simp only [indicator,hl,hr,hs,ht]
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    simp_all

theorem fill_degree (s c k i j : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s)
    (P : InRank s c k (i,j)) :
    indicator (activeL s c k i j)+indicator (activeR s c k i j)+
    indicator (activeB s c k i j)+indicator (activeT s c k i j)=2 := by
  by_cases H : i=k
  · subst i
    obtain ⟨L,R⟩ := center_lr s c k j hc hk P
    obtain ⟨B,T⟩ := center_bt s c k j hc hk P
    have H : 0≤j ∧ j<s := ⟨P.1.2.2.1,P.1.2.2.2⟩
    exact separate_degree _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) L R B T
  · obtain ⟨X,Y⟩ := fill_off_center s c k i j hc hk P H
    have A := xor_weight X
    have B := xor_weight Y
    omega

theorem boundary_rank_left (s c j : Int) (_hc : 0≤c ∧ c<s) (_hj : 0≤j ∧ j<s) :
    fillRank s c 0 j = absI (j-c)/2 := by
  have A := absI_cases (j-c)
  have M := Int.min_le_left 0 (fillHi s c 0 j)
  unfold fillRank fillLo
  rw [Int.max_eq_left (by omega : min 0 (fillHi s c 0 j) ≤ (0+absI (j-c))/2)]
  omega

theorem boundary_rank_right (s c j : Int) (hc : 0≤c ∧ c<s) (hj : 0≤j ∧ j<s) :
    fillRank s c (s-1) j = (2*s-absI (j-(s-1-c)))/2
      - (if absI (j-(s-1-c))%2=0 then 1 else 0) := by
  have A := rank_reflect s c (s-1) j hc hj
  rw [show s-1-(s-1)=0 by omega,boundary_rank_left s (s-1-c) j (by omega) hj] at A
  split <;> omega

theorem boundary_rank_bottom (s c i : Int) (hc : 0≤c ∧ c<s)
    (h : (i+c+1)%2=1) : fillRank s c i 0 = (i+c+1)/2 := by
  have X : absI (0-c)=c := by rcases absI_cases (0-c) with H|H <;> omega
  have Y : absI (0-(s-1-c))=s-1-c := by rcases absI_cases (0-(s-1-c)) with H|H <;> omega
  unfold fillRank fillLo fillHi
  rw [X,Y]
  have F : (i+s-(s-1-c))/2 = (i+c+1)/2 := by omega
  rw [F]
  have M := Int.min_le_right i ((i+c+1)/2)
  rw [show (i+c)/2=(i+c+1)/2 by omega,Int.max_eq_left M]

theorem boundary_rank_top (s c i : Int) (hc : 0≤c ∧ c<s)
    (h : (s+i-c)%2=1) : fillRank s c i (s-1) = (s+i-c)/2 := by
  have X : absI (s-1-c)=s-1-c := by rcases absI_cases (s-1-c) with H|H <;> omega
  have Y : absI (s-1-(s-1-c))=c := by rcases absI_cases (s-1-(s-1-c)) with H|H <;> omega
  unfold fillRank fillLo fillHi
  rw [X,Y]
  have F : (i+s-c)/2 = (s+i-c)/2 := by omega
  rw [F]
  have M := Int.min_le_right i ((s+i-c)/2)
  rw [show (i+(s-1-c))/2=(s+i-c)/2 by omega,Int.max_eq_left M]

#print axioms fill_degree


def stubPoint (s t : Int) : Int × Int :=
  if t<s then (0,t) else if t<2*s then (t-s,s-1) else
    if t<3*s then (s-1,3*s-1-t) else (4*s-1-t,0)

def stubDist (s c t : Int) : Int :=
  if t<c then c-t else if t≤c+2*s then t-c else 4*s+c-t

theorem stub_dist_even (s c t : Int) :
    stubDist s c t % 2 = (t-c)%2 := by
  unfold stubDist
  split
  · omega
  · split <;> omega

theorem stub_rank (s c t : Int) (hc : 0≤c ∧ c<s) (ht : 0≤t ∧ t<4*s)
    (H : stubDist s c t%2=1) :
    fillRank s c (stubPoint s t).1 (stubPoint s t).2=stubDist s c t/2 := by
  unfold stubPoint
  split
  · simp only
    rw [boundary_rank_left s c t hc (by omega)]
    unfold stubDist absI
    split
    · rw [if_pos (by omega : t<c)]
      omega
    · rw [if_neg (by omega : ¬ t<c),if_pos (by omega : t≤c+2*s)]
  · split
    · simp only
      have E : stubDist s c t = t-c := by
        unfold stubDist
        rw [if_neg (by omega : ¬ t<c),if_pos (by omega : t≤c+2*s)]
      have F : s+(t-s)-c=t-c := by omega
      rw [E] at H ⊢
      rw [boundary_rank_top s c (t-s) hc (by rwa [F]),F]
    · split
      · simp only
        have J : stubDist s c t = 2*s-absI ((3*s-1-t)-(s-1-c)) := by
          have Z : 3*s-1-t-(s-1-c)=c+2*s-t := by omega
          rw [Z]
          unfold stubDist absI
          rw [if_neg (by omega : ¬ t<c)]
          by_cases Y : t≤c+2*s
          · rw [if_pos Y, if_neg (by omega : ¬ c+2*s-t<0)]
            omega
          · rw [if_neg Y, if_pos (by omega : c+2*s-t<0)]
            omega
        rw [J] at H ⊢
        rw [boundary_rank_right s c (3*s-1-t) hc (by omega)]
        have A : ¬ absI ((3*s-1-t)-(s-1-c))%2=0 := by omega
        rw [if_neg A,Int.sub_zero]
      · simp only
        have E : stubDist s c t=4*s+c-t := by
          unfold stubDist
          rw [if_neg (by omega : ¬ t<c),if_neg (by omega : ¬ t≤c+2*s)]
        have F : 4*s-1-t+c+1=4*s+c-t := by omega
        rw [E] at H ⊢
        rw [boundary_rank_bottom s c (4*s-1-t) hc (by rwa [F]),F]

def slotPlus (c k : Int) : Int := c+2*k+1
def slotMinus (s c k : Int) : Int := if c<2*k+1 then 4*s+c-(2*k+1) else c-(2*k+1)

theorem paired_slots (s c k t : Int) (hc : 0≤c ∧ c<s)
    (hk : 0≤k ∧ k<s) (ht : 0≤t ∧ t<4*s) :
    (stubDist s c t=2*k+1) ↔ (t=slotPlus c k ∨ t=slotMinus s c k) := by
  unfold stubDist slotPlus slotMinus
  split <;> (try split) <;> (try split) <;> omega

theorem paired_slots_distinct (s c k : Int) (hc : 0≤c ∧ c<s) (hk : 0≤k ∧ k<s) :
    (0≤slotPlus c k ∧ slotPlus c k<4*s) ∧
    (0≤slotMinus s c k ∧ slotMinus s c k<4*s) ∧
    slotPlus c k≠slotMinus s c k := by
  unfold slotPlus slotMinus
  split <;> omega

/-- Each rank has precisely one pair of incident selected boundary stubs. -/
theorem fill_pair (s c k t : Int) (hc : 0≤c ∧ c<s)
    (hk : 0≤k ∧ k<s) (ht : 0≤t ∧ t<4*s) :
    (stubDist s c t%2=1 ∧ fillRank s c (stubPoint s t).1 (stubPoint s t).2=k)
      ↔ (t=slotPlus c k ∨ t=slotMinus s c k) := by
  rw [← paired_slots s c k t hc hk ht]
  constructor
  · intro h
    have H := stub_rank s c t hc ht h.1
    omega
  · intro h
    have H : stubDist s c t%2=1 := by omega
    exact ⟨H,by rw [stub_rank s c t hc ht H,h]; omega⟩

#print axioms fill_pair

end Toeplitz
