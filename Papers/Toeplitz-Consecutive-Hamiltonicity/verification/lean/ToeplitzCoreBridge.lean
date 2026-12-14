import ToeplitzPorts

namespace Toeplitz
open ToeplitzAudit
namespace Signed

def localStep (d : Dir) (P : Int × Int) : Int × Int :=
  match d with
  | .e => (P.1+1,P.2)
  | .w => (P.1-1,P.2)
  | .n => (P.1,P.2+1)
  | .s => (P.1,P.2-1)

def rotBack (s : Int) (P : Int × Int) : Int × Int := (s-1-P.2,P.1)
def rotForward (s : Int) (P : Int × Int) : Int × Int := (P.2,s-1-P.1)
def dirBack : Dir → Dir
  | .e => .n | .w => .s | .n => .w | .s => .e

def slotBack (s t : Int) := if t<s then t+3*s else t-s
def slotForward (s t : Int) := if t<3*s then t+s else t-3*s

theorem slot_rot (s t : Int) (H : 0≤t ∧ t<4*s) :
    stubPoint s (slotBack s t)=rotBack s (stubPoint s t) := by
  unfold slotBack
  by_cases A : t<s
  · rw [if_pos A]
    simp only [stubPoint, if_pos A, if_neg (by omega : ¬ t+3*s<s),
      if_neg (by omega : ¬ t+3*s<2*s),if_neg (by omega : ¬ t+3*s<3*s),
      rotBack,Prod.mk.injEq,and_true,true_and]
    omega
  · rw [if_neg A]
    by_cases B : t<2*s
    · simp only [stubPoint,if_neg A,if_pos B,if_pos (by omega : t-s<s),
        rotBack,Prod.mk.injEq,and_true,true_and]
      omega
    · by_cases C : t<3*s
      · simp only [stubPoint,if_neg A,if_neg B,if_pos C,if_neg (by omega : ¬t-s<s),
          if_pos (by omega : t-s<2*s),rotBack,Prod.mk.injEq,and_true,true_and]
        omega
      · simp only [stubPoint,if_neg A,if_neg B,if_neg C,if_neg (by omega : ¬t-s<s),
          if_neg (by omega : ¬ t-s<2*s),if_pos (by omega : t-s<3*s),rotBack,Prod.mk.injEq,and_true,true_and]
        omega

theorem slot_dir_rot (s t : Int) (H : 0≤t ∧ t<4*s) :
    stubDirection s (slotBack s t)=dirBack (stubDirection s t) := by
  by_cases A : t<s
  · simp [slotBack,A,stubDirection,dirBack,show ¬t+3*s<s by omega,
      show ¬t+3*s<2*s by omega,show ¬t+3*s<3*s by omega]
  · by_cases B : t<2*s
    · simp [slotBack,A,B,stubDirection,dirBack,show t-s<s by omega]
    · by_cases C : t<3*s
      · simp [slotBack,A,B,C,stubDirection,dirBack,show ¬t-s<s by omega,
          show t-s<2*s by omega]
      · simp [slotBack,A,B,C,stubDirection,dirBack,show ¬t-s<s by omega,
          show ¬t-s<2*s by omega,show t-s<3*s by omega]

theorem rot_step (s : Int) (d : Dir) (P : Int × Int) :
    rotBack s (localStep d P)=localStep (dirBack d) (rotBack s P) := by
  rcases P
  cases d <;> simp only [rotBack,localStep,dirBack,Prod.mk.injEq,true_and,and_true] <;> omega

theorem rot_square (s : Int) (P : Int × Int) :
    Square s (rotBack s P).1 (rotBack s P).2 ↔ Square s P.1 P.2 := by
  unfold Square rotBack
  simp only
  omega

def fillAxis (K : Signed) := (2*K.U-K.c+2+K.stubPhase)%(2*K.s)
def fillingC (K : Signed) := if K.fillAxis<K.s then K.fillAxis else K.fillAxis-K.s

def norm (K : Signed) (P : Int × Int) :=
  if K.fillAxis<K.s then P else rotBack K.s P
def unnorm (K : Signed) (P : Int × Int) :=
  if K.fillAxis<K.s then P else rotForward K.s P
def normDir (K : Signed) (d : Dir) := if K.fillAxis<K.s then d else dirBack d
def normSlot (K : Signed) (t : Int) := if K.fillAxis<K.s then t else slotBack K.s t
def unnormSlot (K : Signed) (t : Int) := if K.fillAxis<K.s then t else slotForward K.s t
def localRank (K : Signed) (P : Int × Int) :=
  fillRank K.s K.fillingC (K.norm P).1 (K.norm P).2

theorem axis_bounds (K : Signed) : 0≤K.fillAxis ∧ K.fillAxis<2*K.s := by
  have hs := K.s_pos
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem fillingC_bounds (K : Signed) : 0≤K.fillingC ∧ K.fillingC<K.s := by
  have H := K.axis_bounds
  unfold fillingC
  split <;> omega

theorem axis_phase (K : Signed) : (K.fillAxis-K.stubPhase)%2=1 := by
  have odd := K.port_interval.2.2
  unfold fillAxis
  rw [Int.sub_emod, Int.emod_emod_of_dvd _ (show (2:Int) ∣ 2*K.s from ⟨K.s,rfl⟩)]
  omega

theorem normSq (K : Signed) (P : Int × Int) :
    Square K.s (K.norm P).1 (K.norm P).2 ↔ Square K.s P.1 P.2 := by
  unfold norm
  split
  · rfl
  · exact rot_square K.s P

theorem normInv (K : Signed) (P : Int × Int) : K.unnorm (K.norm P)=P := by
  rcases P
  unfold norm unnorm
  split
  · simp_all
  · simp only [if_neg (show ¬ K.fillAxis<K.s by assumption),rotBack,rotForward,
      Prod.mk.injEq, and_true,true_and]
    omega

theorem unnormInv (K : Signed) (P : Int × Int) : K.norm (K.unnorm P)=P := by
  rcases P
  unfold norm unnorm
  split
  · simp_all
  · simp only [if_neg (show ¬ K.fillAxis<K.s by assumption),rotBack,rotForward,
      Prod.mk.injEq, and_true,true_and]
    omega

theorem normStep (K : Signed) (P : Int × Int) (d : Dir) :
    K.norm (localStep d P)=localStep (K.normDir d) (K.norm P) := by
  unfold norm normDir
  split
  · simp_all
  · exact rot_step K.s d P

theorem normSlot_bounds (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s) :
    0≤K.normSlot t ∧ K.normSlot t<4*K.s := by
  unfold normSlot slotBack
  split <;> (try split) <;> omega

theorem unnormSlot_bounds (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s) :
    0≤K.unnormSlot t ∧ K.unnormSlot t<4*K.s := by
  unfold unnormSlot slotForward
  split <;> (try split) <;> omega

theorem normSlotInv (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s) :
    K.normSlot (K.unnormSlot t)=t := by
  unfold normSlot unnormSlot slotBack slotForward
  by_cases J : K.fillAxis<K.s
  · simp [J]
  · simp only [if_neg J]
    split <;> split <;> omega

theorem normSlot_rot (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s) :
    stubPoint K.s (K.normSlot t)=K.norm (stubPoint K.s t) ∧
    stubDirection K.s (K.normSlot t)=K.normDir (stubDirection K.s t) := by
  unfold normSlot norm normDir
  by_cases J : K.fillAxis<K.s
  · simp [J]
  · simpa only [if_neg J] using ⟨slot_rot K.s t H,slot_dir_rot K.s t H⟩

theorem normSlot_phase (K : Signed) (t : Int) :
    stubDist K.s K.fillingC (K.normSlot t)%2=1 ↔ (K.h+t)%2=K.p := by
  rw [stub_dist_even]
  have P := K.axis_phase
  have hp := K.phase
  have Eq : K.stubPhase=(K.h-K.p)%2 := rfl
  unfold normSlot fillingC
  by_cases J : K.fillAxis<K.s
  · simp only [if_pos J]
    omega
  · simp only [if_neg J,slotBack]
    split <;> omega

theorem mod_small_signed (m x : Int) (_h : 0<m) (hx : -m≤x ∧ x<m) :
    x%m = if x<0 then x+m else x := by
  split
  · have E := Int.add_mul_emod_self_left x m 1
    rw [Int.mul_one] at E
    rw [← E,Int.emod_eq_of_lt (by omega) (by omega)]
  · exact Int.emod_eq_of_lt (by omega) hx.2

theorem stub_dist_reflect (s c t : Int) (hc : 0≤c ∧ c<s) (ht : 0≤t ∧ t<4*s) :
    stubDist s c (refl (2*c) (4*s) t)=stubDist s c t := by
  unfold refl
  rw [mod_small_signed _ _ (by omega) (by omega)]
  unfold stubDist
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem normSlot_mod (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s) :
    K.normSlot t=(t-(if K.fillAxis<K.s then 0 else K.s))%(4*K.s) := by
  unfold normSlot
  by_cases J : K.fillAxis<K.s
  · rw [if_pos J,if_pos J,Int.sub_zero,Int.emod_eq_of_lt H.1 H.2]
  · rw [if_neg J,if_neg J,mod_small_signed _ _ (by omega) (by
      have h := K.s_pos; omega)]
    unfold slotBack
    split <;> split <;> omega

def innerReflection (K : Signed) (i : Int) := refl (2*K.U-K.c+2) (2*K.s) i

theorem inner_full_reflect (K : Signed) (i : Int) (_hi : 0≤i ∧ i<2*K.s) :
    K.fullSlot (K.innerReflection i)=refl (2*K.fillAxis) (4*K.s) (K.fullSlot i) := by
  let z := 2*K.U-K.c+2
  let t := z+K.stubPhase
  have H : (4*K.s) = 2*(2*K.s) := by omega
  have hs := K.s_pos
  change 2*((z-i)%(2*K.s))+K.stubPhase = (2*(t%(2*K.s))-(2*i+K.stubPhase))%(4*K.s)
  have F : 2*(t%(2*K.s))=(2*t)%(4*K.s) := by
    rw [H,Int.mul_emod_mul_of_pos _ _ (by decide : 0<(2:Int))]
  rw [F,Int.emod_sub_emod]
  have Q : 2*t-(2*i+K.stubPhase)=2*(z-i)+K.stubPhase := by unfold t; omega
  rw [Q]
  have R : 2*((z-i)%(2*K.s))=(2*(z-i))%(4*K.s) := by
    rw [H,Int.mul_emod_mul_of_pos _ _ (by decide : 0<(2:Int))]
  have BR : 0≤K.innerReflection i ∧ K.innerReflection i<2*K.s :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have G := (K.fullSlot_bounds _ BR).1
  have G' : 0≤2*((z-i)%(2*K.s))+K.stubPhase ∧
      2*((z-i)%(2*K.s))+K.stubPhase<4*K.s := G
  rw [← Int.emod_add_emod,← R,Int.emod_eq_of_lt G'.1 G'.2]

theorem norm_reflection (K : Signed) (i : Int) (hi : 0≤i ∧ i<2*K.s) :
    K.normSlot (K.fullSlot (K.innerReflection i)) =
      refl (2*K.fillingC) (4*K.s) (K.normSlot (K.fullSlot i)) := by
  have hs := K.s_pos
  have H : 0≤K.innerReflection i ∧ K.innerReflection i<2*K.s :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  rw [K.normSlot_mod _ (K.fullSlot_bounds _ H).1,K.normSlot_mod _ (K.fullSlot_bounds _ hi).1,
    K.inner_full_reflect i hi]
  unfold fillingC refl
  split
  · rename_i J
    simp only [if_pos J,Int.sub_zero,Int.emod_emod,Int.sub_emod_emod]
  · rename_i J
    simp only [if_neg J,Int.emod_sub_emod,Int.sub_emod_emod]
    congr 1
    omega

theorem norm_stub_rank (K : Signed) (i : Int) (hi : 0≤i ∧ i<2*K.s) :
    K.localRank (K.toLocal (K.terminal i)) =
      stubDist K.s K.fillingC (K.normSlot (K.fullSlot i))/2 := by
  have H := K.fullSlot_bounds i hi
  have Hr := (K.normSlot_rot _ H.1).1
  have HP := (K.normSlot_phase _).2 H.2
  unfold localRank terminal stub
  rw [global_inv,← Hr]
  exact stub_rank K.s K.fillingC _ K.fillingC_bounds (K.normSlot_bounds _ H.1) HP

theorem inner_same_rank (K : Signed) (i : Int) (hi : 0≤i ∧ i<2*K.s) :
    K.localRank (K.toLocal (K.terminal i)) =
      K.localRank (K.toLocal (K.terminal (K.innerReflection i))) := by
  have hs := K.s_pos
  have H : 0≤K.innerReflection i ∧ K.innerReflection i<2*K.s :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  rw [K.norm_stub_rank i hi,K.norm_stub_rank _ H,K.norm_reflection i hi,
    stub_dist_reflect K.s K.fillingC _ K.fillingC_bounds
      (K.normSlot_bounds _ (K.fullSlot_bounds _ hi).1)]

theorem core_rank_terminal (K : Signed) (P : Point) (HP : K.core P) :
    ∃ i, (0≤i ∧ i<2*K.s) ∧ K.localRank (K.toLocal P) =
      K.localRank (K.toLocal (K.terminal i)) := by
  let k := K.localRank (K.toLocal P)
  have S := (K.normSq (K.toLocal P)).2 ((K.core_iff_square P).1 HP)
  have H := fill_rank_bounds K.s K.fillingC _ _ K.fillingC_bounds ⟨S.1,S.2.1⟩ ⟨S.2.2.1,S.2.2.2⟩
  have KB : 0≤k ∧ k<K.s := H
  let u := slotPlus K.fillingC k
  have U := (paired_slots_distinct K.s K.fillingC k K.fillingC_bounds KB).1
  have U' : stubDist K.s K.fillingC u=2*k+1 :=
    (paired_slots K.s K.fillingC k u K.fillingC_bounds KB U).2 (Or.inl rfl)
  let t := K.unnormSlot u
  have TB := K.unnormSlot_bounds u U
  have UT := K.normSlotInv u U
  have sel : (K.h+t)%2=K.p := (K.normSlot_phase t).1 (by
    change stubDist K.s K.fillingC (K.normSlot (K.unnormSlot u))%2=1
    rw [UT,U']
    omega)
  obtain ⟨i,hi,T⟩ := K.selected_stub_to_term t TB sel
  refine ⟨i,hi,?_⟩
  rw [K.norm_stub_rank i hi,T]
  change k=stubDist K.s K.fillingC (K.normSlot (K.unnormSlot u))/2
  rw [UT,U']
  omega

#print axioms core_rank_terminal
#print axioms inner_same_rank

end Signed
end Toeplitz
