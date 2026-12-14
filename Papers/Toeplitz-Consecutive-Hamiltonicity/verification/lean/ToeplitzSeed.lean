import ToeplitzCoreBridge
import ToeplitzAssemble

namespace Toeplitz
open ToeplitzAudit
namespace Signed

def fullDir (K : Signed) (P : Point) (d : Dir) : Prop :=
  K.extDir P d ∨ (K.core P ∧ K.core (K.move d P) ∧
    K.localRank (K.toLocal P)=K.localRank (K.toLocal (K.move d P)))

def F (K : Signed) (P Q : Point) : Prop :=
  K.valid P ∧ ∃ d, K.fullDir P d ∧ K.move d P=Q

theorem full_valid (K : Signed) (P : Point) (d : Dir)
    (HP : K.valid P) (H : K.fullDir P d) :
    K.valid (K.move d P) ∧ K.fullDir (K.move d P) (opposite d) := by
  rcases H with H|⟨A,B,E⟩
  · have D := K.ext_valid_reciprocal P d HP H
    exact ⟨D.1,Or.inl D.2⟩
  · refine ⟨K.core_valid _ B,Or.inr ⟨B,?_⟩⟩
    rw [K.move_inverse d P HP]
    exact ⟨A,E.symm⟩

theorem F.symm {K : Signed} {P Q : Point} (H : K.F P Q) : K.F Q P := by
  obtain ⟨hp,d,hd,rfl⟩ := H
  have V := K.full_valid P d hp hd
  exact ⟨V.1,opposite d,V.2,K.move_inverse d P hp⟩

inductive FR (K : Signed) : Point → Point → Prop
  | id (P) : FR K P P
  | step {P Q} : K.F P Q → FR K P Q
  | trans {P Q T} : FR K P Q → FR K Q T → FR K P T

theorem FR.symm {K : Signed} {P Q : Point} (H : K.FR P Q) : K.FR Q P := by
  induction H with
  | id p => exact FR.id p
  | step h => exact FR.step h.symm
  | trans _ _ U V => exact V.trans U

theorem FR_of_ER {K : Signed} {P Q : Point} (H : K.ER P Q) : K.FR P Q := by
  induction H with
  | id p => exact FR.id p
  | step h =>
    obtain ⟨V,d,T,E⟩ := h
    exact FR.step ⟨V,d,Or.inl T,E⟩
  | trans _ _ U V => exact U.trans V

theorem core_local_move (K : Signed) (P : Point) (d : Dir) (HP : K.core P) :
    let q := localStep d (K.toLocal P)
    (K.core (K.move d P) ↔ Square K.s q.1 q.2) ∧
    (Square K.s q.1 q.2 → K.move d P=K.fromLocal q) := by
  have HH : K.h=K.W-K.s := rfl
  have H := K.box_bounds.1
  have hs := K.s_pos
  rcases P
  cases d <;> simp only [move,core,localStep,toLocal,fromLocal,Square] at *
  · split <;> simp only [Point.mk.injEq,true_and,and_true] <;> omega
  · rw [if_neg (by omega)]
    simp only [Point.mk.injEq,true_and,and_true]
    omega
  · simp only [Point.mk.injEq,true_and,and_true]
    omega
  · simp only [Point.mk.injEq,true_and,and_true]
    omega

theorem ext_core_leaves (K : Signed) (P : Point) (d : Dir) (HP : K.core P)
    (H : K.extDir P d) : ¬ K.core (K.move d P) := by
  have H' := (K.core_rule _ _ HP).1 H
  have L := (K.core_local_move P d HP).1
  have HH : K.h=K.W-K.s := rfl
  rw [L]
  cases d <;> simp only [core,localStep,toLocal,Square] at * <;> omega

theorem sq_step_cases (_s : Int) (P Q : Int × Int) (h : Near P Q) :
    ∃ d, localStep d P=Q := by
  rcases P with ⟨x,y⟩
  rcases Q with ⟨u,v⟩
  simp only [Near] at h
  rcases h with ⟨A,B|B⟩|⟨A,B|B⟩
  · exact ⟨.n,Prod.ext A B⟩
  · exact ⟨.s,Prod.ext A (by simp only [localStep]; omega)⟩
  · exact ⟨.e,Prod.ext B A⟩
  · exact ⟨.w,Prod.ext (by simp only [localStep]; omega) A⟩

theorem norm_step_exists (K : Signed) (P Q : Int × Int) (H : Near (K.norm P) (K.norm Q)) :
    ∃ d, localStep d P=Q := by
  have N : Near P Q := by
    unfold norm at H
    by_cases J : K.fillAxis<K.s
    · simpa [J] using H
    · simp only [if_neg J,rotBack,Near] at H
      simp only [Near]
      omega
  exact sq_step_cases K.s _ _ N

theorem rank_reach_lift (K : Signed) (k : Int) {P Q : Int × Int}
    (H : FillReach K.s K.fillingC k P Q) : K.FR (K.fromLocal (K.unnorm P)) (K.fromLocal (K.unnorm Q)) := by
  induction H with
  | refl H => exact FR.id _
  | @edge p q Pe Qe He =>
    let X := K.fromLocal (K.unnorm p)
    let Y := K.fromLocal (K.unnorm q)
    have Pr : InRank K.s K.fillingC k (K.norm (K.toLocal X)) := by
      simpa only [X,global_inv,unnormInv] using Pe
    have Qr : InRank K.s K.fillingC k (K.norm (K.toLocal Y)) := by
      simpa only [Y,global_inv,unnormInv] using Qe
    have Xc := (K.core_iff_square X).2 ((K.normSq (K.toLocal X)).1 Pr.1)
    have Yc := (K.core_iff_square Y).2 ((K.normSq (K.toLocal Y)).1 Qr.1)
    have N : Near (K.norm (K.toLocal X)) (K.norm (K.toLocal Y)) := by
      simpa only [X,Y,global_inv,unnormInv] using He
    obtain ⟨d,E⟩ := K.norm_step_exists (K.toLocal X) (K.toLocal Y) N
    have A := (K.core_local_move X d Xc).2
    have Ey : K.move d X=Y := by
      rw [E] at A
      rw [A ((K.core_iff_square Y).1 Yc),local_inv]
    exact FR.step ⟨K.core_valid X Xc,d,Or.inr ⟨Xc,Ey ▸ Yc,
      by rw [Ey]; exact Pr.2.trans Qr.2.symm⟩,Ey⟩
  | trans _ _ U V => exact U.trans V

theorem inside_join (K : Signed) (P Q : Point) (HP : K.core P) (HQ : K.core Q)
    (E : K.localRank (K.toLocal P)=K.localRank (K.toLocal Q)) : K.FR P Q := by
  let A := K.norm (K.toLocal P)
  let B := K.norm (K.toLocal Q)
  let k := K.localRank (K.toLocal P)
  have AS := (K.normSq (K.toLocal P)).2 ((K.core_iff_square P).1 HP)
  have BS := (K.normSq (K.toLocal Q)).2 ((K.core_iff_square Q).1 HQ)
  have AP : InRank K.s K.fillingC k A := ⟨AS,rfl⟩
  have BP : InRank K.s K.fillingC k B := ⟨BS,E.symm⟩
  have KB : 0≤k ∧ k<K.s :=
    fill_rank_bounds K.s K.fillingC _ _ K.fillingC_bounds ⟨AS.1,AS.2.1⟩ ⟨AS.2.2.1,AS.2.2.2⟩
  have K' := rank_connected K.s K.fillingC k K.fillingC_bounds KB A.1 A.2 B.1 B.2 AP BP
  have H : FillReach K.s K.fillingC k A B := by simpa only [Prod.eta] using K'
  have J := K.rank_reach_lift k H
  simpa only [A,B,normInv,local_inv] using J

theorem whole_connected (K : Signed) (P Q : Point) (HP : K.valid P) (HQ : K.valid Q) :
    K.FR P Q := by
  have hs := K.s_pos
  let z := 2*K.U-K.c
  have odd : z%2=1 := by have H := K.port_interval.2.2; unfold z; omega
  have term (R : Point) (HR : K.valid R) :
      ∃ i, (0≤i ∧ i<2*K.s) ∧ K.FR R (K.terminal i) := by
    by_cases H : K.core R
    · obtain ⟨i,B,M⟩ := K.core_rank_terminal R H
      exact ⟨i,B,K.inside_join R _ H (K.terminal_core i B) M⟩
    · obtain ⟨i,B,M⟩ := K.exterior_to_terminal R HR H
      exact ⟨i,B,FR_of_ER M⟩
  have reach (i : Int) (H : Reach z (2*K.s) i) :
      (0≤i ∧ i<2*K.s) ∧ K.FR (K.terminal 0) (K.terminal i) := by
    induction H with
    | zero => exact ⟨by omega,FR.id _⟩
    | @first i _ IH =>
      exact ⟨⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩,
        IH.2.trans (FR_of_ER (K.exterior_reflection_path i IH.1))⟩
    | @second i _ IH =>
      have Bound : 0≤refl (z+2) (2*K.s) i ∧ refl (z+2) (2*K.s) i<2*K.s :=
        ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
      exact ⟨Bound,IH.2.trans (K.inside_join _ _ (K.terminal_core _ IH.1)
        (K.terminal_core _ Bound) (K.inner_same_rank i IH.1))⟩
  obtain ⟨i,Hi,I⟩ := term P HP
  obtain ⟨j,Hj,J⟩ := term Q HQ
  have L := (reach i (two_reflection_matchings_connected z K.s i odd Hi)).2
  have M := (reach j (two_reflection_matchings_connected z K.s j odd Hj)).2
  exact I.trans (L.symm.trans (M.trans J.symm))

#print axioms whole_connected


def modelActive (s c k : Int) (P : Int × Int) (d : Dir) : Prop :=
  match d with
  | .e => activeR s c k P.1 P.2
  | .w => activeL s c k P.1 P.2
  | .n => activeT s c k P.1 P.2
  | .s => activeB s c k P.1 P.2

theorem model_inside (s c k : Int) (P : Int × Int) (d : Dir)
    (_H : Square s P.1 P.2) (Hn : Square s (localStep d P).1 (localStep d P).2) :
    modelActive s c k P d ↔ fillRank s c (localStep d P).1 (localStep d P).2=k := by
  cases d <;> simp only [localStep,Square] at Hn _H
  · simp only [modelActive,localStep,activeR,if_neg (by omega : P.1≠s-1)]
  · simp only [modelActive,localStep,activeL,if_neg (by omega : P.1≠0)]
  · simp only [modelActive,localStep,activeT,if_neg (by omega : P.2≠s-1)]
  · simp only [modelActive,localStep,activeB,if_neg (by omega : P.2≠0)]

theorem boundary_slot_exists (s : Int) (P : Int × Int) (d : Dir)
    (H : Square s P.1 P.2) (N : ¬ Square s (localStep d P).1 (localStep d P).2) :
    ∃ t, (0≤t ∧ t<4*s) ∧ stubPoint s t=P ∧ stubDirection s t=d := by
  rcases P with ⟨i,j⟩
  cases d <;> simp only [Square,localStep] at H N
  · have E : i=s-1 := by omega
    let t := 3*s-1-j
    have l : ¬t<s := by unfold t; omega
    have m : ¬t<2*s := by unfold t; omega
    have u : t<3*s := by unfold t; omega
    exact ⟨t,by unfold t; omega,
      by simp only [stubPoint,if_neg l,if_neg m,if_pos u,Prod.mk.injEq,t]; omega,
      by simp only [stubDirection,if_neg l,if_neg m,if_pos u]⟩
  · have E : i=0 := by omega
    exact ⟨j,by omega,by simp [stubPoint,show j<s by omega,E],
      by simp [stubDirection,show j<s by omega]⟩
  · have E : j=s-1 := by omega
    let t := s+i
    have l : ¬t<s := by unfold t; omega
    have m : t<2*s := by unfold t; omega
    exact ⟨t,by unfold t; omega,
      by simp only [stubPoint,if_neg l,if_pos m,Prod.mk.injEq,t]; omega,
      by simp only [stubDirection,if_neg l,if_pos m]⟩
  · have E : j=0 := by omega
    let t := 4*s-1-i
    have l : ¬t<s := by unfold t; omega
    have m : ¬t<2*s := by unfold t; omega
    have u : ¬t<3*s := by unfold t; omega
    exact ⟨t,by unfold t; omega,
      by simp only [stubPoint,if_neg l,if_neg m,if_neg u,Prod.mk.injEq,t]; omega,
      by simp only [stubDirection,if_neg l,if_neg m,if_neg u]⟩

theorem model_stub (s c k t : Int) (hc : 0≤c ∧ c<s) (ht : 0≤t ∧ t<4*s) :
    modelActive s c k (stubPoint s t) (stubDirection s t) ↔ stubDist s c t%2=1 := by
  by_cases H : t<s
  · simp only [stubPoint,stubDirection,if_pos H,modelActive,activeL,↓reduceIte]
    unfold stubDist absI
    by_cases E : t<c
    · simp only [if_pos E,if_pos (by omega : t-c<0)]; omega
    · simp only [if_neg E,if_neg (by omega : ¬t-c<0),if_pos (by omega : t≤c+2*s)]
  · by_cases J : t<2*s
    · simp only [stubPoint,stubDirection,if_neg H,if_pos J,modelActive,activeT,↓reduceIte]
      unfold stubDist
      rw [if_neg (by omega : ¬t<c),if_pos (by omega : t≤c+2*s)]
      omega
    · by_cases G : t<3*s
      · simp only [stubPoint,stubDirection,if_neg H,if_neg J,if_pos G,modelActive,activeR,↓reduceIte]
        unfold stubDist absI
        rw [if_neg (by omega : ¬t<c)]
        by_cases D : t≤c+2*s
        · simp only [if_pos D,if_neg (by omega : ¬3*s-1-t-(s-1-c)<0)]
          omega
        · simp only [if_neg D,if_pos (by omega : 3*s-1-t-(s-1-c)<0)]
          omega
      · simp only [stubPoint,stubDirection,if_neg H,if_neg J,if_neg G,modelActive,activeB,↓reduceIte]
        unfold stubDist
        rw [if_neg (by omega : ¬t<c),if_neg (by omega : ¬t≤c+2*s)]
        omega

theorem core_model (K : Signed) (P : Point) (d : Dir) (HP : K.core P) :
    K.fullDir P d ↔ modelActive K.s K.fillingC (K.localRank (K.toLocal P))
      (K.norm (K.toLocal P)) (K.normDir d) := by
  let p := K.toLocal P
  let q := localStep d p
  have S := (K.core_iff_square P).1 HP
  by_cases N : Square K.s q.1 q.2
  · have H := (K.core_local_move P d HP).1.2 N
    have V := (K.core_local_move P d HP).2 N
    have D : ¬ K.extDir P d := fun W => K.ext_core_leaves P d HP W H
    have S' := (K.normSq p).2 S
    have N' := (K.normSq q).2 N
    have W := K.normStep p d
    change K.norm q = _ at W
    have N'' : Square K.s (localStep (K.normDir d) (K.norm p)).1
        (localStep (K.normDir d) (K.norm p)).2 := by rw [← W]; exact N'
    rw [model_inside _ _ _ _ _ S' N'',← W]
    unfold fullDir
    rw [or_iff_right D, and_iff_right HP,and_iff_right H,V,global_inv]
    exact eq_comm
  · have H : ¬ K.core (K.move d P) := fun G => N ((K.core_local_move P d HP).1.1 G)
    obtain ⟨t,T,TP,TD⟩ := boundary_slot_exists K.s p d S N
    have E : K.stub t=P := by
      unfold stub
      rw [TP]
      exact K.local_inv P
    have Z := (K.normSlot_rot t T)
    rw [TP,TD] at Z
    rw [← Z.1,← Z.2,model_stub _ _ _ _ K.fillingC_bounds (K.normSlot_bounds _ T),
      K.normSlot_phase t]
    unfold fullDir
    simp only [H,false_and,and_false,or_false]
    rw [← E,← TD]
    exact K.ext_stub_select t T

noncomputable def degreeN (K : Signed) (P : Point) : Nat :=
  indicator (K.fullDir P .w)+indicator (K.fullDir P .e)+
  indicator (K.fullDir P .s)+indicator (K.fullDir P .n)

theorem core_degree (K : Signed) (P : Point) (HP : K.core P) : K.degreeN P=2 := by
  let p := K.toLocal P
  let q := K.norm p
  let k := K.localRank p
  have H := (K.normSq p).2 ((K.core_iff_square P).1 HP)
  have KB : 0≤k ∧ k<K.s :=
    fill_rank_bounds K.s K.fillingC q.1 q.2 K.fillingC_bounds ⟨H.1,H.2.1⟩ ⟨H.2.2.1,H.2.2.2⟩
  have d := fill_degree K.s K.fillingC k q.1 q.2 K.fillingC_bounds KB ⟨H,rfl⟩
  unfold degreeN
  rw [propext (K.core_model P .w HP),propext (K.core_model P .e HP),
    propext (K.core_model P .s HP),propext (K.core_model P .n HP)]
  unfold normDir
  by_cases J : K.fillAxis<K.s
  · simpa only [if_pos J,modelActive] using d
  · simp only [if_neg J,dirBack,modelActive]
    dsimp only [k,q,p] at d
    omega

theorem noncore_degree (K : Signed) (P : Point) (HP : K.valid P) (C : ¬ K.core P) :
    K.degreeN P=2 := by
  have F (d : Dir) : K.fullDir P d ↔ K.extDir P d := by
    unfold fullDir
    simp [C]
  unfold degreeN
  rw [propext (F .w),propext (F .e),propext (F .s),propext (F .n)]
  rcases K.region_partition P HP with A|A|A|A|A
  · exact False.elim (C A)
  · rw [propext (K.band_rule P .w A),propext (K.band_rule P .e A),
      propext (K.band_rule P .s A),propext (K.band_rule P .n A)]
    classical
    by_cases H : level P%2=K.p <;> simp [indicator,H]
  · rw [propext (K.lower_rule P .w A),propext (K.lower_rule P .e A),
      propext (K.lower_rule P .s A),propext (K.lower_rule P .n A)]
    classical
    by_cases H : level P%2=K.p <;> simp [indicator,H]
  · rw [propext (K.upper_rule P .w A),propext (K.upper_rule P .e A),
      propext (K.upper_rule P .s A),propext (K.upper_rule P .n A)]
    classical
    by_cases H : level P%2=K.p <;> simp [indicator,H]
  · rw [propext (K.right_rule P .w A),propext (K.right_rule P .e A),
      propext (K.right_rule P .s A),propext (K.right_rule P .n A)]
    classical
    by_cases H : level P%2=K.p <;> simp [indicator,H]

theorem two_dirs (A : Dir → Prop) (D : indicator (A .w)+indicator (A .e)+
    indicator (A .s)+indicator (A .n)=2) :
    ∃ x y, x≠y ∧ ∀ z, A z ↔ z=x ∨ z=y := by
  classical
  by_cases e : A .e <;> by_cases w : A .w <;> by_cases n : A .n <;>
    by_cases s : A .s <;> simp [indicator,e,w,n,s] at D
  all_goals
    first
    | (refine ⟨.e,.w,by decide,?_⟩; intro z; cases z <;> simp [e,w,n,s] <;> assumption)
    | (refine ⟨.e,.n,by decide,?_⟩; intro z; cases z <;> simp [e,w,n,s] <;> assumption)
    | (refine ⟨.e,.s,by decide,?_⟩; intro z; cases z <;> simp [e,w,n,s] <;> assumption)
    | (refine ⟨.w,.n,by decide,?_⟩; intro z; cases z <;> simp [e,w,n,s] <;> assumption)
    | (refine ⟨.w,.s,by decide,?_⟩; intro z; cases z <;> simp [e,w,n,s] <;> assumption)
    | (refine ⟨.n,.s,by decide,?_⟩; intro z; cases z <;> simp [e,w,n,s] <;> assumption)

#print axioms core_degree


def flag (K : Signed) : Bool := decide (K.p=1)
def lab (K : Signed) (P : Point) : Int := label K.a K.flag P
def size (K : Signed) : Int := height K.a K.s K.flag

theorem label_eq_length_e (K : Signed) (P : Point) :
    K.lab (K.move .e P)=K.lab P+K.ell := by
  have H : K.move .e P=east K.a K.flag P := by
    rcases K with ⟨a,s,p,ha,hs,hp,hf⟩
    rcases hp with rfl|rfl <;> simp [flag,move,east,W,ell,width,stride]
  rw [H]
  have E := label_east K.a K.flag P
  change K.lab (east K.a K.flag P) = K.lab P+stride K.a K.flag at E
  have J : stride K.a K.flag=K.ell := by
    rcases K with ⟨a,s,p,ha,hs,hp,hf⟩
    rcases hp with rfl|rfl <;> simp [stride,flag,ell]
  rwa [J] at E

theorem label_eq_length_n (K : Signed) (P : Point) :
    K.lab (K.move .n P)=K.lab P+K.W := by
  have E := label_north K.a K.flag P
  change K.lab (K.move .n P)=K.lab P+width K.a K.flag at E
  have J : width K.a K.flag=K.W := by
    rcases K with ⟨a,s,p,ha,hs,hp,hf⟩
    rcases hp with rfl|rfl <;> simp [width,flag,W]
  rwa [J] at E

theorem label_delta (K : Signed) (P : Point) (d : Dir) (H : K.valid P) :
    K.lab (K.move d P)=K.lab P+(match d with
      | .e => K.ell | .w => -K.ell | .n => K.W | .s => -K.W) := by
  cases d
  · exact K.label_eq_length_e P
  · have I := K.move_inverse .w P H
    change K.move .e (K.move .w P)=P at I
    have E := K.label_eq_length_e (K.move .w P)
    rw [I] at E
    change K.lab (K.move .w P)=K.lab P+(-K.ell)
    omega
  · exact K.label_eq_length_n P
  · have I := K.move_inverse .s P H
    change K.move .n (K.move .s P)=P at I
    have E := K.label_eq_length_n (K.move .s P)
    rw [I] at E
    change K.lab (K.move .s P)=K.lab P+(-K.W)
    omega

theorem move_injective (K : Signed) (P : Point) (d other : Dir) (H : K.valid P)
    (E : K.move d P=K.move other P) : d=other := by
  have D := K.label_delta P d H
  have F := K.label_delta P other H
  have X := K.phase
  have a := K.a_pos
  have el : K.ell=K.a+K.p := rfl
  have w : K.W=K.a+1-K.p := rfl
  have J := congrArg K.lab E
  cases d <;> cases other <;> simp only at * <;> (first | rfl | omega)

theorem move_diff (K : Signed) (P : Point) (d : Dir) (H : K.valid P) :
    K.move d P≠P := by
  intro E
  have D := K.label_delta P d H
  have X := K.phase
  have a := K.a_pos
  have el : K.ell=K.a+K.p := rfl
  have w : K.W=K.a+1-K.p := rfl
  rw [E] at D
  cases d <;> simp only at D <;> omega

def decodeN (K : Signed) (x : Nat) : Point := decode K.a K.flag (x : Int)
def encodeN (K : Signed) (P : Point) : Nat := (K.lab P).toNat

theorem good_label (K : Signed) (P : Point) (H : K.valid P) :
    0≤K.lab P ∧ K.lab P<K.size :=
  ((K.valid_iff_domain P).1 H).2.2

theorem good_encode (K : Signed) (P : Point) (H : K.valid P) :
    K.encodeN P<K.size.toNat := by
  have J := K.good_label P H
  unfold encodeN
  omega

theorem good_decode (K : Signed) (x : Nat) (H : x<K.size.toNat) : K.valid (K.decodeN x) := by
  apply (K.valid_iff_domain _).2
  have A := K.a_pos
  exact decode_in_domain K.a K.s (x : Int) K.flag (by omega) (by omega) (by
    change (x:Int)<K.size
    omega)

theorem encode_decode (K : Signed) (x : Nat) : K.encodeN (K.decodeN x)=x := by
  simp only [encodeN,decodeN,lab,label_decode,Int.toNat_ofNat]

theorem decode_encode (K : Signed) (P : Point) (H : K.valid P) :
    K.decodeN (K.encodeN P)=P := by
  have H' := K.good_label P H
  have A := K.a_pos
  unfold decodeN encodeN
  rw [Int.toNat_of_nonneg H'.1]
  exact decode_label K.a K.flag P (by omega) ⟨((K.valid_iff_domain P).1 H).1,((K.valid_iff_domain P).1 H).2.1⟩

def relN (K : Signed) (x y : Nat) : Prop :=
  x<K.size.toNat ∧ y<K.size.toNat ∧ K.F (K.decodeN x) (K.decodeN y)

theorem relN_adj (K : Signed) (x y : Nat) (H : K.relN x y) : Adj K.a.toNat x y := by
  obtain ⟨_,_,hx,d,_,E⟩ := H
  have D := K.label_delta (K.decodeN x) d hx
  rw [E] at D
  have lx : K.lab (K.decodeN x)=x := label_decode _ _ _
  have ly : K.lab (K.decodeN y)=y := label_decode _ _ _
  rw [lx,ly] at D
  have X := K.phase
  have a := K.a_pos
  have el : K.ell=K.a+K.p := rfl
  have w : K.W=K.a+1-K.p := rfl
  unfold Adj
  cases d <;> simp only at D <;> omega

theorem relN_noloop (K : Signed) (x : Nat) : ¬ K.relN x x := by
  rintro ⟨_,_,V,d,_,E⟩
  exact K.move_diff _ d V E

theorem relN_symm (K : Signed) (x y : Nat) (H : K.relN x y) : K.relN y x :=
  ⟨H.2.1,H.1,H.2.2.symm⟩

theorem relN_degree (K : Signed) (x : Nat) (H : x<K.size.toNat) :
    ∃ y z, y<K.size.toNat ∧ z<K.size.toNat ∧ y≠z ∧ ∀ w, K.relN x w ↔ w=y ∨ w=z := by
  let p := K.decodeN x
  have V := K.good_decode x H
  have D : K.degreeN p=2 := by
    by_cases Hcore : K.core p
    · exact K.core_degree p Hcore
    · exact K.noncore_degree p V Hcore
  obtain ⟨d,other,ne,DE⟩ := two_dirs (fun dir => K.fullDir p dir) D
  have yd : K.fullDir p d := (DE d).2 (Or.inl rfl)
  have ze : K.fullDir p other := (DE other).2 (Or.inr rfl)
  have Y := (K.full_valid p d V yd).1
  have Z := (K.full_valid p other V ze).1
  let y := K.encodeN (K.move d p)
  let z := K.encodeN (K.move other p)
  have hy : K.decodeN y=K.move d p := K.decode_encode _ Y
  have hz : K.decodeN z=K.move other p := K.decode_encode _ Z
  have yb := K.good_encode _ Y
  have zb := K.good_encode _ Z
  have hyne : y≠z := by
    intro F
    exact ne (K.move_injective p d other V (hy.symm.trans ((congrArg K.decodeN F).trans hz)))
  refine ⟨y,z,yb,zb,hyne,?_⟩
  intro w
  constructor
  · rintro ⟨_,_,_,f,hf,F⟩
    rcases (DE f).1 hf with rfl|rfl
    · have G := (congrArg K.encodeN F).symm
      rw [K.encode_decode w] at G
      exact Or.inl G
    · have G := (congrArg K.encodeN F).symm
      rw [K.encode_decode w] at G
      exact Or.inr G
  · rintro (rfl|rfl)
    · exact ⟨H,yb,V,d,yd,hy.symm⟩
    · exact ⟨H,zb,V,other,ze,hz.symm⟩

theorem lift_FR (K : Signed) {P Q : Point} (H : K.FR P Q) :
    ConnectedBy K.relN (K.encodeN P) (K.encodeN Q) := by
  induction H with
  | id p => exact ConnectedBy.refl _
  | step He =>
    obtain ⟨V,d,A,rfl⟩ := He
    have W := (K.full_valid _ d V A).1
    apply ConnectedBy.edge
    unfold relN
    rw [K.decode_encode _ V,K.decode_encode _ W]
    exact ⟨K.good_encode _ V,K.good_encode _ W,V,d,A,rfl⟩
  | trans _ _ I J => exact ConnectedBy.trans I J

theorem relN_connected (K : Signed) (x y : Nat) (hx : x<K.size.toNat) (hy : y<K.size.toNat) :
    ConnectedBy K.relN x y := by
  have H := K.lift_FR (K.whole_connected _ _ (K.good_decode x hx) (K.good_decode y hy))
  rwa [K.encode_decode x,K.encode_decode y] at H

theorem signed_size_pos (K : Signed) : 3≤K.size.toNat := by
  have a := K.a_pos
  have h := K.fits
  have s := K.s_pos
  have phase := K.phase
  have G : 3≤K.size := by
    by_cases A : K.a=1
    · have H : K.p=0 := by omega
      unfold size flag height
      simp [H,A]
      omega
    · have B : 6*K.a≤2*K.a*(K.a+1) := by
        have M := Int.mul_le_mul_of_nonneg_left (show 3≤K.a+1 by omega)
          (show 0≤2*K.a by omega)
        omega
      unfold size flag height
      split <;> simp only at * <;> omega
  omega

theorem signed_hamiltonian (K : Signed) : Hamiltonian K.a.toNat K.size.toNat :=
  connected_degree_two_cycle _ _ K.signed_size_pos K.relN K.relN_adj K.relN_noloop
    K.relN_symm K.relN_degree K.relN_connected

end Signed

theorem signed_seeds (a r : Nat) (ha : 2≤a) (h0 : 0<r) (hr : r<2*a+1) (hne : r≠a) :
    Hamiltonian a (a*(2*a+1)+r) := by
  have E : 2*(a:Int)*((a:Int)+1) = (a:Int)*(2*(a:Int)+1)+(a:Int) := by
    simp only [Int.mul_add,Int.mul_one,← Int.mul_assoc,Int.mul_comm a 2]
    omega
  have N : ((a*(2*a+1)+r : Nat) : Int) = (a:Int)*(2*(a:Int)+1)+(r:Int) := by
    exact_mod_cast (rfl : a*(2*a+1)+r=a*(2*a+1)+r)
  by_cases H : r<a
  · let K : Signed := ⟨a,(a:Int)-r,1,by omega,by omega,Or.inr rfl,by omega⟩
    have T : K.size = ((a*(2*a+1)+r : Nat) : Int) := by
      change 2*(a:Int)*((a:Int)+1)-((a:Int)-r)=_
      omega
    have J : K.a.toNat=a := by simp [K]
    have G := K.signed_hamiltonian
    rwa [J,T,Int.toNat_ofNat] at G
  · let K : Signed := ⟨a,(r:Int)-a,0,by omega,by omega,Or.inl rfl,by omega⟩
    have T : K.size = ((a*(2*a+1)+r : Nat) : Int) := by
      change 2*(a:Int)*((a:Int)+1)+((r:Int)-a)=_
      omega
    have J : K.a.toNat=a := by simp [K]
    have G := K.signed_hamiltonian
    rwa [J,T,Int.toNat_ofNat] at G

/-- Unconditional full Hamiltonicity classification for all positive consecutive jumps. -/
theorem consecutive_classification (a n : Nat) (ha : 1≤a) :
    Hamiltonian a n ↔ Predicted a n :=
  classification_if_signedSeeds signed_seeds a n ha

#print axioms signed_seeds
#print axioms consecutive_classification

end Toeplitz
