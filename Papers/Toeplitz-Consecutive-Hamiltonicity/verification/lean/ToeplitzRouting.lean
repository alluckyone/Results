import ToeplitzExterior
import ToeplitzFill

namespace Toeplitz
namespace Signed

def E (K : Signed) (P Q : Point) : Prop :=
  K.valid P ∧ ∃ d, K.extDir P d ∧ K.move d P=Q

theorem E.symm {K : Signed} {P Q : Point} (H : K.E P Q) : K.E Q P := by
  obtain ⟨hp,d,hd,rfl⟩ := H
  have T := K.ext_valid_reciprocal P d hp hd
  exact ⟨T.1,opposite d,T.2,K.move_inverse d P hp⟩

inductive ER (K : Signed) : Point → Point → Prop
  | id (P) : ER K P P
  | step {P Q} : K.E P Q → ER K P Q
  | trans {P Q T} : ER K P Q → ER K Q T → ER K P T

theorem ER.symm {K : Signed} {P Q : Point} (H : K.ER P Q) : K.ER Q P := by
  induction H with
  | id p => exact ER.id p
  | step h => exact ER.step h.symm
  | trans _ _ U V => exact V.trans U

theorem er_step (K : Signed) (P : Point) (d : Dir) (H : K.valid P) (A : K.extDir P d) :
    K.ER P (K.move d P) := ER.step ⟨H,d,A,rfl⟩

theorem band_valid (K : Signed) (P : Point) (h : band K.h K.R P) : K.valid P := by
  have phase := K.phase
  have BR := K.box_bounds
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  simp only [band,valid,level] at *
  omega

theorem core_valid (K : Signed) (P : Point) (h : K.core P) : K.valid P := by
  have phase := K.phase
  have BR := K.box_bounds
  have HS : K.h=K.W-K.s := rfl
  have hW : K.W=K.a+1-K.p := rfl
  have hs := K.s_pos
  have ha := K.a_pos
  have hf := K.fits
  simp only [core,valid,level] at *
  omega

theorem band_rule (K : Signed) (P : Point) (d : Dir) (H : band K.h K.R P) :
    K.extDir P d ↔ (match d with | .e | .s => level P%2=K.p | .w | .n => level P%2≠K.p) := by
  simp only [extDir,if_neg (show ¬P.j<0 by have H' := H.2.2.1; omega),
    if_pos H.2.1,if_pos H.2.2.2]
  cases d <;> rfl

theorem lower_rule (K : Signed) (P : Point) (d : Dir) (H : K.lower P) :
    K.extDir P d ↔ (match d with | .e | .n => level P%2≠K.p | .w | .s => level P%2=K.p) := by
  simp only [extDir,if_pos H.2]
  cases d <;> rfl

theorem upper_rule (K : Signed) (P : Point) (d : Dir) (H : K.upper P) :
    K.extDir P d ↔ (match d with | .e | .n => level P%2≠K.p | .w | .s => level P%2=K.p) := by
  have Rpos := K.box_bounds.2.1
  have Hp := H.2.2
  simp only [extDir,if_neg (show ¬P.j<0 by omega), if_pos H.2.1,
    if_neg (show ¬P.j<K.R by omega)]
  cases d <;> rfl

theorem right_rule (K : Signed) (P : Point) (d : Dir) (H : K.rightUpper P) :
    K.extDir P d ↔ (match d with | .e | .n => level P%2=K.p | .w | .s => level P%2≠K.p) := by
  have hs := K.s_pos
  have HJ := H.2.2
  have HI := H.2.1
  simp only [extDir,if_neg (show ¬P.j<0 by omega),if_neg (show ¬P.i≤K.h by omega),
    if_neg (show ¬P.j<K.s by omega)]
  cases d <;> rfl

theorem core_rule (K : Signed) (P : Point) (d : Dir) (H : K.core P) :
    K.extDir P d ↔ (match d with
    | .w => P.i=K.h+1 ∧ (K.h+P.j)%2=K.p
    | .n => P.j=K.s-1 ∧ level P%2=K.p
    | .e => P.i=K.W ∧ level P%2≠K.p
    | .s => P.j=0 ∧ P.i%2=K.p) := by
  have ⟨I,_,J,J'⟩ := H
  simp only [extDir,if_neg (show ¬P.j<0 by omega),if_neg (show ¬P.i≤K.h by omega),if_pos J']
  cases d <;> rfl

theorem band_step_next (K : Signed) (P : Point) (H : band K.h K.R P) :
    K.ER P (bandNext K.p P) := by
  have ⟨_,hi,_,_⟩ := H
  have HH : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  unfold bandNext
  split
  · rename_i Eq
    have C := K.er_step P .e (K.band_valid P H) ((K.band_rule P .e H).2 Eq)
    simpa only [move,if_neg (by omega : P.i≠K.W)] using C
  · rename_i Eq
    exact K.er_step P .n (K.band_valid P H) ((K.band_rule P .n H).2 Eq)

theorem band_step_prev (K : Signed) (P : Point) (_H : band K.h K.R P)
    (G : band K.h K.R (bandPrev K.p P)) : K.ER P (bandPrev K.p P) := by
  have hp := K.phase
  have Inverse := band_next_prev K.p P (by omega)
  have T := (K.band_step_next (bandPrev K.p P) G).symm
  rwa [Inverse] at T

theorem er_to_output (K : Signed) (P : Point) (H : band K.h K.R P) :
    ∃ Q, output K.p K.h K.R Q ∧ index K.p Q=index K.p P ∧ K.ER P Q := by
  have hp := K.phase
  have hr (Q : Point) (Hb : band K.h K.R Q) : level Q<K.h+K.R := by
    simp only [band,level] at *; omega
  suffices T : ∀ d : Nat, ∀ Q : Point, (K.h+K.R-level Q).toNat=d → band K.h K.R Q →
      ∃ T, output K.p K.h K.R T ∧ index K.p T=index K.p Q ∧ K.ER Q T from
    T _ P rfl H
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro Q Hd Hb
    by_cases Hout : output K.p K.h K.R Q
    · exact ⟨Q,Hout,rfl,ER.id Q⟩
    · have Hnext : band K.h K.R (bandNext K.p Q) := by
        by_cases H' : band K.h K.R (bandNext K.p Q)
        · exact H'
        · exact False.elim (Hout ((band_output_iff K.p K.h K.R Q (by omega) Hb).2 H'))
      have lev := band_next_rises K.p Q
      have Up := hr (bandNext K.p Q) Hnext
      obtain ⟨T,OT,J,R⟩ := ih _ (by omega) _ rfl Hnext
      exact ⟨T,OT,J.trans (band_index_invariant K.p Q (by omega)),(K.band_step_next Q Hb).trans R⟩

theorem er_to_input (K : Signed) (P : Point) (H : band K.h K.R P) :
    ∃ Q, input K.p K.h K.R Q ∧ index K.p Q=index K.p P ∧ K.ER P Q := by
  have hp := K.phase
  have hr (Q : Point) (Hb : band K.h K.R Q) : 1≤level Q := by
    simp only [band,level] at *; omega
  suffices T : ∀ d : Nat, ∀ Q : Point, (level Q).toNat=d → band K.h K.R Q →
      ∃ T, input K.p K.h K.R T ∧ index K.p T=index K.p Q ∧ K.ER Q T from
    T _ P rfl H
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro Q Hd Hb
    by_cases Hin : input K.p K.h K.R Q
    · exact ⟨Q,Hin,rfl,ER.id Q⟩
    · have Hprev : band K.h K.R (bandPrev K.p Q) := by
        by_cases H' : band K.h K.R (bandPrev K.p Q)
        · exact H'
        · exact False.elim (Hin ((band_input_iff K.p K.h K.R Q (by omega) Hb).2 H'))
      have lev := band_prev_falls K.p Q
      have Up := hr (bandPrev K.p Q) Hprev
      obtain ⟨T,OT,J,R⟩ := ih _ (by omega) _ rfl Hprev
      have H := band_index_invariant K.p (bandPrev K.p Q) (by omega)
      rw [band_next_prev K.p Q (by omega)] at H
      exact ⟨T,OT,J.trans H.symm,(K.band_step_prev Q Hb Hprev).trans R⟩

theorem band_join (K : Signed) (P Q : Point) (hP : band K.h K.R P)
    (hQ : band K.h K.R Q) (same : index K.p P=index K.p Q) : K.ER P Q := by
  obtain ⟨u,hu,eu,R⟩ := K.er_to_input P hP
  obtain ⟨v,hv,ev,S⟩ := K.er_to_input Q hQ
  have H := input_index_injective K.p K.h K.R u v (by have hp := K.phase; omega)
    hu hv (eu.trans (same.trans ev.symm))
  exact R.trans (H ▸ S.symm)

#print axioms band_join


theorem er_lower_low (K : Signed) (X i : Int) (hx : 1≤X ∧ X≤K.W ∧ X%2=K.p)
    (hi : X≤i) (hj : i≤K.W) :
    K.ER (loLow X i) ⟨1,X-2+2*K.p⟩ := by
  have phase := K.phase
  have W : K.W=K.a+1-K.p := rfl
  have L : K.ell=K.a+K.p := rfl
  suffices T : ∀ d : Nat, ∀ j : Int, (K.W-j).toNat=d → X≤j → j≤K.W →
    K.ER (loLow X j) ⟨1,X-2+2*K.p⟩ from T _ i rfl hi hj
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j Hd J0 J1
    have A := ((K.lower_nodes X j hx).1 J0 J1).1
    have e := K.er_step (loLow X j) .e A.1 ((K.lower_rule _ .e A).2 (by
      simp only [level,loLow]; omega))
    by_cases h : j=K.W
    · have E : K.move .e (loLow X j)=⟨1,X-2+2*K.p⟩ := by
        simp only [move,loLow,if_pos h,Point.mk.injEq,true_and]
        omega
      rwa [E] at e
    · have E : K.move .e (loLow X j)=loHigh X (j+1) := by
        simp only [move,loLow,loHigh,if_neg h,Point.mk.injEq,true_and]
        omega
      rw [E] at e
      have B := ((K.lower_nodes X (j+1) hx).2 (by omega) (by omega)).1
      have f := K.er_step (loHigh X (j+1)) .s B.1 ((K.lower_rule _ .s B).2 (by
        simp only [loHigh,level]; omega))
      have F : K.move .s (loHigh X (j+1))=loLow X (j+1) := by
        simp only [move,loHigh,loLow,Point.mk.injEq,true_and]
        omega
      rw [F] at f
      exact e.trans (f.trans (ih _ (by omega) _ rfl (by omega) (by omega)))

theorem er_lower_high (K : Signed) (X i : Int) (hx : 1≤X ∧ X≤K.W ∧ X%2=K.p)
    (hi : X≤i) (hj : i≤K.W) :
    K.ER (loHigh X i) ⟨1,X-2+2*K.p⟩ := by
  have E : K.move .s (loHigh X i)=loLow X i := by
    simp only [move,loHigh,loLow,Point.mk.injEq,true_and]
    omega
  have hAct : K.valid (loHigh X i) ∧ K.extDir (loHigh X i) .s := by
    by_cases H : X<i
    · have A := ((K.lower_nodes X i hx).2 H hj).1
      exact ⟨A.1,(K.lower_rule _ .s A).2 (by simp only [loHigh,level]; omega)⟩
    · have Q : X=i := by omega
      subst i
      by_cases J : X≤K.h
      · have A := ((K.lower_start_port X hx).1 J).1
        exact ⟨K.band_valid _ A,(K.band_rule _ .s A).2 (by simp only [loHigh,level]; omega)⟩
      · have A := (K.lower_start_port X hx).2 (by omega)
        exact ⟨K.core_valid _ A,(K.core_rule _ .s A).2 (by simp only [loHigh]; omega)⟩
  have H := K.er_step (loHigh X i) .s hAct.1 hAct.2
  rw [E] at H
  exact H.trans (K.er_lower_low X i hx hi hj)

theorem er_from_lower (K : Signed) (P : Point) (h : K.lower P) :
    ∃ Q, input K.p K.h K.R Q ∧ K.ER P Q := by
  obtain ⟨X0,X1,X2,HP⟩ := K.lower_reconstruct P h
  let X := K.xLow P
  have H : 1≤X ∧ X≤K.W ∧ X%2=K.p := ⟨X0,X1,X2⟩
  refine ⟨⟨1,X-2+2*K.p⟩,(K.lower_end_port X H).1,?_⟩
  rcases HP with ⟨L,U,F⟩|⟨L,U,F⟩
  · rw [F]
    exact K.er_lower_high X P.i H (by omega) U
  · rw [F]
    exact K.er_lower_low X P.i H L U

theorem er_upper_high (K : Signed) (X i : Int) (hx : 1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p)
    (hi : 1≤i) (hj : i≤X) :
    K.ER (K.upHigh X i) ⟨X,K.R-1⟩ := by
  have phase := K.phase
  have W : K.W=K.a+1-K.p := rfl
  have H' : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  suffices T : ∀ d : Nat, ∀ j : Int, (X-j).toNat=d → 1≤j → j≤X →
    K.ER (K.upHigh X j) ⟨X,K.R-1⟩ from T _ i rfl hi hj
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j Hd J0 J1
    have A := ((K.upper_nodes X j hx).1 J0 J1).1
    have down := K.er_step (K.upHigh X j) .s A.1 ((K.upper_rule _ .s A).2 (by
      simp only [level,upHigh]; omega))
    by_cases h : j=X
    · have D : K.move .s (K.upHigh X j)=⟨X,K.R-1⟩ := by
        simp only [move,upHigh,Point.mk.injEq]
        omega
      rwa [D] at down
    · have D : K.move .s (K.upHigh X j)=K.upLow X j := by
        simp only [move,upHigh,upLow,Point.mk.injEq,true_and]
        omega
      rw [D] at down
      have B := ((K.upper_nodes X j hx).2 J0 (by omega)).1
      have e := K.er_step (K.upLow X j) .e B.1 ((K.upper_rule _ .e B).2 (by
        simp only [level,upLow]; omega))
      have E : K.move .e (K.upLow X j)=K.upHigh X (j+1) := by
        simp only [move,upLow,upHigh,if_neg (by omega : j≠K.W),Point.mk.injEq,true_and]
        omega
      rw [E] at e
      exact down.trans (e.trans (ih _ (by omega) _ rfl (by omega) (by omega)))

theorem er_upper_low (K : Signed) (X i : Int) (hx : 1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p)
    (hi : 1≤i) (hj : i<X) :
    K.ER (K.upLow X i) ⟨X,K.R-1⟩ := by
  have phase := K.phase
  have A := ((K.upper_nodes X i hx).2 hi hj).1
  have up := K.er_step (K.upLow X i) .n A.1 ((K.upper_rule _ .n A).2 (by
    simp only [level,upLow]; omega))
  have U : K.move .n (K.upLow X i)=K.upHigh X i := by
    simp only [move,upHigh,upLow,Point.mk.injEq,true_and]
    omega
  rw [U] at up
  exact up.trans (K.er_upper_high X i hx hi (by omega))

theorem er_from_upper (K : Signed) (P : Point) (h : K.upper P) :
    ∃ Q, output K.p K.h K.R Q ∧ K.ER P Q := by
  obtain ⟨X0,X1,X2,HP⟩ := K.upper_reconstruct P h
  let X := K.xUpper P
  have H : 1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p := ⟨X0,X1,X2⟩
  refine ⟨⟨X,K.R-1⟩, K.upper_start_port X H,?_⟩
  rcases HP with ⟨L,U,F⟩|⟨L,U,F⟩
  · rw [F]
    exact K.er_upper_high X P.i H L U
  · rw [F]
    exact K.er_upper_low X P.i H L U

theorem er_right_high (K : Signed) (D i : Int)
    (hd : K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p)
    (hi : K.h<i ∧ i≤K.W) (hj : i≤K.h+D+1-K.s) :
    K.ER (K.rtHigh D i) ⟨K.h,D⟩ := by
  have phase := K.phase
  have BR := K.box_bounds
  suffices T : ∀ d : Nat, ∀ j : Int, (j-K.h).toNat=d → K.h<j → j≤K.W → j≤K.h+D+1-K.s →
    K.ER (K.rtHigh D j) ⟨K.h,D⟩ from T _ i rfl hi.1 hi.2 hj
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j Hd J0 J1 J2
    have A := ((K.right_nodes D j hd ⟨J0,J1⟩).1 J2).1
    have left := K.er_step (K.rtHigh D j) .w A.1 ((K.right_rule _ .w A).2 (by
      simp only [level,rtHigh]; omega))
    by_cases h : j=K.h+1
    · have D' : K.move .w (K.rtHigh D j)=⟨K.h,D⟩ := by
        simp only [move,rtHigh,if_neg (by omega : j≠1),Point.mk.injEq]
        omega
      rwa [D'] at left
    · have D' : K.move .w (K.rtHigh D j)=K.rtLow D (j-1) := by
        simp only [move,rtHigh,rtLow,if_neg (by omega : j≠1),Point.mk.injEq,true_and]
        omega
      rw [D'] at left
      have B := ((K.right_nodes D (j-1) hd ⟨by omega,by omega⟩).2 (by omega)).1
      have up := K.er_step (K.rtLow D (j-1)) .n B.1 ((K.right_rule _ .n B).2 (by
        simp only [level,rtLow]; omega))
      have U : K.move .n (K.rtLow D (j-1))=K.rtHigh D (j-1) := by
        simp only [move,rtLow,rtHigh,Point.mk.injEq,true_and]
        omega
      rw [U] at up
      exact left.trans (up.trans (ih _ (by omega) _ rfl (by omega) (by omega) (by omega)))

theorem er_right_low (K : Signed) (D i : Int)
    (hd : K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p)
    (hi : K.h<i ∧ i≤K.W) (hj : i≤K.h+D-K.s) :
    K.ER (K.rtLow D i) ⟨K.h,D⟩ := by
  have A := ((K.right_nodes D i hd hi).2 hj).1
  have up := K.er_step (K.rtLow D i) .n A.1 ((K.right_rule _ .n A).2 (by
    simp only [level,rtLow]; omega))
  have U : K.move .n (K.rtLow D i)=K.rtHigh D i := by
    simp only [move,rtHigh,rtLow,Point.mk.injEq,true_and]
    omega
  rw [U] at up
  exact up.trans (K.er_right_high D i hd hi (by omega))

theorem er_from_right (K : Signed) (P : Point) (h : K.rightUpper P) :
    ∃ Q, output K.p K.h K.R Q ∧ K.ER P Q := by
  obtain ⟨D0,D1,D2,HP⟩ := K.right_reconstruct P h
  let D := K.jRight P
  have H : K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p := ⟨D0,D1,D2⟩
  have hs := K.s_pos
  refine ⟨⟨K.h,D⟩,(K.right_output D ⟨by omega,D1,D2⟩).1,?_⟩
  rcases HP with ⟨L,U,J,F⟩|⟨L,U,J,F⟩
  · rw [F]
    exact K.er_right_high D P.i H ⟨L,U⟩ J
  · rw [F]
    exact K.er_right_low D P.i H ⟨L,U⟩ J

theorem exterior_to_band (K : Signed) (P : Point) (h : K.valid P) (hc : ¬ K.core P) :
    ∃ Q, band K.h K.R Q ∧ K.ER P Q := by
  rcases K.region_partition P h with H|H|H|H|H
  · exact False.elim (hc H)
  · exact ⟨P,H,ER.id P⟩
  · obtain ⟨Q,QB,R⟩ := K.er_from_lower P H
    exact ⟨Q,QB.1,R⟩
  · obtain ⟨Q,QB,R⟩ := K.er_from_upper P H
    exact ⟨Q,QB.1,R⟩
  · obtain ⟨Q,QB,R⟩ := K.er_from_right P H
    exact ⟨Q,QB.1,R⟩

#print axioms exterior_to_band

end Signed

end Toeplitz
