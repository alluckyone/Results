import ToeplitzRouting
import ToeplitzPortLogic

namespace Toeplitz
open ToeplitzAudit
namespace Signed

def L (K : Signed) := lowerIndex K.p K.R
def U (K : Signed) := upperIndex K.p K.h

theorem port_interval (K : Signed) :
    K.L+K.U=K.c-K.s ∧ K.L+K.s-1≤K.U ∧ K.c%2=1 := by
  have D := index_interval_sum K.a K.s K.p K.phase
  have H := K.box_bounds.1
  have P := K.phase
  change 1≤K.a+1-K.p-K.s at H
  simp only [L,U,c,R,h,W,upperIndex] at *
  change lowerIndex K.p (K.a+K.s+K.p)+(K.a+1-K.p-K.s-K.p)/2=1-2*K.p-K.s at D
  omega

theorem input_reflect (K : Signed) (P Q : Point)
    (HP : input K.p K.h K.R P) (HQ : input K.p K.h K.R Q)
    (E : index K.p P+index K.p Q=K.c) : K.ER P Q := by
  have hP := K.phase
  have hb := K.box_bounds
  have HH : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  have helper (X : Point) (HX : input K.p K.h K.R X)
      (H0 : X.j=0 ∧ X.i%2=K.p) (Y : Point) (HY : input K.p K.h K.R Y)
      (E : index K.p X+index K.p Y=K.c) : K.ER X Y := by
    have A : 1≤X.i ∧ X.i≤K.W ∧ X.i%2=K.p := ⟨HX.1.1,by have H := HX.1.2.1; omega,H0.2⟩
    have H := K.er_lower_high X.i X.i A (by omega) A.2.1
    have Eq : loHigh X.i X.i=X := by
      rcases X with ⟨i,j⟩
      simp only [loHigh,Point.mk.injEq,true_and] at *
      omega
    rw [Eq] at H
    have End := K.lower_end_port X.i A
    have Eq' := input_index_injective K.p K.h K.R _ Y (by omega) End.1 HY (by
      rw [End.2.2.2,Eq]
      omega)
    exact Eq' ▸ H
  rcases HP.2 with H|H
  · exact helper P HP H Q HQ E
  · rcases HQ.2 with G|G
    · exact (helper Q HQ G P HP (by omega)).symm
    · exfalso
      have hpj := HP.1.2.2.1
      have hqj := HQ.1.2.2.1
      simp only [index,c] at *
      omega

theorem upper_bridge (K : Signed) (D : Int)
    (HD : 2*K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p) :
    K.ER ⟨K.h,D⟩ ⟨D-2*K.s+1,K.R-1⟩ := by
  have phase := K.phase
  have B := K.box_bounds
  have HH : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  let X := D-2*K.s+1
  have DL : K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p := ⟨by omega,HD.2⟩
  have HW : K.h<K.W ∧ K.W≤K.W := ⟨by omega,by omega⟩
  have RL : K.W≤K.h+D-K.s := by omega
  have F := (K.er_right_low D K.W DL HW RL).symm
  have H := ((K.right_nodes D K.W DL HW).2 RL).1
  have step := K.er_step (K.rtLow D K.W) .e H.1 ((K.right_rule _ .e H).2 (by
    simp only [level,rtLow]; omega))
  have P := K.right_upper_ports D HD
  have E : K.move .e (K.rtLow D K.W)=K.upHigh X 1 := by
    rw [P.2.1,P.2.2.1]
    simp [move]
  rw [E] at step
  exact F.trans (step.trans (K.er_upper_high X 1 P.1 (by omega) P.1.1))

theorem output_reflect (K : Signed) (P Q : Point)
    (HP : output K.p K.h K.R P) (HQ : output K.p K.h K.R Q)
    (E : index K.p P+index K.p Q=K.c-2*K.s) : K.ER P Q := by
  have hP := K.phase
  have hb := K.box_bounds
  have HH : K.h=K.a+1-K.p-K.s := rfl
  have RR : K.R=K.a+K.s+K.p := rfl
  have hs := K.s_pos
  have helper (X : Point) (HX : output K.p K.h K.R X)
      (H0 : X.i=K.h ∧ (K.h+X.j)%2=K.p) (Y : Point) (HY : output K.p K.h K.R Y)
      (H1 : Y.j=K.R-1 ∧ (Y.i+K.R)%2=K.p)
      (E : index K.p X+index K.p Y=K.c-2*K.s) : K.ER X Y := by
    have Xj := HX.1.2.2.2
    have Yi := HY.1.1
    have W : Y.i=X.j-2*K.s+1 := by
      simp only [index,c] at E
      omega
    have hd : 2*K.s≤X.j ∧ X.j<K.R ∧ (K.h+X.j)%2=K.p := ⟨by omega,Xj,H0.2⟩
    have F := K.upper_bridge X.j hd
    have Xeq : (⟨K.h,X.j⟩ : Point)=X := by rcases X; simp_all only [Point.mk.injEq,and_true]
    have Yeq : (⟨X.j-2*K.s+1,K.R-1⟩ : Point)=Y := by
      rcases Y; simp only [Point.mk.injEq]; dsimp at W H1; omega
    rwa [Xeq,Yeq] at F
  rcases HP.2 with H|H <;> rcases HQ.2 with G|G
  · exfalso
    have hpj := HP.1.2.2.2
    have hqj := HQ.1.2.2.2
    simp only [index,c] at E
    omega
  · exact helper P HP H Q HQ G E
  · exact (helper Q HQ G P HP H (by omega)).symm
  · exfalso
    have hpi := HP.1.2.1
    have hqi := HQ.1.2.1
    simp only [index,c] at E
    omega

theorem band_port_exists (K : Signed) (d : Int) (hd : InBand K.L K.U d) :
    ∃ P, input K.p K.h K.R P ∧ index K.p P=d := by
  have hp := K.phase
  have ⟨hh,hr,_⟩ := K.box_bounds
  exact input_index_surjective K.p K.h K.R d (by omega) hh hr hd

noncomputable def representative (K : Signed) (d : Int) : Point := by
  classical
  exact if h : InBand K.L K.U d then Classical.choose (K.band_port_exists d h) else ⟨0,0⟩

theorem representative_ok (K : Signed) (d : Int) (hd : InBand K.L K.U d) :
    input K.p K.h K.R (K.representative d) ∧ index K.p (K.representative d)=d := by
  unfold representative
  rw [dif_pos hd]
  exact Classical.choose_spec (K.band_port_exists d hd)

theorem representative_join (K : Signed) (P : Point) (d : Int) (HB : band K.h K.R P)
    (E : index K.p P=d) (hd : InBand K.L K.U d) : K.ER P (K.representative d) := by
  have R := K.representative_ok d hd
  exact K.band_join P _ HB R.1.1 (E.trans R.2.symm)

theorem reflect_step (K : Signed) (d : Int) (b : Bool) (hd : InBand K.L K.U d)
    (ht : InBand K.L K.U (turn K.c K.s b d)) :
    K.ER (K.representative d) (K.representative (turn K.c K.s b d)) := by
  let e := turn K.c K.s b d
  have P := K.representative_ok d hd
  have Q := K.representative_ok e ht
  cases b
  · obtain ⟨u,hu,ue,UR⟩ := K.er_to_output _ P.1.1
    obtain ⟨v,hv,ve,VR⟩ := K.er_to_output _ Q.1.1
    have E : index K.p u+index K.p v=K.c-2*K.s := by
      rw [ue,ve,P.2,Q.2]
      unfold e turn
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    exact UR.trans ((K.output_reflect u v hu hv E).trans VR.symm)
  · exact K.input_reflect _ _ P.1 Q.1 (by
      rw [P.2,Q.2]
      unfold e turn
      simp only [↓reduceIte]
      omega)

theorem reflected_representatives (K : Signed) (i : Int) (hi : 0≤i ∧ i<2*K.s) :
    K.ER (K.representative (terminalIndex K.L K.U K.s i))
      (K.representative (terminalIndex K.L K.U K.s (refl (2*K.U-K.c) (2*K.s) i))) := by
  have hs := K.s_pos
  have ⟨sum,size,odd⟩ := K.port_interval
  exact ports_reflection K.L K.U K.c K.s (by omega) odd sum size
    (fun d e => K.ER (K.representative d) (K.representative e))
    (fun _ => ER.id _) (fun _ _ _ => ER.trans) K.reflect_step i hi


def stubPhase (K : Signed) := (K.h-K.p)%2
def fullSlot (K : Signed) (i : Int) := 2*i+K.stubPhase

def fromLocal (K : Signed) (P : Int × Int) : Point := ⟨K.h+1+P.1,P.2⟩
def toLocal (K : Signed) (P : Point) : Int × Int := (P.i-(K.h+1),P.j)

def stub (K : Signed) (t : Int) := K.fromLocal (stubPoint K.s t)
def terminal (K : Signed) (i : Int) := K.stub (K.fullSlot i)

def stubDirection (s t : Int) : Dir :=
  if t<s then .w else if t<2*s then .n else if t<3*s then .e else .s

theorem core_iff_square (K : Signed) (P : Point) :
    K.core P ↔ Square K.s (K.toLocal P).1 (K.toLocal P).2 := by
  have HS : K.h=K.W-K.s := rfl
  simp only [toLocal,Square,core]
  omega

theorem local_inv (K : Signed) (P : Point) : K.fromLocal (K.toLocal P)=P := by
  rcases P
  simp only [fromLocal,toLocal,Point.mk.injEq,true_and,and_true]
  omega

theorem global_inv (K : Signed) (P : Int × Int) : K.toLocal (K.fromLocal P)=P := by
  rcases P
  simp only [fromLocal,toLocal,Prod.mk.injEq,true_and,and_true]
  omega

theorem stub_core (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s) : K.core (K.stub t) := by
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  simp only [stub,stubPoint]
  split <;> (try split) <;> (try split) <;> simp only [fromLocal,core] <;> omega

theorem ext_stub_select (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s) :
    K.extDir (K.stub t) (stubDirection K.s t) ↔ (K.h+t)%2=K.p := by
  rw [K.core_rule _ _ (K.stub_core t H)]
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  have hp := K.phase
  by_cases A : t<K.s
  · simp [stubDirection,stub,stubPoint,A,fromLocal]
  · by_cases B : t<2*K.s
    · simp [stubDirection,stub,stubPoint,A,B,fromLocal,level]; omega
    · by_cases C : t<3*K.s
      · simp [stubDirection,stub,stubPoint,A,B,C,fromLocal,level]; omega
      · simp [stubDirection,stub,stubPoint,A,B,C,fromLocal,level]; omega

theorem fullSlot_bounds (K : Signed) (i : Int) (H : 0≤i ∧ i<2*K.s) :
    (0≤K.fullSlot i ∧ K.fullSlot i<4*K.s) ∧ (K.h+K.fullSlot i)%2=K.p := by
  have hs := K.s_pos
  have hp := K.phase
  simp only [fullSlot,stubPhase]
  omega

theorem terminal_core (K : Signed) (i : Int) (H : 0≤i ∧ i<2*K.s) : K.core (K.terminal i) :=
  K.stub_core _ (K.fullSlot_bounds i H).1

theorem selected_stub_to_term (K : Signed) (t : Int) (H : 0≤t ∧ t<4*K.s)
    (hs : (K.h+t)%2=K.p) : ∃ i, (0≤i ∧ i<2*K.s) ∧ K.fullSlot i=t := by
  have hp := K.phase
  refine ⟨t/2,by omega,?_⟩
  simp only [fullSlot,stubPhase]
  omega

theorem terminal_attach (K : Signed) (i : Int) (hi : 0≤i ∧ i<2*K.s) :
    K.ER (K.terminal i) (K.representative (terminalIndex K.L K.U K.s i)) := by
  let t := K.fullSlot i
  let P := K.stub t
  have phase := K.phase
  have ⟨BR,phaseT⟩ := K.fullSlot_bounds i hi
  have ⟨SUM,SIZE,_⟩ := K.port_interval
  have S := K.s_pos
  have ⟨hH,hR,hE,HR⟩ := K.box_bounds
  have HH : K.h=K.W-K.s := rfl
  have EL : K.ell=K.a+K.p := rfl
  have HA := K.a_pos
  have T : t=2*i+(K.h-K.p)%2 := rfl
  have ready : K.core P := K.stub_core t BR
  have A : K.extDir P (stubDirection K.s t) := (K.ext_stub_select t BR).2 phaseT
  have goalH := terminalIndex_range K.L K.U K.s i (by omega) SIZE hi
  change K.ER P _
  have UL : K.U=(K.h-K.p)/2 := rfl
  have LL : K.L= -K.p-(K.R-1-K.p)/2 := rfl
  by_cases H : t<K.s
  · have E : P=⟨K.h+1,t⟩ := by simp [P,stub,stubPoint,H,fromLocal]
    have D : stubDirection K.s t=.w := if_pos H
    rw [D] at A
    have Edge := K.er_step P .w (K.core_valid P ready) A
    have F : K.move .w P=⟨K.h,t⟩ := by
      rw [E]
      simp only [move,Point.mk.injEq,if_neg (by omega : K.h+1≠1),true_and,and_true]
      omega
    rw [F] at Edge
    have B := ((K.right_output t ⟨by omega,by omega,phaseT⟩).1).1
    have Id : index K.p ⟨K.h,t⟩=terminalIndex K.L K.U K.s i := by
      simp only [index,terminalIndex,if_pos (by omega : i<K.s)]
      omega
    exact Edge.trans (K.representative_join _ _ B Id goalH)
  · by_cases J : t<2*K.s
    · have E : P=⟨K.h+1+(t-K.s),K.s-1⟩ := by simp [P,stub,stubPoint,H,J,fromLocal]
      have D : stubDirection K.s t=.n := by simp [stubDirection,H,J]
      rw [D] at A
      have Edge := K.er_step P .n (K.core_valid P ready) A
      have F : K.move .n P=K.rtHigh t (K.h+1+(t-K.s)) := by
        rw [E]
        simp only [move,rtHigh,Point.mk.injEq,true_and,and_true]
        omega
      rw [F] at Edge
      have BW : K.s≤t ∧ t<K.R ∧ (K.h+t)%2=K.p := by
        have H' : K.R=K.a+K.s+K.p := rfl
        have H'' := K.fits
        omega
      have Rt := K.er_right_high t (K.h+1+(t-K.s)) BW ⟨by omega,by omega⟩ (by omega)
      have Bd := ((K.right_output t ⟨by omega,BW.2⟩).1).1
      have Id : index K.p ⟨K.h,t⟩=terminalIndex K.L K.U K.s i := by
        simp only [index,terminalIndex,if_pos (by omega : i<K.s)]
        omega
      exact Edge.trans (Rt.trans (K.representative_join _ _ Bd Id goalH))
    · by_cases G : t<3*K.s
      · let j := 3*K.s-1-t
        have E : P=⟨K.W,j⟩ := by
          simp only [P,stub,stubPoint,if_neg H,if_neg J,if_pos G,fromLocal,j,Point.mk.injEq,and_true]
          omega
        have D : stubDirection K.s t=.e := by simp [stubDirection,H,J,G]
        rw [D] at A
        have Edge := K.er_step P .e (K.core_valid P ready) A
        have F : K.move .e P=⟨1,j+K.ell⟩ := by rw [E]; simp [move]
        rw [F] at Edge
        have El : K.ell=K.a+K.p := rfl
        have W : K.W=K.a+1-K.p := rfl
        have Mix : (j+K.ell)%2=K.p := by unfold j; omega
        have Bd := (K.lower_direct_port (j+K.ell) ⟨by unfold j; omega,by unfold j; omega,Mix⟩).2.2.1
        have Id : index K.p ⟨1,j+K.ell⟩=terminalIndex K.L K.U K.s i := by
          simp only [index,terminalIndex,if_neg (by omega : ¬i<K.s),j]
          omega
        exact Edge.trans (K.representative_join _ _ Bd Id goalH)
      · let X := K.h+4*K.s-t
        have E : P=loHigh X X := by
          simp only [P,stub,stubPoint,if_neg H,if_neg J,if_neg G,fromLocal,loHigh,X,
            Point.mk.injEq]
          omega
        have HX : 1≤X ∧ X≤K.W ∧ X%2=K.p := by unfold X; omega
        have Edge := K.er_lower_high X X HX (by omega) HX.2.1
        rw [← E] at Edge
        have Bd := K.lower_end_port X HX
        have Id : index K.p ⟨1,X-2+2*K.p⟩=terminalIndex K.L K.U K.s i := by
          rw [Bd.2.2.2]
          simp only [terminalIndex,if_neg (by omega : ¬i<K.s),index,loHigh,X]
          omega
        exact Edge.trans (K.representative_join _ _ Bd.1.1 Id goalH)

def extReflection (K : Signed) (i : Int) := refl (2*K.U-K.c) (2*K.s) i

theorem exterior_reflection_path (K : Signed) (i : Int) (hi : 0≤i ∧ i<2*K.s) :
    K.ER (K.terminal i) (K.terminal (K.extReflection i)) := by
  have sp := K.s_pos
  have B : 0≤K.extReflection i ∧ K.extReflection i<2*K.s := ⟨
    Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  exact (K.terminal_attach i hi).trans
    ((K.reflected_representatives i hi).trans (K.terminal_attach (K.extReflection i) B).symm)

theorem exterior_to_terminal (K : Signed) (P : Point) (H : K.valid P) (hc : ¬ K.core P) :
    ∃ i, (0≤i ∧ i<2*K.s) ∧ K.ER P (K.terminal i) := by
  obtain ⟨Q,Qb,E⟩ := K.exterior_to_band P H hc
  obtain ⟨R,Rb,I,J⟩ := K.er_to_input Q Qb
  have hp := K.phase
  have Rrange := input_index_range K.p K.h K.R R (by omega) Rb
  let d := index K.p R
  have hd : InBand K.L K.U d := Rrange
  have ⟨sum,_,odd⟩ := K.port_interval
  have SP := K.s_pos
  obtain ⟨e,b,he,hterm,Hpath,_,_⟩ := walk_to_terminal K.L K.U K.c K.s
    (by omega) odd (fun l r => K.ER (K.representative l) (K.representative r))
    (fun _ => ER.id _) (fun _ _ _ => ER.trans) K.reflect_step d true hd
  obtain ⟨i,hi,IND,_⟩ := terminal_describe K.L K.U K.c K.s e b (by omega) sum he hterm
  have ST := K.terminal_attach i hi
  rw [IND] at ST
  exact ⟨i,hi,E.trans (J.trans ((K.representative_join R d Rb.1 rfl hd).trans (Hpath.trans ST.symm)))⟩

#print axioms exterior_reflection_path
#print axioms exterior_to_terminal

end Signed
end Toeplitz
