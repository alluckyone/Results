import ToeplitzGeometry

namespace Toeplitz

structure Signed where
  a : Int
  s : Int
  p : Int
  a_pos : 1≤a
  s_pos : 1≤s
  phase : p=0 ∨ p=1
  fits : s<a+1-p

namespace Signed

def W (K : Signed) : Int := K.a+1-K.p
def h (K : Signed) : Int := K.W-K.s
def R (K : Signed) : Int := K.a+K.s+K.p
def ell (K : Signed) : Int := K.a+K.p
def c (K : Signed) : Int := 1-2*K.p

def valid (K : Signed) (P : Point) : Prop :=
  1≤P.i ∧ P.i≤K.W ∧ 1-K.p≤level P ∧
  ((P.i≤K.h ∧ level P≤2*K.a+K.p) ∨ (K.h<P.i ∧ level P≤2*K.a+1-K.p))

def core (K : Signed) (P : Point) : Prop :=
  K.h<P.i ∧ P.i≤K.W ∧ 0≤P.j ∧ P.j<K.s

def lower (K : Signed) (P : Point) : Prop := K.valid P ∧ P.j<0

def upper (K : Signed) (P : Point) : Prop :=
  K.valid P ∧ P.i≤K.h ∧ K.R≤P.j

def rightUpper (K : Signed) (P : Point) : Prop :=
  K.valid P ∧ K.h<P.i ∧ K.s≤P.j

theorem box_bounds (K : Signed) : 1≤K.h ∧ 1≤K.R ∧ K.R=K.ell+K.s ∧ K.h+K.R=2*K.a+1 := by
  rcases K with ⟨a,s,p,ha,hs,hp,hf⟩
  simp only [W,h,R,ell]
  omega

theorem region_partition (K : Signed) (P : Point) (H : K.valid P) :
    K.core P ∨ band K.h K.R P ∨ K.lower P ∨ K.upper P ∨ K.rightUpper P := by
  have H' := H
  simp only [valid,core,band,lower,upper,rightUpper] at *
  by_cases J : P.j<0
  · exact Or.inr (Or.inr (Or.inl ⟨H',J⟩))
  · by_cases I : P.i≤K.h
    · by_cases X : P.j<K.R
      · exact Or.inr (Or.inl ⟨H.1,I,by omega,X⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨H',I,by omega⟩)))
    · by_cases X : P.j<K.s
      · exact Or.inl ⟨by omega,H.2.1,by omega,X⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨H',by omega,by omega⟩)))

theorem valid_iff_domain (K : Signed) (P : Point) :
    K.valid P ↔ domain K.a K.s (decide (K.p=1)) P := by
  rcases K with ⟨a,s,p,ha,hs,hp,hf⟩
  rcases hp with rfl|rfl
  · simp only [valid,W,h,show (0:Int)≠1 by decide,decide_false]
    by_cases H : 1≤P.i ∧ P.i≤a+1
    · have D := domain_pos a s P (by omega) (by omega) H
      rw [D]
      omega
    · simp only [domain,width,Bool.false_eq_true,↓reduceIte]
      omega
  · simp only [valid,W,h,decide_true]
    by_cases H : 1≤P.i ∧ P.i≤a
    · have D := domain_neg a s P (by omega) (by omega) H
      rw [D]
      omega
    · simp only [domain,width,↓reduceIte]
      omega

def xLow (K : Signed) (P : Point) : Int :=
  level P+(if level P%2=K.p then 0 else 1)

def xUpper (K : Signed) (P : Point) : Int :=
  level P-K.R+(if level P%2=K.p then 0 else 1)

def jRight (K : Signed) (P : Point) : Int :=
  level P-K.h-(if level P%2=K.p then 0 else 1)

def loHigh (X i : Int) : Point := ⟨i,X-i⟩
def loLow (X i : Int) : Point := ⟨i,X-1-i⟩
def upHigh (K : Signed) (X i : Int) : Point := ⟨i,X+K.R-i⟩
def upLow (K : Signed) (X i : Int) : Point := ⟨i,X+K.R-1-i⟩
def rtHigh (K : Signed) (d i : Int) : Point := ⟨i,K.h+d+1-i⟩
def rtLow (K : Signed) (d i : Int) : Point := ⟨i,K.h+d-i⟩

/-- Each lower-cap point is on exactly the zigzag indexed by its two-level parameter. -/
theorem lower_reconstruct (K : Signed) (P : Point) (H : K.lower P) :
    let X := K.xLow P
    1≤X ∧ X≤K.W ∧ X%2=K.p ∧
      ((X<P.i ∧ P.i≤K.W ∧ P=loHigh X P.i) ∨
       (X≤P.i ∧ P.i≤K.W ∧ P=loLow X P.i)) := by
  have phase := K.phase
  rcases P with ⟨i,j⟩
  simp only [lower,valid,level] at H
  simp only [xLow,level,loHigh,loLow,Point.mk.injEq,true_and,and_true]
  split <;> omega

theorem lower_nodes (K : Signed) (X i : Int) (hx : 1≤X ∧ X≤K.W ∧ X%2=K.p) :
    (X≤i → i≤K.W → K.lower (loLow X i) ∧ K.xLow (loLow X i)=X) ∧
    (X<i → i≤K.W → K.lower (loHigh X i) ∧ K.xLow (loHigh X i)=X) := by
  have phase := K.phase
  have hW : K.W=K.a+1-K.p := rfl
  have a := K.a_pos
  constructor <;> intro H J <;>
    simp only [lower,valid,xLow,loLow,loHigh,level] <;>
    split <;> omega

theorem lower_start_port (K : Signed) (X : Int) (hx : 1≤X ∧ X≤K.W ∧ X%2=K.p) :
    let P := loHigh X X
    (X≤K.h → input K.p K.h K.R P) ∧ (K.h<X → K.core P) := by
  have BR := K.box_bounds
  have s := K.s_pos
  simp only [loHigh,input,band,core]
  constructor <;> omega

theorem lower_end_port (K : Signed) (X : Int) (hx : 1≤X ∧ X≤K.W ∧ X%2=K.p) :
    let Y := X-2+2*K.p
    input K.p K.h K.R ⟨1,Y⟩ ∧ 0≤Y ∧ Y<K.ell ∧
      index K.p ⟨1,Y⟩ = K.c-index K.p (loHigh X X) := by
  have phase := K.phase
  have BR := K.box_bounds
  have hW : K.W=K.a+1-K.p := rfl
  have ell : K.ell=K.a+K.p := rfl
  have s := K.s_pos
  simp only [input,band,index,loHigh,c,true_and,and_true]
  omega

theorem lower_cap_port_inverse (K : Signed) (Y : Int)
    (hy : 0≤Y ∧ Y<K.ell ∧ Y%2=K.p) :
    let X := Y+2-2*K.p
    1≤X ∧ X≤K.W ∧ X%2=K.p ∧ X-2+2*K.p=Y := by
  have phase := K.phase
  have hW : K.W=K.a+1-K.p := rfl
  have ell : K.ell=K.a+K.p := rfl
  simp only
  omega

theorem lower_direct_port (K : Signed) (Y : Int)
    (hy : K.ell≤Y ∧ Y<K.R ∧ Y%2=K.p) :
    K.core ⟨K.W,Y-K.ell⟩ ∧ (K.W+Y-K.ell)%2=1-K.p ∧
      input K.p K.h K.R ⟨1,Y⟩ := by
  have BR := K.box_bounds
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  have phase := K.phase
  have hW : K.W=K.a+1-K.p := rfl
  have ell : K.ell=K.a+K.p := rfl
  simp only [core,input,band,true_and,and_true]
  omega

theorem upper_reconstruct (K : Signed) (P : Point) (H : K.upper P) :
    let X := K.xUpper P
    1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p ∧
      ((1≤P.i ∧ P.i≤X ∧ P=K.upHigh X P.i) ∨
       (1≤P.i ∧ P.i<X ∧ P=K.upLow X P.i)) := by
  have phase := K.phase
  have BR := K.box_bounds
  rcases P with ⟨i,j⟩
  simp only [upper,valid,level] at H
  simp only [xUpper,level,upHigh,upLow,Point.mk.injEq,true_and,and_true]
  split <;> omega

theorem upper_nodes (K : Signed) (X i : Int) (hx : 1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p) :
    (1≤i → i≤X → K.upper (K.upHigh X i) ∧ K.xUpper (K.upHigh X i)=X) ∧
    (1≤i → i<X → K.upper (K.upLow X i) ∧ K.xUpper (K.upLow X i)=X) := by
  have phase := K.phase
  have BR := K.box_bounds
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  constructor <;> intro H J <;>
    simp only [upper,valid,xUpper,upLow,upHigh,level] <;>
    split <;> omega

theorem upper_start_port (K : Signed) (X : Int) (hx : 1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p) :
    output K.p K.h K.R ⟨X,K.R-1⟩ := by
  have BR := K.box_bounds
  simp only [output,band,true_and,and_true]
  omega

theorem right_reconstruct (K : Signed) (P : Point) (H : K.rightUpper P) :
    let D := K.jRight P
    K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p ∧
      ((K.h<P.i ∧ P.i≤K.W ∧ P.i≤K.h+D+1-K.s ∧ P=K.rtHigh D P.i) ∨
       (K.h<P.i ∧ P.i≤K.W ∧ P.i≤K.h+D-K.s ∧ P=K.rtLow D P.i)) := by
  have phase := K.phase
  have BR := K.box_bounds
  rcases P with ⟨i,j⟩
  simp only [rightUpper,valid,level] at H
  simp only [jRight,level,rtHigh,rtLow,Point.mk.injEq,true_and,and_true]
  split <;> omega

theorem right_nodes (K : Signed) (D i : Int) (hd : K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p)
    (hi : K.h<i ∧ i≤K.W) :
    (i≤K.h+D+1-K.s → K.rightUpper (K.rtHigh D i) ∧ K.jRight (K.rtHigh D i)=D) ∧
    (i≤K.h+D-K.s → K.rightUpper (K.rtLow D i) ∧ K.jRight (K.rtLow D i)=D) := by
  have phase := K.phase
  have BR := K.box_bounds
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  constructor <;> intro H <;>
    simp only [rightUpper,valid,jRight,rtLow,rtHigh,level] <;>
    split <;> omega

theorem right_output (K : Signed) (D : Int) (hd : 0≤D ∧ D<K.R ∧ (K.h+D)%2=K.p) :
    output K.p K.h K.R ⟨K.h,D⟩ ∧ (D<K.s → K.core ⟨K.h+1,D⟩) := by
  have BR := K.box_bounds
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  simp only [output,band,core,true_and,and_true]
  omega

theorem right_core_exit (K : Signed) (D : Int)
    (hd : K.s≤D ∧ D≤2*K.s-1 ∧ (K.h+D)%2=K.p) :
    let I := K.h+D-K.s+1
    K.core ⟨I,K.s-1⟩ ∧ (I+K.s-1)%2=K.p := by
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  simp only [core]
  omega

theorem right_upper_ports (K : Signed) (D : Int)
    (hd : 2*K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p) :
    let X := D-2*K.s+1
    (1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p) ∧
      K.rtLow D K.W = ⟨K.W,X+K.s-1⟩ ∧
      K.upHigh X 1 = ⟨1,X+K.s-1+K.ell⟩ ∧
      index K.p ⟨X,K.R-1⟩ = K.c-2*K.s-index K.p ⟨K.h,D⟩ := by
  have phase := K.phase
  have BR := K.box_bounds
  have HS : K.h=K.W-K.s := rfl
  have hs := K.s_pos
  have hR : K.R=K.a+K.s+K.p := rfl
  have hH : K.h=K.a+1-K.p-K.s := rfl
  simp only [rtLow,upHigh,index,c,Point.mk.injEq,true_and,and_true]
  omega

theorem upper_right_ports (K : Signed) (X : Int)
    (hx : 1≤X ∧ X≤K.h ∧ (X+K.R)%2=K.p) :
    let D := X+2*K.s-1
    2*K.s≤D ∧ D<K.R ∧ (K.h+D)%2=K.p ∧ D-2*K.s+1=X := by
  have phase := K.phase
  have BR := K.box_bounds
  have hR : K.R=K.a+K.s+K.p := rfl
  have hH : K.h=K.a+1-K.p-K.s := rfl
  dsimp
  omega


inductive Dir where | e | w | n | s
  deriving DecidableEq, Repr

def opposite : Dir → Dir
  | .e => .w | .w => .e | .n => .s | .s => .n

def move (K : Signed) (d : Dir) (P : Point) : Point :=
  match d with
  | .e => if P.i=K.W then ⟨1,P.j+K.ell⟩ else ⟨P.i+1,P.j⟩
  | .w => if P.i=1 then ⟨K.W,P.j-K.ell⟩ else ⟨P.i-1,P.j⟩
  | .n => ⟨P.i,P.j+1⟩
  | .s => ⟨P.i,P.j-1⟩

def extDir (K : Signed) (P : Point) (d : Dir) : Prop :=
  let p := level P%2 = K.p
  if P.j<0 then
    match d with | .e | .n => ¬p | .w | .s => p
  else if P.i≤K.h then
    if P.j<K.R then
      match d with | .e | .s => p | .w | .n => ¬p
    else
      match d with | .e | .n => ¬p | .w | .s => p
  else if P.j<K.s then
    match d with
    | .w => P.i=K.h+1 ∧ (K.h+P.j)%2=K.p
    | .n => P.j=K.s-1 ∧ p
    | .e => P.i=K.W ∧ ¬p
    | .s => P.j=0 ∧ P.i%2=K.p
  else
    match d with | .e | .n => p | .w | .s => ¬p

theorem move_inverse (K : Signed) (d : Dir) (P : Point) (H : K.valid P) :
    K.move (opposite d) (K.move d P)=P := by
  have HW : 1≤K.W := by
    have H := K.box_bounds
    have hs := K.s_pos
    have HH : K.h=K.W-K.s := rfl
    omega
  rcases P with ⟨i,j⟩
  have h1 := H.1
  have h2 := H.2.1
  cases d <;> simp only [move,opposite]
  · split <;> simp only <;> split <;> simp only [Point.mk.injEq, and_true, true_and] at * <;> (try trivial) <;> omega
  · split <;> simp only <;> split <;> simp only [Point.mk.injEq, and_true, true_and] at * <;> (try trivial) <;> omega
  · simp only [Point.mk.injEq, true_and]; omega
  · simp only [Point.mk.injEq, true_and]; omega

theorem move_valid_n (K : Signed) (P : Point) (H : K.valid P) (A : K.extDir P .n) :
    K.valid (K.move .n P) ∧ K.extDir (K.move .n P) .s := by
  have B := K.box_bounds
  have hp := K.phase
  have hs := K.s_pos
  have ha := K.a_pos
  have HH : K.h=K.W-K.s := rfl
  have hW : K.W=K.a+1-K.p := rfl
  simp only [valid,extDir,move,level] at *
  split at A <;> (try split at A) <;> (try split at A)
  all_goals
    apply And.intro
    · omega
    · split <;> (try split) <;> (try split) <;> (try simp only [true_and, and_true]) <;> omega

theorem move_valid_s (K : Signed) (P : Point) (H : K.valid P) (A : K.extDir P .s) :
    K.valid (K.move .s P) ∧ K.extDir (K.move .s P) .n := by
  have B := K.box_bounds
  have hp := K.phase
  have hs := K.s_pos
  have ha := K.a_pos
  have HH : K.h=K.W-K.s := rfl
  simp only [valid,extDir,move,level] at *
  split at A <;> (try split at A) <;> (try split at A)
  all_goals
    apply And.intro
    · omega
    · split <;> (try split) <;> (try split) <;> (try simp only [true_and, and_true]) <;> omega

set_option maxHeartbeats 3000000 in
theorem move_valid_e (K : Signed) (P : Point) (H : K.valid P) (A : K.extDir P .e) :
    K.valid (K.move .e P) ∧ K.extDir (K.move .e P) .w := by
  have B := K.box_bounds
  have hp := K.phase
  have hs := K.s_pos
  have ha := K.a_pos
  have HH : K.h=K.W-K.s := rfl
  have hW : K.W=K.a+1-K.p := rfl
  have el : K.ell=K.a+K.p := rfl
  simp only [valid,extDir,move,level] at *
  split
  all_goals
    simp only
    split at A <;> (try split at A) <;> (try split at A)
    all_goals
      apply And.intro
      · omega
      · split <;> (try split) <;> (try split) <;> (try simp only [true_and, and_true]) <;> omega

set_option maxHeartbeats 3000000 in
theorem move_valid_w (K : Signed) (P : Point) (H : K.valid P) (A : K.extDir P .w) :
    K.valid (K.move .w P) ∧ K.extDir (K.move .w P) .e := by
  have B := K.box_bounds
  have hp := K.phase
  have hs := K.s_pos
  have ha := K.a_pos
  have HH : K.h=K.W-K.s := rfl
  have hW : K.W=K.a+1-K.p := rfl
  have el : K.ell=K.a+K.p := rfl
  simp only [valid,extDir,move,level] at *
  split
  all_goals
    simp only
    split at A <;> (try split at A) <;> (try split at A)
    all_goals
      apply And.intro
      · omega
      · split <;> (try split) <;> (try split) <;> (try simp only [true_and, and_true]) <;> omega

theorem ext_valid_reciprocal (K : Signed) (P : Point) (d : Dir)
    (H : K.valid P) (A : K.extDir P d) :
    K.valid (K.move d P) ∧ K.extDir (K.move d P) (opposite d) := by
  cases d
  · exact K.move_valid_e P H A
  · exact K.move_valid_w P H A
  · exact K.move_valid_n P H A
  · exact K.move_valid_s P H A

#print axioms ext_valid_reciprocal

end Signed

end Toeplitz
