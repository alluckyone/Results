import ClockChain

namespace Exchange.Seam.Clock
variable {X E K : Type} {M : Space X} {G : Graph E}

/-- Every tour has the specified eccentricity within its own component. -/
def Eccentric (G : Graph E) (d : Nat) :=
  ∀ s, G.Tour [] s →
    (∀ t, Reach (G.Tour []) G.move s t → Within (G.Tour []) G.move s t d) ∧
    ∃ t, G.Tour [] t ∧ ∀ k, Within (G.Tour []) G.move s t k ↔ d ≤ k

namespace Diameter
open Wheel Extend

def swing (n : Nat) := 3*2^n
def margin (n : Nat) := 2*2^n-2
def free (n : Nat) := radius n + 12*(n+1)
def facing (n : Nat) := 15*2^n-6 + 24*(n+1)

/-- Two consecutive representatives bracketing the starting rank,
both strictly outside the end margins of the period. -/
def Center (p : Port M) (f : X → Mask E) (n d : Nat) :=
  ∀ x y z, M.same x y → M.same x z → f y = f z →
    p.val z - p.val y = 2*(swing n : Int) →
    (margin n : Int) < p.val x - p.val y → (margin n : Int) < p.val z - p.val x →
    M.dist x y + M.dist x z ≤ 2*d

/-- Extra rank separation costs at least as much extra distance.
This slack pays for the seam subtraction when facing two chains. -/
def Opposite (p : Port M) (f : X → Mask E) (n d : Nat) :=
  ∀ x, ∃ y, M.same x y ∧ p.val y - p.val x = (swing n : Int) ∧
    ∀ z, M.same x z → f z = f y →
      swing n ≤ delta (p.val x) (p.val z) ∧
      d + delta (p.val x) (p.val z) ≤ M.dist x z + swing n

structure Bounds (p : Port M) (f : X → Mask E) (n : Nat) : Prop where
  ends : ∀ x y, M.same x y →
    M.dist x y ≤ 3*delta (p.val x) (p.val y) + 4*n + 1 + 12*(n+1)
  center : Center p f n (free n)
  opposite : Opposite p f n (free n)

theorem growth (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    by_cases h : n = 0
    · subst n; decide
    · omega

theorem eccentric {p : Port M} {n W d : Nat} (P : Chart G M)
    (period : P.Turns p (2*2^n) W)
    (ends : ∀ x y, M.same x y → delta (p.val x) (p.val y) ≤ margin n → M.dist x y ≤ d)
    (center : Center p P.tour n d) (opposite : Opposite p P.tour n d) :
    Eccentric G d := by
  intro s a
  obtain ⟨x,rfl⟩ := P.onto _ a
  have limit (t) (r : Reach (G.Tour []) G.move (P.tour x) t) :
      Within (G.Tour []) G.move (P.tour x) t d := by
    obtain ⟨u,rfl,c⟩ := (P.reach x t).mp r
    let b := 3*((2*2^n:Nat):Int)
    have pos : 0 < b := by have := Nat.two_pow_pos n; unfold b; omega
    let k := (p.val x - p.val u)/b
    obtain ⟨y,a,e,v,_⟩ := period.all u k
    obtain ⟨z,l,g,w,_⟩ := period.all y 1
    have cy := (Space.lower ((M.attain c).append (M.attain a))).1
    have cz := (Space.lower ((M.attain cy).append (M.attain l))).1
    have lo : p.val y ≤ p.val x ∧ p.val x ≤ p.val z := by
      change p.val y - p.val u = b*k at v
      change p.val z - p.val y = b*1 at w
      have eq := Int.emod_add_ediv (p.val x - p.val u) b
      have := Int.emod_nonneg (p.val x - p.val u) (by omega : b ≠ 0)
      have := Int.emod_lt_of_pos (p.val x - p.val u) pos
      unfold k at v; omega
    have step : p.val z - p.val y = 2*(swing n : Int) := by unfold swing; omega
    apply (P.within _ _ _).mpr
    by_cases i : delta (p.val x) (p.val y) ≤ margin n
    · exact ⟨y,e.symm,cy,ends _ _ cy i⟩
    by_cases j : delta (p.val x) (p.val z) ≤ margin n
    · exact ⟨z,(e.trans g).symm,cz,ends _ _ cz j⟩
    unfold delta at i j
    have sum := center x y z cy cz g step (by omega) (by omega)
    by_cases h : M.dist x y ≤ d
    · exact ⟨y,e.symm,cy,h⟩
    · exact ⟨z,(e.trans g).symm,cz,by omega⟩
  obtain ⟨y,c,_,far⟩ := opposite x
  obtain ⟨m,h,b⟩ := limit _ ⟨_,P.project (M.attain c)⟩
  refine ⟨limit,_,P.legal y,fun k => ⟨?_,fun l => ⟨m,h,Nat.le_trans b l⟩⟩⟩
  intro j
  obtain ⟨z,e,q,v⟩ := (P.within _ _ _).mp j
  obtain ⟨u,w⟩ := far z q e
  omega

theorem single {p : Port M} {n} (P : Chart G M) (turns : P.Turns p (2*2^n) (2*radius n))
    (b : Bounds p P.tour n) : Eccentric G (free n) := by
  apply eccentric P turns _ b.center b.opposite
  intro x y c gap
  have := b.ends _ _ c
  have := growth n
  have := Nat.two_pow_pos n
  unfold free radius
  unfold margin at gap
  omega

private theorem other (b : Box) (x : b.V) : ∃ y, b.dist x y = b.width := by
  induction b with
  | point => exact ⟨(),rfl⟩
  | four =>
    change Phase at x
    by_cases h : x = 0
    · exact ⟨1,by subst x; rfl⟩
    · exact ⟨0,by rw [Box.dist,if_neg h]; rfl⟩
  | prod a b l r =>
    obtain ⟨x,y⟩ := x
    obtain ⟨u,i⟩ := l x
    obtain ⟨v,j⟩ := r y
    exact ⟨(u,v),by rw [Box.dist,Box.width,i,j]⟩

variable (D : Doubler)

private theorem cables (x y : D.b.V) : D.b.dist x y ≤ 12 :=
  D.width ▸ D.b.diameter.1 x y

theorem base : Bounds (out D.b) (chart D).tour 0 where
  ends x y _ := by
    have := cables D x.2 y.2
    simp only [out,dial,line,delta]; omega
  center := by
    intro x y z _ _ h a b c
    have k := (image D y z).mp h
    have := cables D x.2 y.2
    have := cables D x.2 z.2
    simp only [out,dial,line,delta,swing,margin,free,radius,Nat.pow_zero] at a b c ⊢
    omega
  opposite := by
    intro x
    obtain ⟨u,d⟩ := other D.b x.2
    rw [D.width] at d
    refine ⟨(x.1+6,u),trivial,?_,?_⟩
    · simp only [out,dial,swing,Nat.pow_zero]; omega
    intro z _ e
    obtain ⟨a,k⟩ := (image D _ _).mp e
    change z.2 = u at k
    simp only [out,dial,line,delta,swing,free,radius,Nat.pow_zero,k,d] at a ⊢
    omega

variable {p : Port M} {n : Nat}

private theorem next_ends {f : X → Mask E} (h : Bounds p f n)
    (x y : Extend.State p D) (c : x.same y) :
    x.dist y ≤ 3*delta ((port p D).val x) ((port p D).val y) + 4*(n+1) + 1 + 12*(n+2) := by
  have budget := h.ends _ _ c.1
  have cost := (Pair.account c).1
  have fixed := c.2.2
  have := cables D x.r.2 y.r.2
  simp only [Pair.offset,input,dial] at fixed
  simp only [line] at cost
  simp only [port,Pair.right,out,dial]
  have grow : 2*delta (p.val x.l) (p.val y.l) ≤ delta ((x.r.1+1)/2) ((y.r.1+1)/2)+2 := by
    unfold delta; omega
  have residual : 2*delta x.r.1 y.r.1 ≤ 2*delta (p.val x.l) (p.val y.l) +
      3*delta ((x.r.1+1)/2) ((y.r.1+1)/2)+2 := by unfold delta; omega
  omega

variable {A : Shore E} (J : Join A D.A K) (L : Chart A.close M)
  (P : Chart J.graph (space p D)) (h : Bounds p L.tour n)
  (r : ∀ i, P.tour i ∘ J.l = L.tour i.l ∧ P.tour i ∘ J.r = (chart D).tour i.r)
include h r

private theorem next_center : Center (port p D) P.tour (n+1) (free (n+1)) := by
  intro x y z c d e turn i j
  have left : L.tour y.l = L.tour z.l := by rw [← (r y).1,← (r z).1,e]
  have right : (chart D).tour y.r = (chart D).tour z.r := by rw [← (r y).2,← (r z).2,e]
  have wrap := ((image D _ _).mp right).1
  have u := c.2.2
  have v := d.2.2
  have pos := Nat.two_pow_pos n
  simp only [Pair.offset,input,dial] at u v
  simp only [port,Pair.right,out,dial,swing,margin,Nat.pow_succ] at turn i j
  have gap : p.val z.l - p.val y.l = 2*(swing n : Int) := by unfold swing; omega
  have lo : (margin n : Int) < p.val x.l - p.val y.l := by unfold margin; omega
  have hi : (margin n : Int) < p.val z.l - p.val x.l := by unfold margin; omega
  have prior := h.center x.l y.l z.l c.1 d.1 left gap lo hi
  have a := (Pair.account c).1
  have b := (Pair.account d).1
  have := cables D x.r.2 y.r.2
  have := cables D x.r.2 z.r.2
  have span : delta x.r.1 y.r.1 + delta x.r.1 z.r.1 = 8*swing n := by
    unfold delta; omega
  have used : delta (p.val x.l) (p.val y.l) + delta (p.val x.l) (p.val z.l) = 2*swing n := by
    unfold delta; omega
  change x.dist y + x.dist z ≤ _
  simp only [line] at a b
  simp only [swing,free,radius,Nat.pow_succ] at span used prior ⊢
  omega

private theorem next_opposite : Opposite (port p D) P.tour (n+1) (free (n+1)) := by
  intro x
  obtain ⟨u,c,gap,far⟩ := h.opposite x.l
  obtain ⟨v,cable⟩ := other D.b x.r.2
  rw [D.width] at cable
  let t := x.r.1 + 4*(swing n : Int)
  let y : Extend.State p D := ⟨u,(t,v),by
    have := x.agree
    simp only [input,dial,hue,Fin.ext_iff,t,swing] at this gap ⊢; omega⟩
  refine ⟨y,⟨c,trivial,?_⟩,?_,?_⟩
  · simp only [y,t,Pair.offset,input,dial]; omega
  · simp only [port,Pair.right,out,dial,y,t,swing,Nat.pow_succ]; omega
  intro z d e
  have left : L.tour z.l = L.tour u := by rw [← (r z).1,e,(r y).1]
  have right : (chart D).tour z.r = (chart D).tour y.r := by rw [← (r z).2,← (r y).2,e]
  obtain ⟨wrap,same⟩ := (image D _ _).mp right
  change z.r.2 = v at same
  obtain ⟨rank,prior⟩ := far z.l d.1 left
  have fixed := d.2.2
  have cost := (Pair.account d).1
  simp only [line,same,cable] at cost
  simp only [Pair.offset,input,dial] at fixed
  simp only [y,t] at wrap
  have time : delta x.r.1 z.r.1 = 4*delta (p.val x.l) (p.val z.l) := by unfold delta; omega
  have output : delta ((port p D).val x) ((port p D).val z) =
      2*delta (p.val x.l) (p.val z.l) := by
    simp only [port,Pair.right,out,dial,delta]; omega
  have := Nat.two_pow_pos n
  rw [output]
  change _ ∧ _ ≤ x.dist z + _
  simp only [swing,free,radius,Nat.pow_succ] at rank prior ⊢
  omega

theorem next : Bounds (port p D) P.tour (n+1) :=
  ⟨next_ends D h,next_center D J L P h r,next_opposite D J L P h r⟩

#print axioms eccentric
#print axioms single
#print axioms base
#print axioms next
end Diameter
end Exchange.Seam.Clock
