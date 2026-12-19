import ClockFree

namespace Exchange.Seam.Clock
variable {E K X : Type} {M : Space X}

def Components (G : Graph E) (w : Nat) :=
  ∃ rep : Fin w → Mask E, (∀ i, G.Tour [] (rep i)) ∧
    ∀ s, G.Tour [] s → ∃ i, ∀ j, Reach (G.Tour []) G.move s (rep j) ↔ j = i

private theorem common {o x y} (a : M.same o x) (b : M.same o y) : M.same x y :=
  (Space.lower (((M.attain a).reverse M.symm).append (M.attain b))).1

private theorem intermediate (p : Port M) {x y} (a : M.same x y)
    (k : Int) (s : p.val x ≤ k) (t : k ≤ p.val y) :
    ∃ z, M.same x z ∧ p.val z = k := by
  by_cases eq : p.val x = k
  · exact ⟨x,M.refl _,eq⟩
  obtain ⟨u,v,_,_,w,f,m,g,_,_⟩ :=
    (M.attain a).exit (fun i => p.val i < k) (by omega) (by omega)
  have h := p.speed m
  unfold delta at h
  exact ⟨v,(Space.lower (w.append (.single trivial m trivial))).1,by omega⟩

namespace Reflect
variable {A : Shore E} {p : Port M} {w W : Nat} (J : Join A A K)
  (L : Chart A.close M) (P : Chart J.graph (Pair.space p p))
  (read : L.Reads A.port p)
  (r : ∀ x, P.tour x ∘ J.l = L.tour x.l ∧ P.tour x ∘ J.r = L.tour x.r)
  (turns : L.Turns p w W)

include r in
private theorem images (x y) : P.tour x = P.tour y ↔
    L.tour x.l = L.tour y.l ∧ L.tour x.r = L.tour y.r := by
  rw [← (r x).1,← (r y).1,← (r x).2,← (r y).2]
  exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => J.ext h.1 h.2⟩

include read in
private theorem color {x y} (a : L.tour x = L.tour y) : hue (p.val x) = hue (p.val y) := by
  rw [← signal_eq,← read,← read,a]

include turns r read

/-- Compute with lifts in the same component of each *individual*
shore. Arbitrarily chosen lifts need not have this property. -/
theorem criterion (x y : Pair p p) (l : M.same x.l y.l) (b : M.same x.r y.r) :
    Reach (J.graph.Tour []) J.graph.move (P.tour x) (P.tour y) ↔
      ∃ k : Int, x.offset = y.offset + 3 * (w:Int) * k := by
  rw [P.reach]
  constructor
  · rintro ⟨z,e,c⟩
    obtain ⟨u,v⟩ := (images J L P r y z).mp e.symm
    obtain ⟨i,d,_⟩ := turns.only _ _ (common l c.1) u
    obtain ⟨j,f,_⟩ := turns.only _ _ (common b c.2.1) v
    refine ⟨i-j,?_⟩
    rw [c.2.2,Int.mul_sub]
    unfold Pair.offset
    omega
  · rintro ⟨k,h⟩
    obtain ⟨u,c,e,d,_⟩ := turns.all y.l k
    let z : Pair p p := ⟨u,y.r,(color L read e.symm).trans y.agree⟩
    have g : M.same x.l u :=
      (Space.lower ((M.attain l).append (M.attain c))).1
    refine ⟨z,(images J L P r _ _).mpr ⟨e.symm,rfl⟩,g,b,?_⟩
    simp only [Pair.offset,z] at h ⊢
    omega

theorem classes (o : X) (pos : 0 < w) (full : L.Full) : Components J.graph w := by
  obtain ⟨y,c,_,d,_⟩ := turns.all o 1
  have hit (i : Fin w) : ∃ x : Pair p p,
      M.same o x.l ∧ M.same o x.r ∧ x.offset = 3*(i.val:Int) := by
    obtain ⟨z,u,e⟩ := intermediate p c (p.val o+3*(i.val:Int)) (by omega) (by omega)
    have h : hue (p.val z) = hue (p.val o) := by simp only [hue,Fin.ext_iff]; omega
    exact ⟨⟨z,o,h⟩,u,M.refl _,by simp only [Pair.offset]; omega⟩
  obtain ⟨rep,f⟩ := Classical.axiomOfChoice hit
  refine ⟨P.tour ∘ rep,fun _ => P.legal _,?_⟩
  intro s hs
  obtain ⟨v,rfl⟩ := P.onto _ hs
  obtain ⟨a,l,g⟩ := full o v.l
  obtain ⟨b,u,h⟩ := full o v.r
  let x : Pair p p := ⟨a,b,(color L read g).trans (v.agree.trans (color L read h.symm))⟩
  have eq : P.tour x = P.tour v := (images J L P r x v).mpr ⟨g,h⟩
  let t := x.offset / 3
  have off : x.offset = 3*t := by
    have := x.agree
    simp only [t,Pair.offset,hue,Fin.ext_iff] at this ⊢
    omega
  have lo := Int.emod_nonneg t (show (w:Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos t (show (0:Int) < w by omega)
  let i : Fin w := ⟨(t%w).toNat,by omega⟩
  have residue : (i.val : Int) = t%w := by simp only [i]; omega
  refine ⟨i,fun j => ?_⟩
  obtain ⟨a',b',d'⟩ := f j
  change Reach _ _ (P.tour v) (P.tour (rep j)) ↔ _
  rw [← eq,criterion J L P read r turns x (rep j) (common l a') (common u b'),off,d']
  constructor
  · rintro ⟨k,m⟩
    rw [Int.mul_assoc] at m
    have rel : t = (j.val:Int) + (w:Int)*k := by omega
    have same : t % w = ((j.val:Int) + (w:Int)*k) % w := congrArg (· % (w:Int)) rel
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (a := (j.val:Int)) (by omega)
      (by omega)] at same
    exact Fin.ext (by omega)
  · rintro rfl
    refine ⟨t/w,?_⟩
    have := Int.emod_add_ediv t (w:Int)
    rw [Int.mul_assoc]
    omega

omit turns r read in
private theorem cost {x y : Pair p p} {k : Int}
    (a : p.val y.l - p.val x.l = 3*(w:Int)*k)
    (l : M.dist x.l y.l = W*k.natAbs) (b : M.dist x.r y.r = W*k.natAbs) :
    x.dist y = (2*W-3*w)*k.natAbs := by
  have h : delta (p.val x.l) (p.val y.l) = 3*w*k.natAbs := by
    unfold delta
    rw [show p.val x.l - p.val y.l = -(p.val y.l - p.val x.l) by omega,
      Int.natAbs_neg,a,Int.natAbs_mul,Int.natAbs_mul]
    rfl
  rw [Pair.dist,h,l,b,Nat.sub_mul,Nat.mul_assoc 2]
  omega

theorem period (pos : 0 < w) : P.Turns (Pair.left p p p) w (2*W-3*w) where
  only := by
    intro x y c e
    obtain ⟨u,v⟩ := (images J L P r x y).mp e
    obtain ⟨i,d,l⟩ := turns.only _ _ c.1 u
    obtain ⟨j,f,b⟩ := turns.only _ _ c.2.1 v
    have h := c.2.2
    unfold Pair.offset at h
    have eq := Int.eq_of_mul_eq_mul_left (show 3*(w:Int) ≠ 0 by omega)
      (show 3*(w:Int)*i = 3*(w:Int)*j by omega)
    subst j
    exact ⟨i,d,cost (x := x) (y := y) d l b⟩
  all := by
    intro x k
    obtain ⟨u,a,e,d,l⟩ := turns.all x.l k
    obtain ⟨v,b,g,f,n⟩ := turns.all x.r k
    let y : Pair p p := ⟨u,v,(color L read e.symm).trans (x.agree.trans (color L read g))⟩
    refine ⟨y,⟨a,b,?_⟩,(images J L P r _ _).mpr ⟨e,g⟩,d,cost (x := x) (y := y) d l n⟩
    simp only [Pair.offset,y]; omega

open Diameter

omit turns read in
theorem diameter {n W : Nat} (b : Bounds p L.tour n)
    (cycle : P.Turns (Pair.left p p p) (2*2^n) W) : Eccentric J.graph (facing n) := by
  apply eccentric P cycle
  · intro x y c g
    obtain ⟨cost,eq⟩ := Pair.account c
    have a := b.ends _ _ c.1
    have d := b.ends _ _ c.2.1
    rw [← eq] at d
    have := Nat.two_pow_pos n
    have := growth n
    change delta (p.val x.l) (p.val y.l) ≤ margin n at g
    unfold margin at g
    change x.dist y ≤ facing n
    unfold facing; omega
  · intro x y z c d e step lo hi
    obtain ⟨a,k⟩ := (images J L P r y z).mp e
    have i := c.2.2
    have j := d.2.2
    unfold Pair.offset at i j
    simp only [Pair.left] at step lo hi
    have f := b.center x.l y.l z.l c.1 d.1 a step lo hi
    have g := b.center x.r y.r z.r c.2.1 d.2.1 k (by omega) (by omega) (by omega)
    have h := (Pair.account c).1
    have m := (Pair.account d).1
    have span : delta (p.val x.l) (p.val y.l) + delta (p.val x.l) (p.val z.l) =
        2*swing n := by unfold delta; omega
    have := Nat.two_pow_pos n
    change x.dist y + x.dist z ≤ 2*facing n
    simp only [free,radius,swing,facing] at f g span ⊢
    omega
  · intro x
    obtain ⟨u,a,i,f⟩ := b.opposite x.l
    obtain ⟨v,k,j,g⟩ := b.opposite x.r
    let y : Pair p p := ⟨u,v,by
      have := x.agree
      simp only [Fin.ext_iff,hue] at this ⊢; omega⟩
    refine ⟨y,⟨a,k,by simp only [y,Pair.offset]; omega⟩,i,?_⟩
    intro z c e
    obtain ⟨l,h⟩ := (images J L P r z y).mp e
    obtain ⟨rank,left⟩ := f _ c.1 l
    have right := (g _ c.2.1 h).2
    obtain ⟨cost,eq⟩ := Pair.account c
    rw [← eq] at right
    refine ⟨rank,?_⟩
    have := Nat.two_pow_pos n
    change facing n + delta (p.val x.l) (p.val z.l) ≤ x.dist z + swing n
    simp only [free,radius,swing,facing] at left right rank ⊢
    omega

#print axioms criterion
#print axioms classes
#print axioms period
#print axioms diameter
end Reflect

/-- Two free chains facing each other: exponentially many components
and an exponentially long isometric cycle through every physical tour. -/
theorem reflected_circles (n : Nat) :
    ∃ (E K : Type) (A : Shore E) (J : Join A A K), A.close.Good ∧
      J.graph.Good ∧ J.graph.order = 200*n + 202 ∧ J.graph.Short [] 14 ∧
      J.graph.Cut J.seam (100*n+101) (100*n+101) ∧ Components J.graph (2^(n+1)) ∧
      Eccentric J.graph (15*2^n-6+24*(n+1)) ∧
      ∀ s, J.graph.Tour [] s → Circle J.graph s (30*2^n-12) ∧
        OneBit J.graph s (30*2^n-12) ∧ TourLoop.Profile J.graph s (30*2^n-12) := by
  obtain ⟨L⟩ := Coil.exists_chain n
  obtain ⟨K,⟨J⟩⟩ := Join.exists_join L.good.regular L.good.regular
  have g := J.good L.good.regular L.good.regular L.good.2.2.2.2
    (fun _ m _ n => L.good.2.2.2.2 _ m _ (.tail _ n))
  obtain ⟨P,r⟩ := Chart.link J L.good.regular L.good.regular L.P L.P L.read L.read
  have h := L.size
  have order := J.size
  have size : L.A.inside.length = 100*n+101 := by
    simp only [Shore.inside,Graph.order,Shore.close,List.length_cons,List.length_append] at h ⊢
    omega
  have pos := Nat.two_pow_pos n
  have ring := Reflect.period J L.P P L.read r L.turns (by omega)
  have count := Reflect.classes J L.P P L.read r L.turns L.s (by omega) L.full
  rw [show 2*(2*radius n) - 3*(2*2^n) = 30*2^n-12 by unfold radius; omega] at ring
  rw [show 2^(n+1) = 2*2^n by rw [Nat.pow_succ]; omega]
  refine ⟨_,K,L.A,J,L.good,g,by omega,
    J.short L.good.regular L.good.regular L.short L.short L.exposed L.exposed,
    by simpa only [size] using J.cut L.good.regular L.good.regular,count,
    Reflect.diameter J L.P P r L.bounds ring,?_⟩
  intro x t
  have one := P.one_bit ring (by omega) (Pair.peaks L.peaks L.peaks L.rigid L.rigid) t
  exact ⟨P.through ring (by omega) t,one,TourLoop.profile g.regular t one (by omega)⟩

#print axioms reflected_circles
end Exchange.Seam.Clock
