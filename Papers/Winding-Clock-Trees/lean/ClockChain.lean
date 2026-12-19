import ClockRotor

namespace Exchange.Seam.Clock
variable {X E K : Type} {M : Space X} {G : Graph E}

def Chart.Full (P : Chart G M) := ∀ x y, ∃ z, M.same x z ∧ P.tour z = P.tour y

namespace Extend
open Wheel

variable (p : Port M) (D : Doubler)
abbrev State := Pair p (input D.b)
abbrev space := Pair.space p (input D.b)
abbrev port := Pair.right p (input D.b) (out D.b)

/-- Set the new rotor's lift without changing its actual tour. This is
where winding one of the input, rather than just nonzero winding, is used. -/
theorem adjust (x : State p D) (u : X) (v : Int × D.b.V) (c : M.same x.l u)
    (h : hue (p.val u) = hue ((input D.b).val v)) :
    ∃ z : State p D, x.same z ∧ z.l = u ∧ (chart D).tour z.r = (chart D).tour v := by
  let k := p.val u - x.offset
  have lab : hue (p.val u) = hue k := by
    have := x.agree
    simp only [k,Pair.offset,hue,Fin.ext_iff] at this ⊢
    omega
  obtain ⟨y,e,f⟩ := set_input D v k (h.symm.trans lab)
  refine ⟨⟨u,y,by rw [f]; exact lab⟩,⟨c,trivial,?_⟩,rfl,e.symm⟩
  change x.offset = p.val u - (input D.b).val y
  rw [f]; unfold k; omega

/-- Four clock ticks per input increment, of which one is simultaneous
with the old shore. The other three are private. -/
theorem relay {x y : State p D} (c : x.same y) (e : (chart D).tour x.r = (chart D).tour y.r) :
    (port p D).val y - (port p D).val x = 2 * (p.val y.l - p.val x.l) ∧
    x.dist y = M.dist x.l y.l + 3 * delta (p.val x.l) (p.val y.l) := by
  obtain ⟨a,b⟩ := change D e
  obtain ⟨u,v⟩ := Pair.account c
  have h := c.2.2
  unfold Pair.offset at h
  change (out D.b).val y.r - (out D.b).val x.r = _ ∧ _
  omega

variable {A : Shore E} (J : Join A D.A K) (L : Chart A.close M)
  (P : Chart J.graph (space p D))
  (l : L.Reads A.port p)
  (r : ∀ i, P.tour i ∘ J.l = L.tour i.l ∧ P.tour i ∘ J.r = (chart D).tour i.r)

include l in
private theorem colors {x y} (h : L.tour x = L.tour y) : hue (p.val x) = hue (p.val y) := by
  rw [← signal_eq,← l,← l,h]

include l r in
theorem full (g : L.Full) : P.Full := by
  intro x y
  obtain ⟨u,c,e⟩ := g x.l y.l
  obtain ⟨z,h,t,f⟩ := adjust p D x u y.r c ((colors p L l e).trans y.agree)
  refine ⟨z,h,J.ext ?_ ?_⟩
  · rw [(r z).1,(r y).1,t,e]
  · rw [(r z).2,(r y).2,f]

private theorem grow {x y : State p D} {w W : Nat} {k : Int}
    (c : x.same y) (e : (chart D).tour x.r = (chart D).tour y.r)
    (u : p.val y.l - p.val x.l = 3*(w:Int)*k) (v : M.dist x.l y.l = W*k.natAbs) :
    (port p D).val y - (port p D).val x = 3*((2*w:Nat):Int)*k ∧
    x.dist y = (W+9*w)*k.natAbs := by
  obtain ⟨a,b⟩ := relay p D c e
  have h : delta (p.val x.l) (p.val y.l) = 3*w*k.natAbs := by
    unfold delta
    rw [show p.val x.l - p.val y.l = -(p.val y.l - p.val x.l) by omega,
      Int.natAbs_neg,u,Int.natAbs_mul,Int.natAbs_mul]
    rfl
  constructor
  · rw [a,u,Int.ofNat_mul,← Int.mul_assoc,← Int.mul_assoc,← Int.mul_assoc]
    rfl
  · rw [b,v,h,Nat.add_mul,← Nat.mul_assoc,← Nat.mul_assoc]

include l r in
theorem turns {w W : Nat} (cycle : L.Turns p w W) :
    P.Turns (port p D) (2*w) (W+9*w) where
  only := by
    intro x y c e
    have a : L.tour x.l = L.tour y.l := by rw [← (r x).1,← (r y).1,e]
    have b : (chart D).tour x.r = (chart D).tour y.r := by rw [← (r x).2,← (r y).2,e]
    obtain ⟨k,u,v⟩ := cycle.only _ _ c.1 a
    exact ⟨k,grow p D c b u v⟩
  all := by
    intro x k
    obtain ⟨u,c,e,a,b⟩ := cycle.all x.l k
    obtain ⟨y,f,h,t⟩ := adjust p D x u x.r c ((colors p L l e.symm).trans x.agree)
    subst u
    refine ⟨y,f,J.ext ?_ ?_,grow p D f t.symm a b⟩
    · rw [(r x).1,(r y).1,e]
    · rw [(r x).2,(r y).2,t]

def atStart (x : X) : State p D :=
  ⟨x,(4*p.val x,D.b.low),by simp only [input,dial,Fin.ext_iff,hue]; omega⟩

theorem anchored (x : X) : (atStart p D x).offset = 0 := by
  simp only [atStart,Pair.offset,input,dial]; omega

theorem same_image {x y} (e : hue (p.val x) = hue (p.val y)) :
    (chart D).tour (atStart p D x).r = (chart D).tour (atStart p D y).r := by
  rw [image]
  simp only [Fin.ext_iff,hue,atStart] at e ⊢
  exact ⟨by omega,trivial⟩

#print axioms adjust
#print axioms relay
#print axioms full
#print axioms turns
end Extend

def radius (n : Nat) := 9*2^n - 3

structure Half (p : Port M) (n : Nat) (x y : X) : Prop where
  same : M.same x y
  rise : p.val y - p.val x = 3*((2^n : Nat) : Int)
  dist : M.dist x y = radius n

namespace Half
open Extend
variable {p : Port M} {n : Nat} {x y : X}

theorem color (h : Half p n x y) : hue (p.val x) = hue (p.val y) := by
  have := h.rise
  simp only [hue,Fin.ext_iff]; omega

theorem next (h : Half p n x y) (D : Doubler) :
    Half (port p D) (n+1) (atStart p D x) (atStart p D y) := by
  have c : (atStart p D x).same (atStart p D y) :=
    ⟨h.same,trivial,by rw [anchored,anchored]⟩
  obtain ⟨a,b⟩ := relay p D c (same_image p D h.color)
  have u : p.val y - p.val x = 3*((2^n : Nat) : Int) := h.rise
  have v : M.dist x y = radius n := h.dist
  change _ = 2 * (p.val y - p.val x) at a
  change _ = M.dist x y + 3 * delta (p.val x) (p.val y) at b
  refine ⟨c,?_,?_⟩
  · rw [a,u,Nat.pow_succ,Int.ofNat_mul]; omega
  · change Pair.dist _ _ = _
    rw [b,v]
    have := Nat.two_pow_pos n
    unfold radius delta
    rw [Nat.pow_succ]
    omega

#print axioms next
end Half
end Exchange.Seam.Clock
