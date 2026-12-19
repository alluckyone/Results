import ClockDiameter
import ClockEssential

namespace Exchange.Seam.Clock

/-- A free chain of n+1 rotors. No driver fixes a lift of its first input. -/
structure Coil (n : Nat) where
  E : Type
  A : Shore E
  X : Type
  M : Space X
  p : Port M
  P : Chart A.close M
  good : A.close.Good
  size : A.close.order = 100*n+102
  short : A.close.Short [] 14
  exposed : A.close.Through A.port
  read : P.Reads A.port p
  full : P.Full
  peaks : M.Peaks
  rigid : p.Rigid
  turns : P.Turns p (2*2^n) (2*radius n)
  bounds : Diameter.Bounds p P.tour n
  s : X
  t : X
  u : X
  first : Half p n s t
  second : Half p n t u
  wrap : P.tour s = P.tour u
  jump : A.close.Shortcut A.port (P.tour s) (P.tour t) (hue (p.val s))

namespace Coil
open Extend
variable {n : Nat} (L : Coil n) (D : Doubler)

include D in
theorem base : Nonempty (Coil 0) := by
  obtain ⟨rest,a,q,ord,_⟩ := Graph.uncap (Graph.turned D.good) D.row
  let A : Shore D.E := ⟨D.A.close.black,rest,D.out⟩
  have perm : A.close.rows.Perm D.A.close.rows := q.trans List.perm_append_comm
  have size : A.close.order = D.A.close.order := ord.trans (Nat.add_comm _ _)
  have lim := D.limit.perm a.regular D.good.regular perm
  have turns := Wheel.turns D
  refine ⟨⟨D.E,A,_,line D.b,Wheel.out D.b,(Wheel.chart D).perm perm,a,size.trans D.size,
    lim.fourteen,lim.through,Wheel.reads_out D,fun _ y => ⟨y,trivial,rfl⟩,
    line_peaks D.b,dial_rigid,⟨turns.only,turns.all⟩,Diameter.base D,(4,D.b.low),(10,D.b.low),(16,D.b.low),
    ⟨trivial,rfl,?_⟩,⟨trivial,rfl,?_⟩,rfl,?_⟩⟩
  · simp only [line,(D.b.zero _ _).mpr rfl]; rfl
  · simp only [line,(D.b.zero _ _).mpr rfl]; rfl
  · exact (Graph.shortcut_perm a.regular D.good.regular perm _ _ _ 2).mpr D.bypass

section
variable {K : Type} (J : Join L.A D.A K) (P : Chart J.graph (space L.p D))
  (r : ∀ i, P.tour i ∘ J.l = L.P.tour i.l ∧ P.tour i ∘ J.r = (Wheel.chart D).tour i.r)
include r

private theorem returns :
    P.tour (atStart L.p D L.s) = P.tour (atStart L.p D L.u) := by
  apply J.ext
  · rw [(r _).1,(r _).1]; exact L.wrap
  · rw [(r _).2,(r _).2]
    exact same_image L.p D (L.first.color.trans L.second.color)

private theorem bypass : J.graph.Shortcut (J.r ∘ D.out)
    (P.tour (atStart L.p D L.s)) (P.tour (atStart L.p D L.t))
    (hue ((port L.p D).val (atStart L.p D L.s))) := by
  let x := atStart L.p D L.s
  let y := atStart L.p D L.t
  apply J.shortcut L.good.regular D.good.regular (i := hue (L.p.val L.s)) (P.legal x) (P.legal y)
  · rw [(r _).1,(r _).1]; exact L.jump
  · rw [(r _).2,(r _).2]; exact (same_image L.p D L.first.color).symm
  · rw [← J.restrictions,(r _).1]; exact L.read _
  · intro z h
    change (z ∘ J.r) ∘ D.out = _
    rw [h,(r _).2]
    exact Wheel.reads_out D _
end

include L D in
theorem next : Nonempty (Coil (n+1)) := by
  obtain ⟨K,⟨J⟩⟩ := Join.exists_join L.good.regular D.good.regular
  have g := J.good L.good.regular D.good.regular L.good.2.2.2.2
    (fun _ m _ n => D.good.2.2.2.2 _ m _ (.tail _ n))
  obtain ⟨P,r⟩ := Chart.link J L.good.regular D.good.regular L.P (Wheel.chart D)
    L.read (Wheel.reads_input D)
  have row : List.ofFn (J.r ∘ D.out) ∈ J.graph.black := by
    rw [Join.mapPort]
    exact J.flip.white_in D.row
  obtain ⟨rest,a,q,ord,_⟩ := Graph.uncap g row
  let A : Shore K := ⟨J.graph.white,rest,J.r ∘ D.out⟩
  have size := J.size
  rw [L.size,D.size] at size
  have lim := J.short L.good.regular D.good.regular L.short D.limit.fourteen
    L.exposed D.limit.through
  have c := Extend.turns L.p D J L.P P L.read r L.turns
  have w : 2*(2*2^n) = 2*2^(n+1) := by rw [Nat.pow_succ]; omega
  have d : 2*radius n + 9*(2*2^n) = 2*radius (n+1) := by
    have := Nat.two_pow_pos n
    unfold radius; rw [Nat.pow_succ]; omega
  rw [w,d] at c
  refine ⟨⟨K,A,_,space L.p D,port L.p D,P.perm q,a,ord.trans (by omega),
    lim.perm a.regular g.regular q,(D.exposed_bound J L.good.regular).perm a.regular g.regular q,
    Chart.keep_right J (Wheel.chart D) (P := P) (fun i => (r i).2) (Wheel.reads_out D),
    Extend.full L.p D J L.P P L.read r L.full,
    Pair.peaks L.peaks (line_peaks D.b) L.rigid dial_rigid,
    Pair.rigid_right L.rigid dial_rigid,⟨c.only,c.all⟩,
    Diameter.next D J L.P P L.bounds r,
    atStart L.p D L.s,atStart L.p D L.t,atStart L.p D L.u,L.first.next D,L.second.next D,
    L.returns D J P r,?_⟩⟩
  exact (Graph.shortcut_perm a.regular g.regular q _ _ _ _).mpr (L.bypass D J P r)

theorem exists_chain (h : Nat) : Nonempty (Coil h) := by
  obtain ⟨D⟩ := doubler
  induction h with
  | zero => exact base D
  | succ _ ih => exact ih.elim fun l => l.next D

theorem connected (s t) (a : L.A.close.Tour [] s) (b : L.A.close.Tour [] t) :
    Reach (L.A.close.Tour []) L.A.close.move s t := by
  obtain ⟨x,rfl⟩ := L.P.onto _ a
  obtain ⟨y,rfl⟩ := L.P.onto _ b
  obtain ⟨z,c,e⟩ := L.full x y
  exact (L.P.reach _ _).mpr ⟨z,e,c⟩

theorem marked :
    ∃ f, f 0 = L.P.tour L.s ∧ f (radius n) = L.P.tour L.t ∧
      Isometric L.A.close (2*radius n) f := by
  have a := L.M.attain L.first.same
  have b := L.M.attain L.second.same
  rw [L.first.dist] at a
  rw [L.second.dist] at b
  have k := Nat.two_pow_pos n
  apply L.P.antipodes L.turns (by unfold radius; omega) a b L.wrap
  intro e
  have u := L.first.rise
  have v := L.second.rise
  rw [e] at u
  omega

#print axioms exists_chain
#print axioms connected
#print axioms marked
end Coil

/-- In the *whole* tour graph each vertex lies on a cycle of exponential
intrinsic length with no metric shortcuts. One such cycle has antipodes
separated by two disjoint six-cycles in the underlying cubic graph. -/
theorem exponential_circles (n : Nat) :
    ∃ (E : Type) (G : Graph E), G.Good ∧ G.order = 100*n+102 ∧ G.Short [] 14 ∧
      (∀ s t, G.Tour [] s → G.Tour [] t → Reach (G.Tour []) G.move s t) ∧
      Eccentric G (9*2^n-3+12*(n+1)) ∧
      (∀ s, G.Tour [] s → Circle G s (18*2^n-6)) ∧
      (∀ s, G.Tour [] s → OneBit G s (18*2^n-6) ∧ TourLoop.Profile G s (18*2^n-6)) ∧
      ∃ f, Isometric G (18*2^n-6) f ∧
        (∃ p j, G.Shortcut p (f 0) (f (9*2^n-3)) j) ∧
        ∀ k, (Within (G.Tour []) G.move (f 0) (f (9*2^n-3)) k ↔ 9*2^n-3 ≤ k) ∧
          (Within (fun x => G.Tour [] x ∨ G.Two x) G.move (f 0) (f (9*2^n-3)) k ↔ 2 ≤ k) ∧
          (Within (deg G.rows) G.move (f 0) (f (9*2^n-3)) k ↔ 2 ≤ k) := by
  obtain ⟨L⟩ := Coil.exists_chain n
  have pos := Nat.two_pow_pos n
  have large : 3 ≤ 2*radius n := by unfold radius; omega
  rw [show 18*2^n-6 = 2*radius n by unfold radius; omega]
  obtain ⟨f,s,t,i⟩ := L.marked
  refine ⟨_,L.A.close,L.good,L.size,L.short,L.connected,
    Diameter.single L.P L.turns L.bounds,fun _ h => L.P.through L.turns large h,?_,f,i,?_,?_⟩
  · intro x h
    have one := L.P.one_bit L.turns (by omega) L.peaks h
    exact ⟨one,TourLoop.profile L.good.regular h one (by unfold radius; omega)⟩
  · change ∃ p j, L.A.close.Shortcut p (f 0) (f (radius n)) j
    rw [s,t]; exact ⟨_,_,L.jump⟩
  have exact_dist (k) : Within (L.A.close.Tour []) L.A.close.move
      (L.P.tour L.s) (L.P.tour L.t) k ↔ radius n ≤ k := by
    have a := i.2.2 0 (radius n) (by omega) (by omega) k
    rw [s,t,show min (radius n-0) (2*radius n-(radius n-0)) = radius n by omega] at a
    exact a
  have low (k) (w : Walk (L.A.close.Tour []) L.A.close.move
      (L.P.tour L.s) (L.P.tour L.t) k) : 2 ≤ k := by
    have := (exact_dist k).mp ⟨_,w,Nat.le_refl _⟩
    unfold radius at this; omega
  have opt := shortcut_budget (L.P.legal _) (L.P.legal _) L.jump low
  intro k
  rw [s,show f (9*2^n-3) = _ from t]
  exact ⟨exact_dist _,opt _ (fun _ h => .inl h) (fun _ h => .inr h) k,
    opt _ (fun _ h => h.2.1) (fun _ h => h.1) k⟩

#print axioms exponential_circles
end Exchange.Seam.Clock
