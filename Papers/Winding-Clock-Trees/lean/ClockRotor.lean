import ClockCircle

namespace Exchange.Seam.Clock

def near (a b : Int) := a+1 = b ∨ b+1 = a

private theorem cable (b : Box) {x y : b.V} (m : b.edge x y) : x ≠ y ∧ b.edge y x := by
  induction b with
  | point => exact (show False from m).elim
  | four => exact ⟨m,Ne.symm m⟩
  | prod a b u v =>
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := y
    rcases m with ⟨e,h⟩|⟨h,e⟩
    · obtain ⟨d,g⟩ := u e
      exact ⟨fun z => d (Prod.mk.inj z).1,.inl ⟨g,h.symm⟩⟩
    · obtain ⟨d,g⟩ := v e
      exact ⟨fun z => d (Prod.mk.inj z).2,.inr ⟨h.symm,g⟩⟩

def line (b : Box) : Space (Int × b.V) where
  edge := Cart near b.edge
  same _ _ := True
  dist x y := delta x.1 y.1 + b.dist x.2 y.2
  symm := Cart.symm (fun m => Or.symm m) (fun m => (cable b m).2)
  ne := by
    rintro i j e rfl
    rcases e with ⟨m,_⟩|⟨_,m⟩
    · unfold near at m; omega
    · exact (cable b m).1 rfl
  refl _ := trivial
  along _ := Iff.rfl
  zero := by
    rintro ⟨i,x⟩ ⟨j,y⟩ _
    simp only [Nat.add_eq_zero_iff,b.zero,Prod.mk.injEq,delta,Int.natAbs_eq_zero,Int.sub_eq_zero]
  bound := by
    rintro i j k (⟨m,f⟩|⟨f,m⟩) _
    · rw [f]; unfold near at m; unfold delta; omega
    · rw [f]; have := b.unit m k.2; omega
  closer := by
    rintro ⟨i,x⟩ ⟨j,y⟩ _ d
    by_cases e : i = j
    · subst j
      obtain ⟨z,m,h⟩ := b.greedy x y fun g => d (by rw [g])
      exact ⟨(i,z),.inr ⟨rfl,m⟩,by simp [h,Nat.add_assoc]⟩
    by_cases h : i < j
    · exact ⟨(i+1,x),.inl ⟨.inl rfl,rfl⟩,by simp only [delta]; omega⟩
    · exact ⟨(i-1,x),.inl ⟨.inr (by simp),rfl⟩,by simp only [delta]; omega⟩

def Slow (r : Int → Int) := ∀ i j, i ≤ j → r i ≤ r j ∧ r j - r i ≤ j - i

private theorem progress {r : Int → Int} (s : Slow r) {x y} (z : Int) (m : near x y)
    (h : r x ≠ r y) :
    delta x z + delta (r y) (r z) = delta y z + delta (r x) (r z) := by
  have a := s x y
  have b := s y x
  have c := s y z
  have d := s z y
  have f := s x z
  have g := s z x
  unfold delta
  unfold near at m
  omega

def dial (b : Box) (r : Int → Int) (s : Slow r) : Port (line b) where
  val x := r x.1
  speed := by
    rintro x y (⟨m,_⟩|⟨e,_⟩)
    · have a := s x.1 y.1
      have c := s y.1 x.1
      unfold delta; unfold near at m; omega
    · simp [e,delta]
  signed := by
    rintro x y z (⟨m,e⟩|⟨e,_⟩) _ h
    · have := progress s z.1 m h
      simp only [line,e]
      omega
    · exact (h (congrArg r e)).elim

#print axioms dial

namespace Wheel

def input (b : Box) := dial b (fun t => t/4) (by intro i j h; simp only; omega)
def mid (b : Box) := dial b (fun t => (t+2)/4) (by intro i j h; simp only; omega)
def out (b : Box) := dial b (fun t => (t+1)/2) (by intro i j h; simp only; omega)
def phase (t : Int) : Ring := (hue (t/4),⟨(t%4).toNat,by omega⟩)

set_option maxHeartbeats 2500000 in
theorem neighbors (a : Int) (b : Ring) :
    tick (phase a) b ↔ b = phase (a+1) ∨ b = phase (a-1) := by
  obtain ⟨i,s⟩ := b
  simp only [tick,Near,phase,Prod.mk.injEq,Fin.ext_iff,hue,colour]
  omega

theorem repeat_iff (a b : Int) : phase a = phase b ↔ (b-a)%12 = 0 := by
  simp only [hue,phase,Prod.mk.injEq,Fin.ext_iff]
  omega

variable (D : Doubler)

def chart : Chart D.A.close (line D.b) where
  tour x := D.M.tour (phase x.1,x.2)
  legal _ := D.M.legal _
  onto := by
    intro t ht
    obtain ⟨⟨⟨i,s⟩,z⟩,rfl⟩ := D.M.onto t ht
    refine ⟨(4*(i.val : Int)+s.val,z),congrArg D.M.tour (Prod.ext ?_ rfl)⟩
    simp only [phase,hue,Prod.mk.injEq,Fin.ext_iff]
    omega
  send := by
    rintro ⟨i,s⟩ ⟨j,t⟩ e
    apply (D.M.adj _ _).mpr
    simp only [line,Cart,near] at e
    simp only [Cart,neighbors]
    rcases e with ⟨m,h⟩|⟨h,m⟩
    · rcases m with a|a
      · exact .inl ⟨.inl (congrArg phase a.symm),h⟩
      · exact .inl ⟨.inr (congrArg phase (by omega)),h⟩
    · exact .inr ⟨congrArg phase h,m⟩
  lift := by
    rintro ⟨i,s⟩ t ht m
    obtain ⟨⟨j,u⟩,rfl⟩ := D.M.onto _ ht
    rw [D.M.adj] at m
    simp only [Cart,neighbors] at m
    rcases m with ⟨(rfl|rfl),rfl⟩|⟨e,h⟩
    · exact ⟨(i+1,s),.inl ⟨.inl rfl,rfl⟩,rfl⟩
    · exact ⟨(i-1,s),.inl ⟨.inr (by simp),rfl⟩,rfl⟩
    · exact ⟨(i,u),.inr ⟨rfl,h⟩,congrArg D.M.tour (Prod.ext e rfl)⟩

theorem reads_input : (chart D).Reads D.A.port (input D.b) := fun _ => D.input _

theorem reads_mid : (chart D).Reads D.mid (mid D.b) := by
  intro x
  refine (D.middle _).trans (congrArg signal ?_)
  simp only [Rotor.middle,mid,dial,Fin.ext_iff,hue,phase,colour]
  omega

theorem reads_out : (chart D).Reads D.out (out D.b) := by
  intro x
  refine (D.output _).trans (congrArg signal ?_)
  simp only [output,out,dial,Fin.ext_iff,hue,phase,colour,rise,half]
  omega

/-- The three rows do not even share an edge: two hypothetical copies
of the same edge would agree on every tour. -/
theorem separate (i j : Label) :
    D.A.port i ≠ D.mid j ∧ D.A.port i ≠ D.out j ∧ D.mid i ≠ D.out j := by
  have sep : ∀ i j : Label,
      (¬ ∀ x : Ring, signal x.1 i = signal (Rotor.middle x) j) ∧
      (¬ ∀ x : Ring, signal x.1 i = signal (output x) j) ∧
      (¬ ∀ x : Ring, signal (Rotor.middle x) i = signal (output x) j) := by
    simp only [Prod.forall]; decide +kernel
  obtain ⟨u,v,w⟩ := sep i j
  have a (k : Ring) := D.input (k,D.b.low)
  have b (k : Ring) := D.middle (k,D.b.low)
  have c (k : Ring) := D.output (k,D.b.low)
  refine ⟨fun e => u fun k => ?_,fun e => v fun k => ?_,fun e => w fun k => ?_⟩
  · exact (congrFun (a k) i).symm.trans
      ((congrArg (D.M.tour (k,D.b.low)) e).trans (congrFun (b k) j))
  · exact (congrFun (a k) i).symm.trans
      ((congrArg (D.M.tour (k,D.b.low)) e).trans (congrFun (c k) j))
  · exact (congrFun (b k) i).symm.trans
      ((congrArg (D.M.tour (k,D.b.low)) e).trans (congrFun (c k) j))

theorem one_port {x y} (m : (line D.b).edge x y) :
    let a := (input D.b).val x ≠ (input D.b).val y
    let b := (mid D.b).val x ≠ (mid D.b).val y
    let c := (out D.b).val x ≠ (out D.b).val y
    ¬ (a ∧ b) ∧ ¬ (a ∧ c) ∧ ¬ (b ∧ c) := by
  simp only [line,Cart,near] at m
  simp only [input,mid,out,dial]
  omega

theorem image (x y) : (chart D).tour x = (chart D).tour y ↔
    (y.1-x.1)%12 = 0 ∧ x.2 = y.2 := by
  simp only [chart,D.M.same,Prod.mk.injEq,repeat_iff]

theorem change {x y} (e : (chart D).tour x = (chart D).tour y) :
    (out D.b).val y - (out D.b).val x = 2*((input D.b).val y - (input D.b).val x) ∧
    (line D.b).dist x y = 4 * delta ((input D.b).val x) ((input D.b).val y) := by
  obtain ⟨m,h⟩ := (image D x y).mp e
  simp only [input,out,dial,line,delta,(D.b.zero _ _).mpr h]
  omega

theorem set_input (x : Int × D.b.V) (k : Int) (h : hue ((input D.b).val x) = hue k) :
    ∃ y, (chart D).tour x = (chart D).tour y ∧ (input D.b).val y = k := by
  refine ⟨(4*k+x.1%4,x.2),(image D _ _).mpr ⟨?_,rfl⟩,?_⟩
  · simp only [input,dial,Fin.ext_iff,hue] at h
    simp only; omega
  · simp only [input,dial]; omega

theorem turns : (chart D).Turns (out D.b) 2 12 where
  only := by
    intro x y _ e
    obtain ⟨m,h⟩ := (image D x y).mp e
    refine ⟨(y.1-x.1)/12,?_⟩
    simp only [out,dial,line,delta,(D.b.zero _ _).mpr h]
    omega
  all := by
    intro x k
    refine ⟨(x.1+12*k,x.2),trivial,(image D _ _).mpr ⟨by simp only; omega,rfl⟩,?_⟩
    simp only [out,dial,line,delta,(D.b.zero _ _).mpr rfl]
    omega

#print axioms neighbors
#print axioms chart
#print axioms reads_input
#print axioms reads_mid
#print axioms reads_out
#print axioms separate
#print axioms one_port
#print axioms change
#print axioms set_input
#print axioms turns
end Wheel
end Exchange.Seam.Clock
