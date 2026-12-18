import SeamRoutes

namespace Exchange.Seam

/-- Compatible tours on two copies of a serial shore. -/
structure Duo (h : Nat) (b : Box) where
  l : Place h b
  r : Place h b
  matchAt : colour (level l) = colour (level r)

namespace Duo
variable {h : Nat} {b : Box} {x y z : Duo h b}

def diag (i : Place h b) : Duo h b := ⟨i,i,rfl⟩
def height (p : Duo h b) := level p.l
def edge (p q : Duo h b) :=
  Sync (step h b p.l q.l) (step h b p.r q.r) (p.l = q.l) (p.r = q.r)
    (colour p.height ≠ colour q.height)

/-- Equality of the two signed offsets, without truncated subtraction. -/
def compatible (p q : Duo h b) := p.height + level q.r = q.height + level p.r
def dist (p q : Duo h b) :=
  distance p.l q.l + distance p.r q.r - gap p.height q.height

theorem ext (l : x.l = y.l) (r : x.r = y.r) : x = y := by
  cases x; cases y; cases l; cases r; rfl

theorem pace (e : x.edge y) : gap x.height y.height ≤ 1 ∧ gap (level x.r) (level y.r) ≤ 1 := by
  unfold height
  rcases e with ⟨s,r⟩|⟨l,t⟩|⟨s,t,_⟩
  · exact ⟨rate s,by simp [r,gap]⟩
  · exact ⟨by simp [l,gap],rate t⟩
  · exact ⟨rate s,rate t⟩

theorem lock (e : x.edge y) : x.compatible y := by
  obtain ⟨a,c⟩ := pace e
  have s := x.matchAt
  have t := y.matchAt
  simp only [colour,Fin.ext_iff,height,gap] at s t a c
  unfold compatible height
  omega

theorem zero (a : x.compatible y) : x.dist y = 0 ↔ x = y := by
  have g := gap_le x.l y.l
  have j := gap_le x.r y.r
  unfold dist height
  unfold compatible height at a
  unfold gap at *
  constructor
  · intro k
    exact ext ((dist_zero _ _).mp (by omega)) ((dist_zero _ _).mp (by omega))
  · rintro rfl
    rw [(dist_zero _ _).mpr rfl,(dist_zero _ _).mpr rfl]
    omega

theorem bound (m : edge x y) (z : Duo h b) : x.dist z ≤ y.dist z + 1 := by
  have same := lock m
  unfold compatible height at same
  unfold dist height
  rcases m with ⟨s,r⟩|⟨l,t⟩|⟨s,t,d⟩
  · have p := unit_step s z.l
    rw [r] at same ⊢
    rw [show level x.l = level y.l by omega]; omega
  · have p := unit_step t z.r
    rw [l]; omega
  · have p := unit_step t z.r
    have q := signed_step s (fun u => d (congrArg colour u)) z.l
    omega

private def Next (p q : Duo h b) := ∃ w, p.edge w ∧
    p.dist q = w.dist q + 1 ∧ between p.height w.height q.height

private theorem right_only {u} (m : step h b x.r u)
    (d : distance x.r y.r = distance u y.r + 1) (e : level x.r = level u) : Next x y := by
  let w : Duo h b := ⟨x.l,u,x.matchAt.trans (congrArg _ e)⟩
  have g := gap_le x.l y.l
  refine ⟨w,.inr (.inl ⟨rfl,m⟩),?_,?_⟩
  · simp only [dist,height,w]; omega
  · simp only [between,height,w]; omega

private theorem left_only {u} (m : step h b x.l u)
    (d : distance x.l y.l = distance u y.l + 1) (e : level x.l = level u) : Next x y := by
  let w : Duo h b := ⟨u,x.r,(congrArg _ e.symm).trans x.matchAt⟩
  have g := gap_le u y.l
  refine ⟨w,.inl ⟨m,rfl⟩,?_,?_⟩
  · simp only [dist,height,w,e]; omega
  · simp only [between,height,w,e]; omega

private theorem together {u v} (a : x.compatible y)
    (m : step h b x.l u) (d : distance x.l y.l = distance u y.l + 1)
    (p : between (level x.l) (level u) (level y.l)) (ne : level x.l ≠ level u)
    (n : step h b x.r v) (f : distance x.r y.r = distance v y.r + 1)
    (q : between (level x.r) (level v) (level y.r)) (nf : level x.r ≠ level v) :
    Next x y := by
  have i := rate m
  have j := rate n
  have shift : level x.l + level v = level u + level x.r := by
    unfold compatible height at a
    unfold between at p q
    unfold gap at i j
    omega
  have compatible' : colour (level u) = colour (level v) := by
    have eq := x.matchAt
    simp only [colour,Fin.ext_iff] at eq ⊢
    omega
  let w : Duo h b := ⟨u,v,compatible'⟩
  have g := gap_le u y.l
  have e : gap (level x.l) (level y.l) = gap (level u) (level y.l) + 1 := by
    unfold between at p
    unfold gap at i ⊢
    omega
  refine ⟨w,.inr (.inr ⟨m,n,fun same => ne ((mod_step i).mp same)⟩),?_,p⟩
  simp only [w,dist,height]; omega

/-- Take either waiting-free private step first. When both next steps
cross, monotonicity and the common offset force the same direction. -/
private theorem advance_pair (a : x.compatible y) (d : x ≠ y) : Next x y := by
  by_cases left : x.l = y.l
  · obtain ⟨v,n,f,q⟩ := advance x.r y.r (fun e => d (ext left e))
    unfold compatible height at a
    rw [left] at a
    unfold between at q
    exact right_only n f (by omega)
  obtain ⟨u,m,k,p⟩ := advance x.l y.l left
  by_cases ne : level x.l = level u
  · exact left_only m k ne
  have right : x.r ≠ y.r := by
    intro e
    unfold compatible height at a
    rw [e] at a
    unfold between at p
    omega
  obtain ⟨v,n,f,q⟩ := advance x.r y.r right
  by_cases nf : level x.r = level v
  · exact right_only n f nf
  exact together a m k p ne n f q nf

theorem rules : Rules (edge (h := h) (b := b)) compatible height dist where
  refl _ := rfl
  along := by
    intro i j k e
    have := lock e
    unfold compatible at *
    omega
  speed e := (pace e).1
  zero _ _ a := zero a
  one e _ := bound e _
  closer _ _ a d := advance_pair a d

#print axioms lock
#print axioms bound
#print axioms rules
end Duo

namespace Serial
variable {h : Nat} {K : Type} (L : Serial h) (J : Join L.A L.A K)

theorem mirror :
    ∃ M : Atlas J.graph [] (Duo h L.b) Duo.edge, ∀ i,
      M.tour i ∘ J.l = L.M.tour i.l ∧ M.tour i ∘ J.r = L.M.tour i.r ∧
      M.tour i ∘ J.seam = signal (colour i.height) := by
  have agree (i : Duo h L.b) : L.M.tour i.l ∘ L.A.port = L.M.tour i.r ∘ L.A.port := by
    rw [L.read,L.read,i.matchAt]
  have pairs (x y) (e : L.M.tour x ∘ L.A.port = L.M.tour y ∘ L.A.port) :
      ∃ i : Duo h L.b, i.l = x ∧ i.r = y := by
    rw [L.read,L.read,signal_eq] at e
    exact ⟨⟨x,y,e⟩,rfl,rfl⟩
  obtain ⟨M,m⟩ := J.combine (T := Duo.edge) L.M L.M L.good.regular L.good.regular
    (J.tour L.good.regular L.good.regular [] []) Duo.l Duo.r agree pairs
    (fun _ _ => Duo.ext) (by
      intro i j
      simp only [L.read,Ne,signal_eq,Duo.edge,Duo.height])
  exact ⟨M,fun i => ⟨(m i).1,(m i).2,
    (congrArg (· ∘ L.A.port) (m i).1).trans (L.read _)⟩⟩

/-- Exact reachability and metric for every pair of physical tours, with
the cut activity optimized on the same route as the exchange count. -/
theorem mirror_metric :
    ∃ M : Atlas J.graph [] (Duo h L.b) Duo.edge,
      (∀ i, M.tour i ∘ J.l = L.M.tour i.l ∧ M.tour i ∘ J.r = L.M.tour i.r ∧
        M.tour i ∘ J.seam = signal (colour i.height)) ∧
      (∀ i j, Reach (J.graph.Tour []) J.graph.move (M.tour i) (M.tour j) ↔ i.compatible j) ∧
      ∀ i j, i.compatible j → Optimal J.graph J.seam (M.tour i) (M.tour j)
        (i.dist j) (gap i.height j.height) := by
  obtain ⟨M,m⟩ := L.mirror J
  exact ⟨M,m,Duo.rules.reach_iff M (fun i => (m i).2.2),
    Duo.rules.exact_route M (fun i => (m i).2.2)⟩

/-- The same environment and same target distinguish any two different
rank fibers with the same visible port label. -/
theorem distinguish (i j : Place h L.b) (eq : colour (level i) = colour (level j)) :
    ∃ s t u, J.graph.Tour [] s ∧ J.graph.Tour [] t ∧ J.graph.Tour [] u ∧
      s ∘ J.l = L.M.tour i ∧ t ∘ J.l = L.M.tour j ∧ s ∘ J.r = t ∘ J.r ∧
      Reach (J.graph.Tour []) J.graph.move s u ∧
      (Reach (J.graph.Tour []) J.graph.move t u ↔ level i = level j) := by
  obtain ⟨M,m,r,_⟩ := L.mirror_metric J
  let a := Duo.diag i
  let b : Duo h L.b := ⟨j,i,eq.symm⟩
  let c := Duo.diag (start h L.b)
  refine ⟨M.tour a,M.tour b,M.tour c,M.legal _,M.legal _,M.legal _,(m a).1,(m b).1,
    (m a).2.1.trans (m b).2.1.symm,(r a c).mpr ?_,?_⟩
  · exact Nat.add_comm _ _
  · rw [r]
    simp only [Duo.compatible,Duo.height,b,c,Duo.diag]
    omega

#print axioms mirror_metric
#print axioms distinguish
end Serial

/-- The ambient graph has no edge requirements beyond being a Hamiltonian
tour. The interface consists of three distinct actual edge IDs. -/
def Witness {K : Type} (G : Graph K) (p : Label → K) (h : Nat) :=
  G.Good ∧ G.order = 200*h+146 ∧ G.Short [] 14 ∧ G.Cut p (100*h+73) (100*h+73) ∧
    ∃ s t, G.Tour [] s ∧ G.Tour [] t ∧ s ∘ p = signal 0 ∧ t ∘ p = signal 0 ∧
      Optimal G p s t (15*2^h-8) (3*2^h) ∧
      ∀ e, Optimal G (focus p e) s t (15*2^h-8) (2*2^h)

theorem exponential_seam (h : Nat) :
    ∃ (E K : Type) (A : Shore E) (J : Join A A K),
      A.close.Good ∧ A.inside.length = 100*h+73 ∧ Witness J.graph J.seam h := by
  obtain ⟨L⟩ := Serial.exists_chain h
  obtain ⟨K,⟨J⟩⟩ := Join.exists_join L.good.regular L.good.regular
  have g := J.good L.good.regular L.good.regular L.good.2.2.2.2
    (fun _ m _ n => L.good.2.2.2.2 _ m _ (.tail _ n))
  have n := J.size
  rw [L.size] at n
  obtain ⟨M,m,_,opt⟩ := L.mirror_metric J
  let a := Duo.diag (start h L.b)
  let c := Duo.diag (goal h L.b)
  have w := opt a c (Nat.add_comm _ _)
  obtain ⟨s,t,d⟩ := marked h L.b
  have first : a.height = 0 := s
  have last : c.height = 3*2^h := t
  have val : a.dist c = 15*2^h-8 := by
    simp only [Duo.dist,first,last,gap,a,c,Duo.diag,Duo.height,s,t]; omega
  have pay : gap a.height c.height = 3*2^h := by simp [gap,first,last]
  rw [val,pay] at w
  have side : L.A.inside.length = 100*h+73 := by
    have u := L.size
    simp only [Shore.inside,Graph.order,Shore.close,List.length_cons,List.length_append] at u ⊢
    omega
  refine ⟨L.E,K,L.A,J,L.good,side,g,by omega,
    J.short L.good.regular L.good.regular L.limit L.limit L.exposed L.exposed,
    by rw [← side]; exact J.cut L.good.regular L.good.regular,
    M.tour a,M.tour c,M.legal _,M.legal _,?_,?_,w,?_⟩
  · rw [(m a).2.2,first]; rfl
  · rw [(m c).2.2,last]
    exact congrArg signal (Fin.ext (by simp [colour]))
  · intro e
    have each := Duo.rules.single_edge M (fun i => (m i).2.2) a c (Nat.add_comm _ _) e
    rw [val,first,last,full_turns] at each
    exact each

#print axioms exponential_seam
end Exchange.Seam
