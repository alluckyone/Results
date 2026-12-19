import SeamLengths

namespace Exchange.Seam.Cable
variable {E K X : Type} {G : Graph E} {ws : List E} {R : X → X → Prop}
    {A : Shore E}

private theorem forced (z) (h : adapter.close.Tour [] z) : z (adapter.port 2) = true := by
  obtain ⟨i,rfl⟩ := atlas.onto z h
  exact (congrFun (cap_label i) 2).trans
    ((by decide : ∀ j : Fin 2, signal (label j) 2 = true) i.1)

private theorem free (J : Join A adapter K) (a : A.close.Regular) (z) :
    J.graph.Tour (ws.map J.l) z ↔
      A.close.Tour (A.port 2 :: ws) (z ∘ J.l) ∧ adapter.close.Tour [] (z ∘ J.r) := by
  have rule := J.tour a reg ws [] z
  simp only [Join.wires,List.map_nil,List.append_nil] at rule
  rw [rule]
  constructor
  · rintro ⟨⟨k,d,c⟩,t⟩
    have p : (z ∘ J.l) (A.port 2) = true := (congrArg z (J.matchAt 2)).trans (forced _ t)
    exact ⟨⟨List.forall_mem_cons.mpr ⟨p,k⟩,d,c⟩,t⟩
  · exact fun ⟨⟨k,d,c⟩,t⟩ => ⟨⟨(List.forall_mem_cons.mp k).2,d,c⟩,t⟩

private theorem small_join (J : Join A adapter K) (a : A.close.Regular)
    (h : A.close.Short (A.port 2 :: ws) 8) : J.graph.Short (ws.map J.l) 8 := by
  intro x y s t m
  obtain ⟨sl,sr⟩ := (free J a x).mp s
  obtain ⟨tl,tr⟩ := (free J a y).mp t
  rcases J.lengths a reg s.2.1 t.2.1 m with ⟨f,_,d⟩|⟨_,g,d⟩|⟨f,g,_,v,d⟩
  · rw [d]; exact h _ _ sl tl f
  · have := (small _ _ sr tr g).1; omega
  · have eq := (small _ _ sr tr g).2 v
    have := h _ _ sl tl f
    omega

private theorem two (x : Mask Label) (a : x 2 = true)
    (h : [0,1,2].countP x = 2) : ∃ i, x = signal (label i) := by
  have p : x 0 = true ∧ x 1 = false ∨ x 0 = false ∧ x 1 = true := by
    by_cases u : x 0 = true <;> by_cases v : x 1 = true <;>
      simp [List.countP_cons,a,u,v] at h ⊢
  rcases p with ⟨l,r⟩|⟨l,r⟩
  · refine ⟨1,funext ?_⟩
    intro i
    have alt : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases alt with rfl|rfl|rfl
    · exact l
    · exact r
    · exact a
  · refine ⟨0,funext ?_⟩
    intro i
    have alt : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases alt with rfl|rfl|rfl
    · exact l
    · exact r
    · exact a

theorem signal_index (i j) : signal (label i) = signal (label j) ↔ i = j := by
  simp only [signal_eq,Fin.ext_iff,label]

private theorem sync (u : X → Fin 2) (x y : X) (i j : Phase) :
    Sync (R x y) (step (u x,i) (u y,j)) (x = y) ((u x,i) = (u y,j))
      (signal (label (u x)) ≠ signal (label (u y))) ↔ Cart R (· ≠ ·) (x,i) (y,j) := by
  simp only [Sync,Cart,step,Prod.mk.injEq,Ne,signal_index]
  by_cases eq : u x = u y
  · simp [eq]
  · have d : x ≠ y := fun e => eq (congrArg u e)
    simp [eq,d]

/-- Vertex 3 of the cable sees all three omissions within one four-path clique. -/
def tap := pin (4 : Fin 12) 8 10
def tag (i : Phase) : Label := if i = 0 then 2 else if i = 1 then 1 else 0
def pick (i : Label) : Phase := if i = 0 then 2 else if i = 1 then 1 else 0

theorem tap_label (i : Index) : atlas.tour i ∘ tap = signal (tag i.2) := by
  exact funext (show ∀ j, Check.read (code i) (tap j) = signal (tag i.2) j from
    (by revert i; simp only [Prod.forall]; decide +kernel))

def Tap (D : Graph E) (b : Box) (t : X × b.V → Mask E) :=
  ∃ (p : Label → E) (read : b.V → Label) (choose : Label → b.V),
    List.ofFn p ∈ D.white ∧ D.Through p ∧ (∀ x, t x ∘ p = signal (read x.2)) ∧
      (∀ i, read (choose i) = i) ∧ ∀ i j, i ≠ j → b.edge (choose i) (choose j)

theorem Tap.perm {H : Graph E} {b : Box} {t : X × b.V → Mask E} (k : Tap G b t)
    (a : H.Regular) (g : G.Regular) (u : H.rows.Perm G.rows) (w : H.white = G.white) : Tap H b t := by
  obtain ⟨p,r,c,m,d,v⟩ := k
  exact ⟨p,r,c,w.symm ▸ m,d.perm a g u,v⟩

private theorem fixed_path (J : Join A adapter K) {x y} {i j : Fin 2}
    (l : x ∘ J.r = atlas.tour (i,0)) (r : y ∘ J.r = atlas.tour (j,0)) :
    J.graph.length x y = A.close.length (x ∘ J.l) (y ∘ J.l) := by
  have eq : ∀ a b : Fin 2, adapter.cap.countP (diff (atlas.tour (a,0)) (atlas.tour (b,0))) =
      adapter.close.length (atlas.tour (a,0)) (atlas.tour (b,0)) := by decide +kernel
  have u := J.length_sum reg x y
  rw [l,r,eq] at u
  exact Nat.add_right_cancel u

/-- Two-component witnesses lift with the same fixed cable choices as
the tours next to them. No projection assumption on disconnected factors. -/
def Lift {H : Graph K} {vs : List K} {Y} {S : Y → Y → Prop}
    (M : Atlas G ws X R) (N : Atlas H vs Y S) (f : E → K) (i : X → Y) :=
  (∀ x y, H.length (N.tour (i x)) (N.tour (i y)) = G.length (M.tour x) (M.tour y)) ∧
  ∀ m, keeps ws m → G.Two m → ∃ n, keeps vs n ∧ H.Two n ∧ n ∘ f = m ∧
    ∀ x, G.move (M.tour x) m → H.move (N.tour (i x)) n ∧
      H.length (N.tour (i x)) n = G.length (M.tour x) m

private theorem exposed {m : Mask E} (a : m (A.port 2) = true) (d : deg A.close.rows m) :
    ∃ t, m ∘ A.port = signal (label t) := by
  apply two _ a
  have c := d _ A.cap_in
  change (([0,1,2] : List Label).map A.port).countP m = 2 at c
  rwa [List.countP_map] at c

theorem attach (J : Join A adapter K) (a : A.close.Regular)
    (M : Atlas A.close (A.port 2 :: ws) X R) :
    ∃ N : Atlas J.graph (ws.map J.l) (X × Phase) (Cart R (· ≠ ·)),
      (∀ i, N.tour i ∘ J.l = M.tour i.1) ∧
      (∀ i, N.tour i ∘ (J.r ∘ tap) = signal (tag i.2)) ∧ Lift M N J.l (fun i => (i,0)) := by
  obtain ⟨u,h⟩ := Classical.axiomOfChoice fun i =>
    exposed (A := A) ((M.legal i).1 _ (.head _)) (M.legal i).2.1
  let r (i : X × Phase) : Index := (u i.1,i.2)
  have agree (i : X × Phase) : M.tour i.1 ∘ A.port = atlas.tour (r i) ∘ adapter.port :=
    (h _).trans (cap_label (r i)).symm
  have allPairs (x y) (eq : M.tour x ∘ A.port = atlas.tour y ∘ adapter.port) :
      ∃ i : X × Phase, i.1 = x ∧ r i = y := by
    rw [h,cap_label,signal_index] at eq
    exact ⟨(x,y.2),rfl,Prod.ext eq rfl⟩
  have unique (i j : X × Phase) (a : i.1 = j.1) (b : r i = r j) : i = j :=
    Prod.ext a (congrArg (fun z : Index => z.2) b)
  obtain ⟨N,e⟩ := J.combine (T := Cart R (· ≠ ·)) M atlas a reg (free J a)
    Prod.fst r agree allPairs unique (by
      rintro ⟨x,i⟩ ⟨y,j⟩
      rw [h,h]
      exact sync u x y i j)
  refine ⟨N,fun i => (e i).1,
    fun i => (congrArg (· ∘ tap) (e i).2).trans (tap_label _),?_,?_⟩
  · intro x y
    rw [fixed_path J (e (x,0)).2 (e (y,0)).2,(e _).1,(e _).1]
  intro m k d
  obtain ⟨v,q⟩ := exposed (A := A) (k _ (.head _)) d.1
  obtain ⟨n,l,t⟩ := J.paste _ _ (q.trans (cap_label (v,0)).symm)
  have two' := J.two a reg (m := n) (by rw [l]; exact d)
    (by rw [t]; exact atlas.legal _)
  refine ⟨n,?_,two',l,?_⟩
  · intro i w
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp w
    exact (congrFun l j).trans (k j (.tail _ b))
  · intro i f
    refine ⟨?_,by rw [fixed_path J (e (i,0)).2 t,(e _).1,l]⟩
    rw [J.move a reg (N.legal _).2.1 two'.1,(e _).1,(e _).2,l,t]
    by_cases eq : u i = v
    · exact .inl ⟨f,congrArg atlas.tour (Prod.ext eq rfl)⟩
    · refine .inr (.inr ⟨f,(atlas.adj _ _).mpr (.inl ⟨eq,rfl⟩),?_⟩)
      intro same
      have s : M.tour i ∘ A.port = m ∘ A.port :=
        (congrArg (· ∘ A.port) (e (i,0)).1.symm).trans
          (same.trans (congrArg (· ∘ A.port) l))
      rw [h,q,signal_index] at s
      exact eq s

/-- Each marked wire ends in its own black row, listed last in that row. -/
def marked (D : Graph E) (u : List E) :=
  u.Nodup ∧ ∀ w ∈ u, ∃ r ∈ D.black, r.getLast? = some w

private theorem wire (g : G.Good) {w : E} (d : marked G (w::ws)) :
    ∃ i j, [i,j,w] ∈ G.black := by
  obtain ⟨r,m,k⟩ := d.2 w (.head _)
  have t := g.2.2.2.1 r m
  match r with
  | [i,j,x] =>
    have eq : x = w := Option.some.inj k
    exact ⟨i,j,eq ▸ m⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at t

/-- Expand the designated wires, retaining every original white row and
every black row not meeting them. No forced edge constraint remains. -/
theorem expand (g : G.Good) (d : marked G ws) (short : G.Short ws 8) (M : Atlas G ws X R) :
    ∃ (F : Type) (H : Graph F) (f : E → F) (b : Box), H.Good ∧
      H.order = G.order + 6*ws.length ∧ b.width = ws.length ∧ H.Short [] 8 ∧
      (∀ r ∈ G.white, r.map f ∈ H.white) ∧
      (∀ r ∈ G.black, (∀ w ∈ ws, w ∉ r) → r.map f ∈ H.black) ∧
      ∃ N : Atlas H [] (X × b.V) (Cart R b.edge),
        (∀ x z, N.tour (x,z) ∘ f = M.tour x) ∧ Lift M N f (fun x => (x,b.low)) ∧
          (ws ≠ [] → Tap H b N.tour) := by
  generalize len : ws.length = k
  induction k generalizing E X with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    let N : Atlas G [] (X × Box.point.V) (Cart R Box.point.edge) :=
      M.reindex Prod.fst (fun i => (i,())) (by rintro ⟨x,⟨⟩⟩; rfl) (fun _ => rfl)
        (by rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩; simp [Cart,Box.edge])
    exact ⟨E,G,id,.point,g,by simp,rfl,short,by simp,by simp,N,fun _ _ => rfl,
      ⟨fun _ _ => rfl,fun m k d => ⟨m,k,d,rfl,fun _ h => ⟨h,rfl⟩⟩⟩,fun ne => (ne rfl).elim⟩
  | succ k ih =>
    obtain _|⟨w,ws⟩ := ws
    · contradiction
    obtain ⟨i,j,m⟩ := wire g d
    obtain ⟨rest,a,p,ord,keep⟩ := Graph.uncap (p := pin i j w) g m
    let A : Shore E := ⟨G.white,rest,pin i j w⟩
    obtain ⟨K,⟨J⟩⟩ := Join.exists_join a.regular reg
    have ok := J.good a.regular reg a.2.2.2.2 inside
    have marked' : marked J.graph (ws.map J.l) := by
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp d.1
      refine ⟨nodup_map J.left nd,?_⟩
      intro v n
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp n
      obtain ⟨r,l,e⟩ := d.2 t (.tail _ ht)
      have ne : r ≠ List.ofFn (pin i j w) := by
        intro eq
        rw [eq] at e
        exact fresh ((show w = t from Option.some.inj e).symm ▸ ht)
      exact ⟨_,J.black_in (keep _ l ne),by rw [List.getLast?_map,e]; rfl⟩
    obtain ⟨L,q,observe,lift⟩ := attach (A := A) (ws := ws) J a.regular (M.perm p)
    have bound := small_join (ws := ws) J a.regular (short.perm a.regular g.regular p)
    obtain ⟨F,H,f,b,u,v,s,lim,white,black,T,t,lift',_⟩ :=
      ih ok marked' bound L (by simpa using len)
    obtain ⟨N,z⟩ := b.group T
    have size := J.size
    rw [ord,show adapter.close.order = 8 from rfl] at size
    refine ⟨F,H,f ∘ J.l,.prod .four b,u,by omega,
      by simp only [Box.width,s]; omega,lim,?_,?_,N,?_,⟨?_,?_⟩,?_⟩
    · intro r m
      rw [← List.map_map]
      exact white _ (J.white_in m)
    · intro r m avoid
      have ne : r ≠ List.ofFn (pin i j w) := fun e =>
        avoid w (.head _) (by rw [e,pin_list]; simp)
      rw [← List.map_map]
      apply black _ (J.black_in (keep _ m ne))
      intro y hy my
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
      obtain ⟨l',hl',eq⟩ := List.mem_map.mp my
      exact avoid l (.tail _ hl) (J.left _ _ eq ▸ hl')
    · rintro x ⟨y,b'⟩
      rw [z]
      exact (congrArg (· ∘ J.l) (t (x,y) b')).trans (q _)
    · intro x y
      change H.length (N.tour (x,0,b.low)) (N.tour (y,0,b.low)) = _
      rw [z,z,lift'.1,lift.1,Graph.length_perm a.regular g.regular p]
      rfl
    · intro m k d
      obtain ⟨n,k',d',left,a'⟩ := lift.2 m k ((Graph.two_perm p _).mpr d)
      obtain ⟨w',k'',d'',right,a''⟩ := lift'.2 n k' d'
      refine ⟨w',k'',d'',(congrArg (· ∘ J.l) right).trans left,?_⟩
      intro x hx
      obtain ⟨m1,n1⟩ := a' _ ((Graph.circuit_perm p _).mpr hx)
      obtain ⟨m2,n2⟩ := a'' _ m1
      change H.move (N.tour (x,0,b.low)) w' ∧ H.length (N.tour (x,0,b.low)) w' = _
      rw [z]
      exact ⟨m2,n2.trans (n1.trans (Graph.length_perm a.regular g.regular p _ _))⟩
    · intro _
      refine ⟨f ∘ (J.r ∘ tap),fun y => tag y.1,fun i => (pick i,b.low),?_,lim.through,?_,?_,?_⟩
      · rw [Join.mapPort,Join.mapPort]
        exact white _ (J.flip.black_in (by decide))
      · rintro ⟨x,y,c⟩
        rw [z]
        exact (congrArg (· ∘ (J.r ∘ tap)) (t (x,y) c)).trans (observe _)
      · exact (by decide : ∀ i, tag (pick i) = i)
      · intro i j ne
        exact .inl ⟨(by decide : ∀ i j, i ≠ j → pick i ≠ pick j) i j ne,rfl⟩

theorem driver_marked : marked Driver.g Driver.wires := by unfold marked; decide +kernel
theorem rotor_marked : marked Rotor.g Rotor.wires := by unfold marked; decide +kernel

#print axioms tap_label
#print axioms attach
#print axioms expand
end Exchange.Seam.Cable
