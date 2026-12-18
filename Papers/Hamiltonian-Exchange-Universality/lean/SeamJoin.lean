import SeamRows

namespace Exchange.Seam
variable {E F K : Type} {A : Shore E} {B : Shore F}

/-- A partition of the vertices, with exactly the three specified edges
incident to vertices in both parts. -/
def Graph.Cut (G : Graph E) (p : Label → E) (m n : Nat) :=
  (∀ i j, p i = p j → i = j) ∧
    ∃ U V : Rows E, G.rows.Perm (U ++ V) ∧ U.length = m ∧ V.length = n ∧
      ∀ e, (e ∈ U.flatten ∧ e ∈ V.flatten) ↔ ∃ i, p i = e

/-- The two copies of the edge set meet *only* in the ordered port triple.
The second shore is turned over to preserve the bipartition. -/
structure Join (A : Shore E) (B : Shore F) (K : Type) where
  l : E → K
  r : F → K
  left : ∀ i j, l i = l j → i = j
  right : ∀ i j, r i = r j → i = j
  matchAt : ∀ i, l (A.port i) = r (B.port i)
  overlap : ∀ i j, l i = r j → ∃ t, A.port t = i ∧ B.port t = j
  all : ∀ k, (∃ i, l i = k) ∨ ∃ j, r j = k

namespace Join

theorem exists_join (a : A.close.Regular) (b : B.close.Regular) : ∃ K, Nonempty (Join A B K) := by
  classical
  let K := E ⊕ {f : F // f ∉ B.cap}
  let l : E → K := Sum.inl
  let r (j : F) : K := if h : j ∈ B.cap then
    l (A.port (List.mem_ofFn.mp h).choose) else .inr ⟨j,h⟩
  have agree (i) : l (A.port i) = r (B.port i) := by
    rw [show r (B.port i) = _ from dif_pos (B.mem_cap i)]
    rw [B.port_inj b _ _ (List.mem_ofFn.mp (B.mem_cap i)).choose_spec]
  have overlap (i j) (eq : l i = r j) : ∃ t, A.port t = i ∧ B.port t = j := by
    by_cases m : j ∈ B.cap
    · rw [show r j = _ from dif_pos m] at eq
      exact ⟨_,Sum.inl.inj eq.symm,(List.mem_ofFn.mp m).choose_spec⟩
    · rw [show r j = _ from dif_neg m] at eq
      contradiction
  refine ⟨K,⟨⟨l,r,fun _ _ => Sum.inl.inj,?_,agree,overlap,?_⟩⟩⟩
  · intro i j eq
    by_cases m : i ∈ B.cap
    · obtain ⟨s,rfl⟩ := List.mem_ofFn.mp m
      obtain ⟨t,u,v⟩ := overlap _ _ ((agree s).trans eq)
      rw [A.port_inj a _ _ u] at v
      exact v
    by_cases n : j ∈ B.cap
    · obtain ⟨s,rfl⟩ := List.mem_ofFn.mp n
      obtain ⟨t,_,v⟩ := overlap _ _ ((agree s).trans eq.symm)
      exact (m (v ▸ B.mem_cap t)).elim
    simp [r,m,n] at eq
    exact congrArg Subtype.val (Sum.inr.inj eq)
  · rintro (i|⟨j,h⟩)
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨j,by simp [r,h]⟩

variable (J : Join A B K)

def flip : Join B A K where
  l := J.r
  r := J.l
  left := J.right
  right := J.left
  matchAt i := (J.matchAt i).symm
  overlap i j e := by
    obtain ⟨t,h,g⟩ := J.overlap j i e.symm
    exact ⟨t,g,h⟩
  all i := (J.all i).symm

def white := rowsMap J.l A.white ++ rowsMap J.r B.black
def graph : Graph K := ⟨J.white,J.flip.white⟩
def seam := J.l ∘ A.port
def wires (u : List E) (v : List F) := u.map J.l ++ v.map J.r

theorem size : J.graph.order + 2 = A.close.order + B.close.order := by
  simp only [Graph.order,graph,white,flip,rowsMap,Shore.close,List.length_append,List.length_map,
    List.length_cons]
  omega

theorem ext {x y : Mask K} (a : x ∘ J.l = y ∘ J.l) (b : x ∘ J.r = y ∘ J.r) : x = y := by
  funext k
  rcases J.all k with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact congrFun a i
  · exact congrFun b j

theorem paste (x : Mask E) (y : Mask F) (h : x ∘ A.port = y ∘ B.port) :
    ∃ z : Mask K, z ∘ J.l = x ∧ z ∘ J.r = y := by
  classical
  let z (k) := decide ((∃ i, J.l i = k ∧ x i = true) ∨ ∃ j, J.r j = k ∧ y j = true)
  refine ⟨z,?_,?_⟩
  · funext i
    rw [Bool.eq_iff_iff,Function.comp_apply]
    simp only [z,decide_eq_true_eq]
    constructor
    · rintro (⟨j,e,hj⟩ | ⟨j,e,hj⟩)
      · exact J.left _ _ e ▸ hj
      · obtain ⟨t,rfl,rfl⟩ := J.overlap _ _ e.symm
        exact (congrFun h t).trans hj
    · exact fun g => .inl ⟨i,rfl,g⟩
  · funext i
    rw [Bool.eq_iff_iff,Function.comp_apply]
    simp only [z,decide_eq_true_eq]
    constructor
    · rintro (⟨j,e,hj⟩ | ⟨j,e,hj⟩)
      · obtain ⟨t,rfl,rfl⟩ := J.overlap _ _ e
        exact (congrFun h t).symm.trans hj
      · exact J.right _ _ e ▸ hj
    · exact fun g => .inr ⟨i,rfl,g⟩

variable (a : A.close.Regular) (b : B.close.Regular)
include a b

theorem cut : J.graph.Cut J.seam A.inside.length B.inside.length := by
  refine ⟨fun _ _ eq => A.port_inj a _ _ (J.left _ _ eq),
    rowsMap J.l A.inside,rowsMap J.r B.inside,?_,by simp [rowsMap],by simp [rowsMap],?_⟩
  · simp only [Graph.rows,graph,white,flip,Shore.inside,rowsMap,List.map_append,List.append_assoc]
    apply List.Perm.append_left
    exact (List.perm_append_comm.append_left _).trans
      ((List.perm_append_comm_assoc _ _ _).trans (List.perm_append_comm.append_left _))
  · intro e
    simp only [rowsMap,← List.map_flatten,List.mem_map]
    constructor
    · rintro ⟨⟨u,_,rfl⟩,v,_,eq⟩
      obtain ⟨i,rfl,_⟩ := J.overlap _ _ eq.symm
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      have mem {I : Type} (D : Shore I) (h : D.close.Regular) :
          D.port i ∈ D.inside.flatten := by
        rw [Shore.inside,List.flatten_append]
        exact List.mem_append_left _ (h.1.2 _)
      exact ⟨⟨_,mem A a,rfl⟩,_,mem B b,(J.matchAt i).symm⟩

private theorem white_ok : cover J.white ∧ triples J.white := by
  constructor
  · unfold white rowsMap cover
    rw [List.flatten_append,← List.map_flatten,← List.map_flatten]
    constructor
    · apply nodup_append (nodup_map J.left a.1.1) (nodup_map J.right (cover_tail b.2.1))
      intro u h g
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,m,e⟩ := List.mem_map.mp g
      obtain ⟨t,_,rfl⟩ := J.overlap _ _ e.symm
      exact cap_away b.2.1 _ (B.mem_cap t) m
    · intro k
      rcases J.all k with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem (a.1.2 i))
      · have m : j ∈ B.cap ++ B.black.flatten := b.2.1.2 j
        rcases List.mem_append.mp m with t|t
        · obtain ⟨u,rfl⟩ := List.mem_ofFn.mp t
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_,a.1.2 _,J.matchAt u⟩)
        · exact List.mem_append_right _ (List.mem_map_of_mem t)
  · simp only [triples,white,rowsMap,List.forall_mem_append,List.forall_mem_map,List.length_map]
    exact ⟨a.2.2.1,fun r m => b.2.2.2 r (.tail _ m)⟩

omit a b in
private theorem across (sa : simple A.white (A.cap :: A.black))
    {x y} (m : x ∈ A.white) (_n : y ∈ B.white) :
    thin (x.map J.l) (y.map J.r) := by
  have lift {i} (h : J.l i ∈ y.map J.r) : i ∈ A.cap := by
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    obtain ⟨t,rfl,_⟩ := J.overlap _ _ e.symm
    exact A.mem_cap t
  intro i u j v h g
  obtain ⟨i,ui,rfl⟩ := List.mem_map.mp u
  obtain ⟨j,vj,rfl⟩ := List.mem_map.mp v
  exact congrArg J.l (sa x m _ (.head _) i ui j vj (lift h) (lift g))

/-- Only one side needs simplicity at the removed cap. This allows the
two parallel cap edges of the cable adapter, never of the finished graph. -/
theorem good (sa : simple A.white (A.cap :: A.black)) (sb : simple B.white B.black) :
    J.graph.Good := by
  obtain ⟨u,v⟩ := J.white_ok a b
  obtain ⟨p,q⟩ := J.flip.white_ok b a
  refine ⟨u,p,v,q,?_⟩
  simp only [simple,graph,white,flip,rowsMap,List.forall_mem_append,List.forall_mem_map]
  constructor
  · intro x m
    exact ⟨fun y n => J.across sa m n,
      fun y n => thin_map J.left (sa x m y (.tail _ n))⟩
  · intro x m
    constructor
    · exact fun y n => thin_map J.right (sb y n x m).symm
    · intro y n i h j _ t _
      obtain ⟨e,k,rfl⟩ := List.mem_map.mp h
      obtain ⟨f,_,eq⟩ := List.mem_map.mp t
      obtain ⟨w,_,rfl⟩ := J.overlap _ _ eq
      exact (cap_away b.2.1 _ (B.mem_cap w) (List.mem_flatten.mpr ⟨_,m,k⟩)).elim

theorem degree (x : Mask K) : deg J.graph.rows x ↔
    deg A.close.rows (x ∘ J.l) ∧ deg B.close.rows (x ∘ J.r) := by
  rw [A.close_deg a,B.close_deg b]
  simp only [Graph.rows,graph,white,flip,Shore.inside,deg_append,deg_map]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩⟩

theorem parity (x : Mask K) : even J.graph.rows x ↔
    even A.close.rows (x ∘ J.l) ∧ even B.close.rows (x ∘ J.r) := by
  rw [A.close_even a,B.close_even b]
  simp only [Graph.rows,graph,white,flip,Shore.inside,even_append,even_map]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩⟩

omit a b in
private theorem zero {x : Mask K} (l : empty (x ∘ J.l)) (r : empty (x ∘ J.r)) : empty x := by
  intro k
  rcases J.all k with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact l _
  · exact r _

/-- An even subset on one shore uses either no seam edge or the same two
as the whole circuit. In the latter case extend by the whole opposite side. -/
private theorem minimal {x : Mask K} (hx : J.graph.Circuit x)
    (y : Mask E) (s : sub y (x ∘ J.l)) (e : even A.close.rows y) :
    empty y ∨ y = x ∘ J.l ∧ (empty (y ∘ A.port) → empty (x ∘ J.r)) := by
  obtain ⟨hl,hr⟩ := (J.parity a b x).mp hx.2.1
  have lift (w : Mask F) (hw : even B.close.rows w) (sw : sub w (x ∘ J.r))
      (eq : y ∘ A.port = w ∘ B.port) : empty y ∨ y = x ∘ J.l ∧ w = x ∘ J.r := by
    obtain ⟨z,l,r⟩ := J.paste y w eq
    have ez := (J.parity a b z).mpr (by rw [l,r]; exact ⟨e,hw⟩)
    have sz : sub z x := by
      intro k
      rcases J.all k with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact (show sub (z ∘ J.l) (x ∘ J.l) from l.symm ▸ s) i
      · exact (show sub (z ∘ J.r) (x ∘ J.r) from r.symm ▸ sw) j
    rcases hx.2.2 z sz ez with h|rfl
    · exact .inl (by rw [← l]; exact fun i => h _)
    · exact .inr ⟨l.symm,r.symm⟩
  by_cases h : empty (y ∘ A.port)
  · rcases lift blank (blank_even _) (by simp [sub,blank]) (funext h) with z|⟨g,r⟩
    · exact .inl z
    · exact .inr ⟨g,fun _ => by rw [← r]; exact fun _ => rfl⟩
  · have m := cap_sub (by simp [Shore.cap]) (hl _ A.cap_in) (e _ A.cap_in) s
    have p := m.resolve_left (fun g => h (fun i => g _ (A.mem_cap i)))
    have eq : y ∘ A.port = x ∘ J.r ∘ B.port := by
      funext i
      exact (p _ (A.mem_cap i)).trans (congrArg x (J.matchAt i))
    exact (lift _ hr (fun _ => id) eq).imp_right (fun v => ⟨v.1,fun t => (h t).elim⟩)

theorem circuit (x : Mask K) (ex : even J.graph.rows x) :
    J.graph.Circuit x ↔
    (A.close.Circuit (x ∘ J.l) ∧ empty (x ∘ J.r)) ∨
    (empty (x ∘ J.l) ∧ B.close.Circuit (x ∘ J.r)) ∨
    (A.close.Circuit (x ∘ J.l) ∧ B.close.Circuit (x ∘ J.r) ∧ ¬empty (x ∘ J.seam)) := by
  obtain ⟨l,r⟩ := (J.parity a b x).mp ex
  constructor
  · intro h
    have lc (g : ¬empty (x ∘ J.l)) : A.close.Circuit (x ∘ J.l) :=
      ⟨g,l,fun y s e => (J.minimal a b h y s e).imp_right And.left⟩
    have rev : J.flip.graph.Circuit x := by
      have same (z) : even J.flip.graph.rows z ↔ even J.graph.rows z := by
        rw [J.flip.parity b a,J.parity a b]; exact and_comm
      exact ⟨h.1,(same _).mpr ex,fun y s e => h.2.2 y s ((same _).mp e)⟩
    have rc (g : ¬empty (x ∘ J.r)) : B.close.Circuit (x ∘ J.r) :=
      ⟨g,r,fun y s e => (J.flip.minimal b a rev y s e).imp_right And.left⟩
    by_cases el : empty (x ∘ J.l)
    · exact .inr (.inl ⟨el,rc fun er => h.1 (J.zero el er)⟩)
    by_cases er : empty (x ∘ J.r)
    · exact .inl ⟨lc el,er⟩
    have both := (J.minimal a b h _ (fun _ => id) l).resolve_left el
    exact .inr (.inr ⟨lc el,rc er,fun t => er (both.2 t)⟩)
  · intro g
    refine ⟨?_,ex,?_⟩
    · intro h
      rcases g with ⟨p,_⟩|⟨_,p⟩|⟨p,_,_⟩ <;> exact p.1 (fun i => h _)
    intro y s e
    obtain ⟨u,v⟩ := (J.parity a b y).mp e
    have small {I : Type} {z w : Mask I} (k : sub z w) (h : empty w) : empty z := by
      intro i
      exact Bool.eq_false_iff.mpr fun t => Bool.noConfusion ((k i t).symm.trans (h i))
    have sl : sub (y ∘ J.l) (x ∘ J.l) := fun i => s _
    have sr : sub (y ∘ J.r) (x ∘ J.r) := fun i => s _
    rcases g with ⟨p,q⟩|⟨p,q⟩|⟨p,q,d⟩
    · rcases p.2.2 _ sl u with z|z
      · exact .inl (J.zero z (small sr q))
      · exact .inr (J.ext z (funext fun i => ((small sr q) i).trans (q i).symm))
    · rcases q.2.2 _ sr v with z|z
      · exact .inl (J.zero (small sl p) z)
      · exact .inr (J.ext (funext fun i => ((small sl p) i).trans (p i).symm) z)
    · rcases p.2.2 _ sl u with hl|hl <;> rcases q.2.2 _ sr v with hr|hr
      · exact .inl (J.zero hl hr)
      · exact (d fun i => ((congrArg x (J.matchAt i)).trans
          (congrFun hr (B.port i)).symm).trans ((congrArg y (J.matchAt i)).symm.trans (hl _))).elim
      · exact (d fun i => (congrFun hl (A.port i)).symm.trans
          ((congrArg y (J.matchAt i)).trans (hr _))).elim
      · exact .inr (J.ext hl hr)

theorem tour (u v) (x : Mask K) : J.graph.Tour (J.wires u v) x ↔
    A.close.Tour u (x ∘ J.l) ∧ B.close.Tour v (x ∘ J.r) := by
  have req : keeps (J.wires u v) x ↔ keeps u (x ∘ J.l) ∧ keeps v (x ∘ J.r) := by
    simp only [keeps,wires,List.forall_mem_append,List.forall_mem_map,Function.comp_apply]
  have hit (g : deg A.close.rows (x ∘ J.l)) : ¬empty (x ∘ J.seam) := by
    intro h
    have z : A.cap.countP (x ∘ J.l) = 0 := List.countP_eq_zero.mpr (by
      intro e m; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
      exact Bool.eq_false_iff.mp (h i))
    have := g _ A.cap_in
    omega
  constructor
  · rintro ⟨f,d,c⟩
    obtain ⟨l,r⟩ := (J.degree a b x).mp d
    obtain ⟨m,n⟩ := req.mp f
    rcases (J.circuit a b x c.2.1).mp c with ⟨_,z⟩|⟨z,_⟩|⟨p,q,_⟩
    · exact (hit l fun i => (congrArg x (J.matchAt i)).trans (z _)).elim
    · exact (hit l fun i => z _).elim
    · exact ⟨⟨m,l,p⟩,n,r,q⟩
  · rintro ⟨⟨m,l,p⟩,n,r,q⟩
    have d := (J.degree a b x).mpr ⟨l,r⟩
    exact ⟨req.mpr ⟨m,n⟩,d,(J.circuit a b x (deg_even d)).mpr (.inr (.inr ⟨p,q,hit l⟩))⟩

theorem move {x y : Mask K} (dx : deg J.graph.rows x) (dy : deg J.graph.rows y) :
    J.graph.move x y ↔
    (A.close.move (x ∘ J.l) (y ∘ J.l) ∧ x ∘ J.r = y ∘ J.r) ∨
    (x ∘ J.l = y ∘ J.l ∧ B.close.move (x ∘ J.r) (y ∘ J.r)) ∨
    (A.close.move (x ∘ J.l) (y ∘ J.l) ∧ B.close.move (x ∘ J.r) (y ∘ J.r) ∧
      x ∘ J.seam ≠ y ∘ J.seam) := by
  simp only [Graph.move,J.circuit a b _ (diff_even dx dy),Ne,← diff_empty]
  rfl

#print axioms exists_join
#print axioms cut
#print axioms good
#print axioms circuit
#print axioms tour
#print axioms move
end Join
end Exchange.Seam
