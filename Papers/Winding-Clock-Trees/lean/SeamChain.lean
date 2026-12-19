import SeamCable

namespace Exchange.Seam

abbrev Place (h : Nat) (b : Box) := State h × b.V
def step (h : Nat) (b : Box) := Cart (motion h) b.edge
def level {h : Nat} {b : Box} (x : Place h b) := rank h x.1
def start (n) (c : Box) : Place n c := (initial n,c.low)
def goal (n) (c : Box) : Place n c := (target n,c.low)

/-- The closed shore is a simple cubic graph; the label is read at its
distinguished vertex. The tour predicate has no compulsory edges. -/
structure Serial (h : Nat) where
  E : Type
  A : Shore E
  b : Box
  good : A.close.Good
  size : A.close.order = 74 + 100*h
  width : b.width = 9 + 12*h
  limit : A.close.Short [] 14
  exposed : A.close.Through A.port
  M : Atlas A.close [] (Place h b) (step h b)
  read : ∀ i, M.tour i ∘ A.port = signal (colour (level i))
  short : A.close.Shortcut A.port (M.tour (start h b)) (M.tour (goal h b))
  tap : Cable.Tap A.close b M.tour

structure Doubler where
  E : Type
  A : Shore E
  b : Box
  out : Label → E
  mid : Label → E
  good : A.close.Good
  size : A.close.order = 102
  width : b.width = 12
  limit : A.close.Short [] 8
  row : List.ofFn out ∈ A.white
  midRow : List.ofFn mid ∈ A.white
  M : Atlas A.close [] (Ring × b.V) (Cart tick b.edge)
  input : ∀ i, M.tour i ∘ A.port = signal i.1.1
  output : ∀ i, M.tour i ∘ out = signal (Seam.output i.1)
  middle : ∀ i, M.tour i ∘ mid = signal (Rotor.middle i.1)
  bypass : A.close.Shortcut out (M.tour ((1,0),b.low)) (M.tour ((2,2),b.low)) 2

theorem driver : Nonempty (Serial 0) := by
  obtain ⟨E,G,f,b,g,n,d,lim,_,black,M,t,lift,tap⟩ :=
    Cable.expand Driver.good Cable.driver_marked Driver.small Driver.atlas
  have m : List.ofFn (f ∘ Driver.out) ∈ G.black := by
    rw [Join.mapPort]
    exact black _ (by decide) (by decide)
  obtain ⟨rest,a,p,ord,_⟩ := Graph.uncap g m
  have size := lim.perm a.regular g.regular p
  refine ⟨⟨E,⟨G.white,rest,f ∘ Driver.out⟩,b,a,ord.trans (n.trans rfl),
    d,size.fourteen,size.through,M.perm p,?_,?_,(tap (by decide)).perm a.regular g.regular p rfl⟩⟩
  · rintro ⟨x,z⟩
    exact (congrArg (· ∘ Driver.out) (t x z)).trans (Driver.out_label x)
  · obtain ⟨w,u,q,r,s⟩ := Driver.bypass
    obtain ⟨z,_,c,h,v⟩ := lift.2 _ w u
    obtain ⟨l,x⟩ := v _ r
    obtain ⟨k,y⟩ := v _ s
    obtain ⟨i,j,o⟩ := Driver.lengths
    exact (Graph.shortcut_perm a.regular g.regular p _ _ _).mpr
      ⟨z,c,(congrArg (· ∘ Driver.out) h).trans q,l,k,x.trans i,y.trans j,(lift.1 0 5).trans o⟩

theorem doubler : Nonempty Doubler := by
  obtain ⟨E,G,f,b,g,n,d,lim,white,black,M,t,lift,_⟩ :=
    Cable.expand Rotor.good Cable.rotor_marked Rotor.small Rotor.atlas
  have m : List.ofFn (f ∘ Rotor.inp) ∈ G.turn.black := by
    rw [Join.mapPort]
    exact white _ (by decide)
  have o : List.ofFn (f ∘ Rotor.out) ∈ G.turn.white := by
    rw [Join.mapPort]
    exact black _ (by decide) (by decide)
  have z : List.ofFn (f ∘ Rotor.mid) ∈ G.turn.white := by
    rw [Join.mapPort]
    exact black _ (by decide) (by decide)
  obtain ⟨rest,a,p,ord,_⟩ := Graph.uncap (Graph.turned g) m
  have ord' : G.turn.order = G.order := Nat.add_comm _ _
  have perm : G.turn.rows.Perm G.rows := List.perm_append_comm
  refine ⟨⟨E,⟨G.turn.white,rest,f ∘ Rotor.inp⟩,b,f ∘ Rotor.out,f ∘ Rotor.mid,a,
    ord.trans (ord'.trans (n.trans rfl)),d,lim.perm a.regular g.regular (p.trans perm),
    o,z,M.perm (p.trans perm),?_,?_,?_,?_⟩⟩
  · rintro ⟨i,z⟩
    exact (congrArg (· ∘ Rotor.inp) (t i z)).trans (Rotor.in_label i)
  · rintro ⟨i,z⟩
    exact (congrArg (· ∘ Rotor.out) (t i z)).trans (Rotor.out_label i)
  · rintro ⟨i,z⟩
    exact (congrArg (· ∘ Rotor.mid) (t i z)).trans (Rotor.mid_label i)
  · obtain ⟨w,u,q,r,s,i,j,o⟩ := Rotor.bypass
    obtain ⟨y,_,c,h,v⟩ := lift.2 _ w u
    obtain ⟨l,x⟩ := v _ r
    obtain ⟨k,z⟩ := v _ s
    exact (Graph.shortcut_perm a.regular g.regular (p.trans perm) _ _ _ 2).mpr
      ⟨y,c,(congrArg (· ∘ Rotor.out) h).trans q,l,k,x.trans i,z.trans j,
        (lift.1 (1,0) (2,2)).trans o⟩

theorem Doubler.no_double (D : Doubler) {x y} (s : D.A.close.Tour [] x)
    (t : D.A.close.Tour [] y) (m : D.A.close.move x y) (d : x ∘ D.A.port ≠ y ∘ D.A.port) :
    x ∘ D.out = y ∘ D.out := by
  obtain ⟨i,rfl⟩ := D.M.onto _ s
  obtain ⟨j,rfl⟩ := D.M.onto _ t
  rw [D.M.adj] at m
  rw [D.input,D.input,Ne,signal_eq] at d
  rw [D.output,D.output,signal_eq]
  rcases m with ⟨e,_⟩|⟨e,_⟩
  · have single : ∀ a b : Ring, tick a b → a.1 ≠ b.1 → Seam.output a = Seam.output b := by
      simp only [Prod.forall,tick,Near]
      decide +kernel
    exact single _ _ e d
  · rw [e]

theorem Doubler.exposed_bound (D : Doubler) {E K : Type} {A : Shore E}
    (J : Join A D.A K) (a : A.close.Regular) : J.graph.Through (J.r ∘ D.out) := by
  intro x y s t m d
  obtain ⟨_,sr⟩ := (J.tour a D.good.regular [] [] x).mp s
  obtain ⟨_,tr⟩ := (J.tour a D.good.regular [] [] y).mp t
  rcases J.lengths a D.good.regular s.2.1 t.2.1 m with
    ⟨_,e,_⟩|⟨_,g,n⟩|⟨_,g,_,v,_⟩
  · exact (d (congrArg (· ∘ D.out) e)).elim
  · rw [n]; exact D.limit _ _ sr tr g
  · exact (d (D.no_double sr tr g v)).elim

def socket (h) (x : State h) (s : Phase) : Ring := (colour (rank h x),s)

theorem next_motion (h) (x y : State h) (s t : Phase) :
    Sync (motion h x y) (tick (socket h x s) (socket h y t))
      (x = y) (socket h x s = socket h y t) (colour (rank h x) ≠ colour (rank h y)) ↔
        motion (h+1) (x,s) (y,t) := by
  by_cases u : x = y ∨ motion h x y
  · have v : gap (rank h x) (rank h y) ≤ 1 := by
      rcases u with rfl|e
      · simp [gap]
      · exact speed _ e
    simp only [Sync,socket,Prod.mk.injEq,ticks v,motion,Ne,mod_step v]
    by_cases eq : rank h x = rank h y
    · have a : track (rank h x) s = track (rank h y) t ↔ s = t := by
        simp [track,eq,Fin.ext_iff]
      rw [a]
      simp [eq,or_comm]
    · have d : x ≠ y := fun q => eq (congrArg _ q)
      simp [eq,d]
  · simp only [not_or] at u
    simp [Sync,motion,u]

private theorem sync_box {X Y U V : Type} {x y : X} {s t : Y} {i j : U} {k l : V}
    {R : X → X → Prop} {S : Y → Y → Prop} {P : U → U → Prop} {Q : V → V → Prop}
    {d : Prop} (change : d → x ≠ y ∧ s ≠ t) :
    Sync (Cart R P (x,i) (y,j)) (Cart S Q (s,k) (t,l))
        ((x,i) = (y,j)) ((s,k) = (t,l)) d ↔
    (Sync (R x y) (S s t) (x = y) (s = t) d ∧ (i,k) = (j,l)) ∨
      ((x = y ∧ s = t) ∧ Cart P Q (i,k) (j,l)) := by
  simp only [Sync,Cart,Prod.mk.injEq]
  by_cases e : d
  · obtain ⟨a,b⟩ := change e
    simp [a,b,e,and_assoc,and_left_comm,and_comm]
  · simp only [e,and_false,or_false]
    constructor
    · rintro (⟨h,b,v⟩ | ⟨⟨a,u⟩,h⟩)
      · rcases h with ⟨r,u⟩|⟨a,p⟩
        · exact .inl ⟨.inl ⟨r,b⟩,u,v⟩
        · exact .inr ⟨⟨a,b⟩,.inl ⟨p,v⟩⟩
      · rcases h with ⟨r,v⟩|⟨b,q⟩
        · exact .inl ⟨.inr ⟨a,r⟩,u,v⟩
        · exact .inr ⟨⟨a,b⟩,.inr ⟨u,q⟩⟩
    · rintro (⟨h,u,v⟩|⟨⟨a,b⟩,h⟩)
      · rcases h with ⟨r,b⟩|⟨a,r⟩
        · exact .inl ⟨.inl ⟨r,u⟩,b,v⟩
        · exact .inr ⟨⟨a,u⟩,.inl ⟨r,v⟩⟩
      · rcases h with ⟨p,v⟩|⟨u,q⟩
        · exact .inl ⟨.inr ⟨a,p⟩,b,v⟩
        · exact .inr ⟨⟨a,u⟩,.inr ⟨b,q⟩⟩

namespace Serial
variable {h : Nat} (L : Serial h) (D : Doubler)

def left (i : Place (h+1) (L.b.prod D.b)) : Place h L.b := (i.1.1,i.2.1)
def right (i : Place (h+1) (L.b.prod D.b)) : Ring × D.b.V :=
  (socket h i.1.1 i.1.2,i.2.2)

theorem synchronized (i j : Place (h+1) (L.b.prod D.b)) :
    Sync (step h L.b (L.left D i) (L.left D j))
      (Cart tick D.b.edge (L.right D i) (L.right D j))
      (L.left D i = L.left D j) (L.right D i = L.right D j)
      (L.M.tour (L.left D i) ∘ L.A.port ≠ L.M.tour (L.left D j) ∘ L.A.port) ↔
        step (h+1) (L.b.prod D.b) i j := by
  obtain ⟨⟨x,s⟩,u,v⟩ := i
  obtain ⟨⟨y,t⟩,w,z⟩ := j
  simp only [left,right,step,L.read,level,Ne,signal_eq]
  rw [sync_box, next_motion]
  · change _ ↔ (motion (h+1) (x,s) (y,t) ∧ (u,v) = (w,z)) ∨
      ((x,s) = (y,t) ∧ Cart L.b.edge D.b.edge (u,v) (w,z))
    simp only [socket,Prod.mk.injEq]
    by_cases a : x = y <;> simp [a]
  · intro e
    exact ⟨fun a => e (congrArg (fun x => colour (rank h x)) a),
      fun a => e (congrArg Prod.fst a)⟩

theorem append {K : Type} (J : Join L.A D.A K) :
    ∃ M : Atlas J.graph [] (Place (h+1) (L.b.prod D.b)) (step (h+1) (L.b.prod D.b)),
      ∀ i, M.tour i ∘ J.l = L.M.tour (L.left D i) ∧ M.tour i ∘ J.r = D.M.tour (L.right D i) := by
  apply J.combine L.M D.M L.good.regular D.good.regular
    (J.tour L.good.regular D.good.regular [] []) (L.left D) (L.right D)
  · intro i
    rw [L.read,D.input]; rfl
  · rintro ⟨x,z⟩ ⟨⟨i,s⟩,v⟩ eq
    rw [L.read,D.input,signal_eq] at eq
    exact ⟨((x,s),z,v),rfl,Prod.ext (Prod.ext eq rfl) rfl⟩
  · rintro ⟨⟨x,s⟩,z,v⟩ ⟨⟨y,t⟩,u,w⟩ l r
    simp only [left,right,socket,Prod.mk.injEq] at l r
    exact Prod.ext (Prod.ext l.1 r.1.2) (Prod.ext l.2 r.2)
  · exact L.synchronized D

theorem carry_shortcut {K : Type} (J : Join L.A D.A K)
    (M : Atlas J.graph [] (Place (h+1) (L.b.prod D.b)) (step (h+1) (L.b.prod D.b)))
    (p : ∀ i, M.tour i ∘ J.l = L.M.tour (L.left D i) ∧ M.tour i ∘ J.r = D.M.tour (L.right D i)) :
    J.graph.Shortcut (J.r ∘ D.out) (M.tour (start _ _)) (M.tour (goal _ _)) := by
  let y : Ring × D.b.V := ((0,0),D.b.low)
  have first : L.right D (start _ _) = y := by
    change ((colour (rank h (initial h)),0),D.b.low) = y
    rw [(extremes h).1]; rfl
  have last : L.right D (goal _ _) = y := by
    change ((colour (rank h (target h)),0),D.b.low) = y
    rw [(extremes h).2.1,show colour (3*2^h) = 0 from Fin.ext (by simp [colour])]
  apply J.shortcut L.good.regular D.good.regular (M.legal _) (M.legal _)
  · rw [(p _).1,(p _).1]; exact L.short
  · rw [(p _).2,(p _).2,first,last]
  · rw [(p _).2,first,D.input]
  · intro z e
    rw [(p _).2,first] at e
    have yo : output y.1 = 0 := by change output (0,0) = 0; decide
    exact (congrArg (· ∘ D.out) e).trans ((D.output y).trans (congrArg signal yo))

theorem carry_tap {K : Type} (J : Join L.A D.A K)
    (M : Atlas J.graph [] (Place (h+1) (L.b.prod D.b)) (step (h+1) (L.b.prod D.b)))
    (p : ∀ i, M.tour i ∘ J.l = L.M.tour (L.left D i)) :
    Cable.Tap J.graph (L.b.prod D.b) M.tour := by
  obtain ⟨q,read,choose,row,lim,eq,get,clique⟩ := L.tap
  refine ⟨J.l ∘ q,fun c => read c.1,fun i => (choose i,D.b.low),
    by rw [Join.mapPort]; exact J.white_in row,?_,?_,get,
    fun i j ne => .inl ⟨clique i j ne,rfl⟩⟩
  · intro x y s t m d
    have a := L.good.regular
    have b := D.good.regular
    have sl := ((J.tour a b [] [] x).mp s).1
    have tl := ((J.tour a b [] [] y).mp t).1
    change (x ∘ J.l) ∘ q ≠ (y ∘ J.l) ∘ q at d
    rcases J.lengths a b s.2.1 t.2.1 m with ⟨f,_,n⟩|⟨e,_⟩|⟨f,_,v,_⟩
    · rw [n]; exact lim _ _ sl tl f d
    · exact (d (congrArg (· ∘ q) e)).elim
    · obtain ⟨i,l⟩ := L.M.onto _ sl
      obtain ⟨j,r⟩ := L.M.onto _ tl
      rw [← l,← r,eq,eq] at d
      rw [← l,← r,L.read,L.read] at v
      rw [← l,← r,L.M.adj] at f
      rcases f with ⟨_,k⟩|⟨k,_⟩
      · exact (d (by rw [k])).elim
      · exact (v (by rw [level,level,k])).elim
  · intro i
    exact (congrArg (· ∘ q) (p i)).trans (eq _)

theorem exposed_bound {K : Type} (J : Join L.A D.A K) :
    J.graph.Through (J.r ∘ D.out) := D.exposed_bound J L.good.regular

include L D in
theorem successor : Nonempty (Serial (h+1)) := by
  obtain ⟨K,⟨J⟩⟩ := Join.exists_join L.good.regular D.good.regular
  have g := J.good L.good.regular D.good.regular L.good.2.2.2.2
    (fun _ m _ n => D.good.2.2.2.2 _ m _ (.tail _ n))
  obtain ⟨M,p⟩ := L.append D J
  have port : List.ofFn (J.r ∘ D.out) ∈ J.graph.black := by
    rw [Join.mapPort]
    exact J.flip.white_in D.row
  obtain ⟨rest,a,q,e,_⟩ := Graph.uncap g port
  have n := J.size
  rw [L.size,D.size] at n
  have lim := J.short L.good.regular D.good.regular L.limit D.limit.fourteen
    L.exposed D.limit.through
  refine ⟨⟨K,⟨J.graph.white,rest,J.r ∘ D.out⟩,L.b.prod D.b,a,by omega,
    by rw [Box.width,L.width,D.width]; omega,lim.perm a.regular g.regular q,
    (L.exposed_bound D J).perm a.regular g.regular q,M.perm q,?_,
    (Graph.shortcut_perm a.regular g.regular q _ _ _).mpr (L.carry_shortcut D J M p),
    (L.carry_tap D J M (fun i => (p i).1)).perm a.regular g.regular q rfl⟩⟩
  rintro ⟨⟨x,s⟩,u,v⟩
  have t := (p ((x,s),u,v)).2
  exact (congrArg (· ∘ D.out) t).trans
    ((D.output _).trans (congrArg signal (output_rank (rank h x) s)))

theorem exists_chain (n : Nat) : Nonempty (Serial n) := by
  obtain ⟨d⟩ := doubler
  induction n with
  | zero => exact driver
  | succ n ih => exact ih.elim fun l => l.successor d

#print axioms driver
#print axioms doubler
#print axioms Doubler.no_double
#print axioms next_motion
#print axioms synchronized
#print axioms append
#print axioms carry_shortcut
#print axioms carry_tap
#print axioms exposed_bound
#print axioms exists_chain
end Serial
end Exchange.Seam
