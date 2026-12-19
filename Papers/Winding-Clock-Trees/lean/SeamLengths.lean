import SeamFactors

namespace Exchange.Seam
variable {E F K : Type} {G H : Graph E} {ws : List E} {p : Label → E}

namespace Graph

/-- Every edge appears exactly once in the white partition. -/
def length (D : Graph E) (x y : Mask E) := D.white.flatten.countP (diff x y)
def Short (D : Graph E) (u : List E) (n : Nat) :=
  ∀ x y, D.Tour u x → D.Tour u y → D.move x y → D.length x y ≤ n
def Through (D : Graph E) (port : Label → E) :=
  ∀ x y, D.Tour [] x → D.Tour [] y → D.move x y → x ∘ port ≠ y ∘ port → D.length x y ≤ 8

theorem same_length (D : Graph E) (x) : D.length x x = 0 :=
  List.countP_eq_zero.mpr fun i _ => Bool.eq_false_iff.mp ((diff_empty _ _).mpr rfl i)

theorem length_perm (a : H.Regular) (b : G.Regular) (u : H.rows.Perm G.rows) (x y) :
    H.length x y = G.length x y := by
  have count := u.flatten.countP_eq (diff x y)
  simp only [rows,List.flatten_append,List.countP_append,
    ← cover_count a.1 a.2.1,← cover_count b.1 b.2.1] at count
  unfold length
  omega

theorem Short.perm {n} (k : G.Short ws n) (a : H.Regular) (b : G.Regular)
    (u : H.rows.Perm G.rows) : H.Short ws n := by
  intro x y s t m
  rw [length_perm a b u]
  exact k x y ((tour_perm u _).mp s) ((tour_perm u _).mp t) ((circuit_perm u _).mp m)

theorem Through.perm (k : G.Through p) (a : H.Regular) (b : G.Regular)
    (u : H.rows.Perm G.rows) : H.Through p := by
  intro x y s t m d
  rw [length_perm a b u]
  exact k x y ((tour_perm u _).mp s) ((tour_perm u _).mp t) ((circuit_perm u _).mp m) d

theorem Short.fourteen (k : G.Short [] 8) : G.Short [] 14 :=
  fun _ _ s t m => Nat.le_trans (k _ _ s t m) (by decide)

theorem Short.through (k : G.Short [] 8) : G.Through p := fun _ _ s t m _ => k _ _ s t m

/-- The two six-edge moves have no overlap: together they account for
all twelve changed edges. -/
def Shortcut (D : Graph E) (port : Label → E) (s t : Mask E) (j : Label := 0) :=
  ∃ m, D.Two m ∧ m ∘ port = signal j ∧ D.move s m ∧ D.move t m ∧
    D.length s m = 6 ∧ D.length t m = 6 ∧ D.length s t = 12

theorem shortcut_perm (a : H.Regular) (b : G.Regular) (u : H.rows.Perm G.rows) (port s t)
    (j : Label := 0) : H.Shortcut port s t j ↔ G.Shortcut port s t j := by
  simp only [Shortcut,two_perm u,move,circuit_perm u,length_perm a b u]

theorem Shortcut.split {s t j} (w : G.Shortcut p s t j) (g : G.Regular) :
    ∃ m, G.Two m ∧ G.move s m ∧ G.move t m ∧ G.length s m = 6 ∧ G.length t m = 6 ∧
      ∀ r ∈ G.rows, r.countP (diff s m) = 0 ∨ r.countP (diff t m) = 0 := by
  obtain ⟨m,d,_,a,b,u,v,z⟩ := w
  have eq : diff (diff s m) (diff t m) = diff s t := by
    funext e
    simp only [diff]
    cases s e <;> cases t e <;> cases m e <;> rfl
  have none : G.white.flatten.countP (fun e => diff s m e && diff t m e) = 0 := by
    have := count_diff (diff s m) (diff t m) G.white.flatten
    rw [eq] at this
    unfold length at u v z
    omega
  refine ⟨m,d,a,b,u,v,?_⟩
  intro r k
  have both : r.countP (fun e => diff s m e && diff t m e) = 0 :=
    List.countP_eq_zero.mpr fun i _ => List.countP_eq_zero.mp none i (g.1.2 i)
  have n := count_diff (diff s m) (diff t m) r
  have l : r.countP (diff (diff s m) (diff t m)) ≤ 3 :=
    (g.triples r k) ▸ List.countP_le_length
  have x := a.2.1 r k
  have y := b.2.1 r k
  omega
end Graph

namespace Join
variable {A : Shore E} {B : Shore F} (J : Join A B K)

theorem length_sum (b : B.close.Regular) (x y) :
    J.graph.length x y + B.cap.countP (diff (x ∘ J.r) (y ∘ J.r)) =
      A.close.length (x ∘ J.l) (y ∘ J.l) + B.close.length (x ∘ J.r) (y ∘ J.r) := by
  unfold Graph.length
  rw [cover_count b.1 b.2.1]
  simp only [graph,white,rowsMap,Shore.close,List.flatten_append,← List.map_flatten,
    List.countP_append,List.countP_map,List.flatten_cons]
  change _ + _ + _ = _ + (_ + _)
  rw [Nat.add_assoc,Nat.add_comm _ (B.cap.countP _)]
  rfl

private theorem cap_zero {x y : Mask F} (h : x ∘ B.port = y ∘ B.port) :
    B.cap.countP (diff x y) = 0 := by
  apply List.countP_eq_zero.mpr
  intro e m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact Bool.eq_false_iff.mp ((diff_empty _ _).mpr h i)

theorem fixed_length (b : B.close.Regular) {x y} (e : x ∘ J.r = y ∘ J.r) :
    J.graph.length x y = A.close.length (x ∘ J.l) (y ∘ J.l) := by
  have u := J.length_sum b x y
  rw [e,cap_zero (B := B) rfl,Graph.same_length] at u
  omega

theorem shortcut (a : A.close.Regular) (b : B.close.Regular) {x y} {i j : Label}
    (s : J.graph.Tour [] x) (t : J.graph.Tour [] y)
    (d : A.close.Shortcut A.port (x ∘ J.l) (y ∘ J.l) i)
    (r : y ∘ J.r = x ∘ J.r) (label : (x ∘ J.r) ∘ B.port = signal i)
    (q : Label → K) (read : ∀ z, z ∘ J.r = x ∘ J.r → z ∘ q = signal j) :
    J.graph.Shortcut q x y j := by
  obtain ⟨m,two,port,f,g,h,u,v⟩ := d
  obtain ⟨z,l,k⟩ := J.paste m _ (port.trans label.symm)
  have w := J.two a b (m := z) (l.symm ▸ two) (k.symm ▸ ((J.tour a b [] [] x).mp s).2)
  refine ⟨z,w,read z k,?_,?_,?_,?_,(J.fixed_length b r.symm).trans v⟩
  · exact (J.move a b s.2.1 w.1).mpr (.inl ⟨by rw [l]; exact f,k.symm⟩)
  · exact (J.move a b t.2.1 w.1).mpr (.inl ⟨by rw [l]; exact g,r.trans k.symm⟩)
  · rw [J.fixed_length b k.symm,l,h]
  · rw [J.fixed_length b (r.trans k.symm),l,u]

private theorem cap_two {x y : Mask F} (d : even B.close.rows (diff x y))
    (h : x ∘ B.port ≠ y ∘ B.port) : B.cap.countP (diff x y) = 2 := by
  have p := d _ B.cap_in
  have l : B.cap.countP (diff x y) ≤ B.cap.length := List.countP_le_length
  have n : B.cap.countP (diff x y) ≠ 0 := by
    intro z
    exact h ((diff_empty _ _).mp fun i =>
      Bool.eq_false_iff.mpr (List.countP_eq_zero.mp z _ (B.mem_cap i)))
  rw [show B.cap.length = 3 by simp [Shore.cap]] at l
  omega

theorem lengths (a : A.close.Regular) (b : B.close.Regular) {x y}
    (s : deg J.graph.rows x) (t : deg J.graph.rows y) (m : J.graph.move x y) :
    (A.close.move (x ∘ J.l) (y ∘ J.l) ∧ x ∘ J.r = y ∘ J.r ∧
      J.graph.length x y = A.close.length (x ∘ J.l) (y ∘ J.l)) ∨
    (x ∘ J.l = y ∘ J.l ∧ B.close.move (x ∘ J.r) (y ∘ J.r) ∧
      J.graph.length x y = B.close.length (x ∘ J.r) (y ∘ J.r)) ∨
    (A.close.move (x ∘ J.l) (y ∘ J.l) ∧ B.close.move (x ∘ J.r) (y ∘ J.r) ∧
      (x ∘ J.l) ∘ A.port ≠ (y ∘ J.l) ∘ A.port ∧ (x ∘ J.r) ∘ B.port ≠ (y ∘ J.r) ∘ B.port ∧
      J.graph.length x y + 2 =
        A.close.length (x ∘ J.l) (y ∘ J.l) + B.close.length (x ∘ J.r) (y ∘ J.r)) := by
  have u := J.length_sum b x y
  rcases (J.move a b s t).mp m with ⟨l,e⟩|⟨e,r⟩|⟨l,r,c⟩
  · exact .inl ⟨l,e,J.fixed_length b e⟩
  · have d : (x ∘ J.r) ∘ B.port = (y ∘ J.r) ∘ B.port := by
      rw [← J.restrictions,← J.restrictions,e]
    rw [e,Graph.same_length,cap_zero d] at u
    exact .inr (.inl ⟨e,r,by omega⟩)
  · have d : (x ∘ J.r) ∘ B.port ≠ (y ∘ J.r) ∘ B.port := by
      rw [← J.restrictions,← J.restrictions]; exact c
    rw [cap_two r.2.1 d] at u
    exact .inr (.inr ⟨l,r,c,d,u⟩)

theorem short (a : A.close.Regular) (b : B.close.Regular)
    (l : A.close.Short [] 14) (r : B.close.Short [] 14)
    (p : A.close.Through A.port) (q : B.close.Through B.port) : J.graph.Short [] 14 := by
  intro x y s t m
  obtain ⟨sl,sr⟩ := (J.tour a b [] [] x).mp s
  obtain ⟨tl,tr⟩ := (J.tour a b [] [] y).mp t
  rcases J.lengths a b s.2.1 t.2.1 m with ⟨f,_,d⟩|⟨_,g,d⟩|⟨f,g,u,v,d⟩
  · rw [d]; exact l _ _ sl tl f
  · rw [d]; exact r _ _ sr tr g
  · have := Nat.add_le_add (p _ _ sl tl f u) (q _ _ sr tr g v)
    omega
end Join

set_option maxRecDepth 8192

theorem Driver.small : Driver.g.Short Driver.wires 8 := by
  intro x y s t m
  obtain ⟨i,rfl⟩ := Driver.atlas.onto _ s
  obtain ⟨j,rfl⟩ := Driver.atlas.onto _ t
  rw [Driver.atlas.adj] at m
  change Driver.g.length (Check.read (Driver.code i)) (Check.read (Driver.code j)) ≤ 8
  clear t s
  revert i j
  unfold Driver.step Near
  decide +kernel

theorem Driver.lengths : Driver.g.length (Driver.atlas.tour 0) Driver.middle = 6 ∧
    Driver.g.length (Driver.atlas.tour 5) Driver.middle = 6 ∧
    Driver.g.length (Driver.atlas.tour 0) (Driver.atlas.tour 5) = 12 := by decide +kernel

namespace Rotor

/-- From (1,1,2) to (2,0,2), change x first. The intermediate has
two circuits, of orders 22 and 8 before expanding the cables. -/
def bypassMask : Mask (Fin 45) := Check.read 35177622172118

theorem bypass : keeps wires bypassMask ∧ g.Two bypassMask ∧ bypassMask ∘ out = signal 2 ∧
    g.move (atlas.tour (1,0)) bypassMask ∧ g.move (atlas.tour (2,2)) bypassMask ∧
    g.length (atlas.tour (1,0)) bypassMask = 6 ∧ g.length (atlas.tour (2,2)) bypassMask = 6 ∧
    g.length (atlas.tour (1,0)) (atlas.tour (2,2)) = 12 := by
  have cert (u : Nat) (e : even g.rows (Check.read u)) (c : Check.check g.rows u true = true) :
      g.Circuit (Check.read u) := (Check.checked good.regular.triples e c).mpr rfl
  refine ⟨by unfold keeps; decide +kernel,⟨by unfold deg; decide +kernel,
    Check.read 33717332750546,Check.read 1460289421572,
    cert _ (by unfold even; decide +kernel) (by decide +kernel),
    cert _ (by unfold even; decide +kernel) (by decide +kernel),by decide +kernel⟩,
    funext (by decide +kernel),?_,?_,by decide +kernel⟩
  · change g.Circuit (diff (Check.read (code (1,0))) (Check.read 35177622172118))
    rw [← Check.read_xor]
    exact cert _ (by unfold even; decide +kernel) (by decide +kernel)
  · change g.Circuit (diff (Check.read (code (2,2))) (Check.read 35177622172118))
    rw [← Check.read_xor]
    exact cert _ (by unfold even; decide +kernel) (by decide +kernel)

#print axioms bypass
end Rotor

theorem Rotor.small : Rotor.g.Short Rotor.wires 8 := by
  intro x y s t m
  obtain ⟨i,rfl⟩ := Rotor.atlas.onto _ s
  obtain ⟨j,rfl⟩ := Rotor.atlas.onto _ t
  rw [Rotor.atlas.adj] at m
  change Rotor.g.length (Check.read (Rotor.code i)) (Check.read (Rotor.code j)) ≤ 8
  clear t s
  revert i j
  simp only [Prod.forall,tick,Near]
  decide +kernel

theorem Cable.small (x y) (s : Cable.adapter.close.Tour [] x) (t : Cable.adapter.close.Tour [] y)
    (m : Cable.adapter.close.move x y) :
    Cable.adapter.close.length x y ≤ 6 ∧
      (x ∘ Cable.adapter.port ≠ y ∘ Cable.adapter.port → Cable.adapter.close.length x y = 2) := by
  obtain ⟨i,rfl⟩ := Cable.atlas.onto _ s
  obtain ⟨j,rfl⟩ := Cable.atlas.onto _ t
  rw [Cable.atlas.adj] at m
  rw [Cable.cap_label,Cable.cap_label,Ne,signal_eq]
  change Cable.adapter.close.length (Check.read (Cable.code i)) (Check.read (Cable.code j)) ≤ 6 ∧
    (_ → Cable.adapter.close.length (Check.read (Cable.code i)) (Check.read (Cable.code j)) = 2)
  clear t s
  revert i j
  simp only [Prod.forall,Cable.step,Cart]
  decide +kernel

#print axioms Join.lengths
#print axioms Join.short
#print axioms Graph.Shortcut.split
#print axioms Join.shortcut
#print axioms Driver.small
#print axioms Driver.lengths
#print axioms Rotor.small
#print axioms Cable.small
end Exchange.Seam
