import SeamAtlas

namespace Exchange.Seam
variable {E F K : Type} {G H : Graph E} {x y : Mask E}

namespace Graph

def touch (D : Graph E) (e f : E) := ∃ r ∈ D.rows, e ∈ r ∧ f ∈ r
def connected (D : Graph E) (m : Mask E) :=
  (∃ e, m e = true) ∧ ∀ e f, m e = true → m f = true → Reach (fun i => m i = true) D.touch e f

/-- Equivalence with nonempty connected support, using walks of selected
edges that share a vertex. No connectedness test is taken on faith. -/
theorem circuit_iff (g : G.Regular) (d : even G.rows x) :
    G.Circuit x ↔ G.connected x := by
  classical
  constructor
  · intro c
    refine ⟨by
      apply Classical.byContradiction
      intro h
      exact c.1 fun i => Bool.eq_false_iff.mpr fun f => h ⟨i,f⟩,?_⟩
    intro i j p q
    let y : Mask E := fun e => decide (Reach (fun f => x f = true) G.touch i e)
    have s : sub y x := by
      intro e h
      obtain ⟨_,w⟩ := of_decide_eq_true h
      exact w.finish
    have a : even G.rows y := by
      intro r m
      by_cases z : r.countP y = 0
      · rw [z]
      obtain ⟨e,k,u⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero z)
      have eq : r.countP y = r.countP x := by
        apply List.countP_congr
        intro f n
        exact ⟨s f,fun v => decide_eq_true <| Reach.trans (of_decide_eq_true u)
          ⟨_,Walk.single (s e u) ⟨r,m,k,n⟩ v⟩⟩
      rw [eq]; exact d _ m
    have base : y i = true := decide_eq_true (show Reach _ _ _ _ from ⟨_,.nil p⟩)
    have eq := (c.2.2 y s a).resolve_left fun z => Bool.noConfusion (base.symm.trans (z i))
    exact of_decide_eq_true (show y j = true by rw [eq]; exact q)
  · rintro ⟨⟨i,p⟩,paths⟩
    refine ⟨fun h => Bool.noConfusion (p.symm.trans (h i)),d,?_⟩
    intro y s a
    by_cases z : ∃ f, y f = true
    · obtain ⟨f,k⟩ := z
      have const {u v n} (w : Walk (fun e => x e = true) G.touch u v n) : y u = y v := by
        induction w with
        | nil => rfl
        | @cons u v _ _ l m tail ih =>
          obtain ⟨r,t,b,c⟩ := m
          rw [← ih]
          rcases cap_sub (g.triples _ t) (d _ t) (a _ t) s with h|h
          · rw [h _ b,h _ c]
          · rw [h _ b,h _ c,l,tail.start]
      right
      funext j
      apply Bool.eq_iff_iff.mpr
      refine ⟨s _,fun b => ?_⟩
      obtain ⟨_,w⟩ := paths _ _ (s f k) b
      exact (const w).symm.trans k
    exact .inl fun j => Bool.eq_false_iff.mpr fun e => z ⟨j,e⟩

theorem hamiltonian (g : G.Regular) :
    G.Tour [] x ↔ deg G.rows x ∧ G.connected x :=
  ⟨fun t => ⟨t.2.1,(circuit_iff g t.2.2.2.1).mp t.2.2⟩,
   fun t => ⟨by simp [keeps],t.1,(circuit_iff g (deg_even t.1)).mpr t.2⟩⟩

def trades (a b : Mask E) (r : List E) :=
  r.countP (fun e => a e && !b e) = 1 ∧ r.countP (fun e => b e && !a e) = 1

theorem alternating (g : G.Regular) (dx : deg G.rows x) (dy : deg G.rows y) :
    G.move x y ↔ G.connected (diff x y) ∧
      ∀ r ∈ G.rows, (∃ e ∈ r, x e ≠ y e) → trades x y r := by
  rw [move,circuit_iff g (diff_even dx dy)]
  apply iff_self_and.mpr
  rintro _ r m ⟨e,k,h⟩
  have b : r.countP (diff x y) ≤ 3 := (g.triples r m) ▸ List.countP_le_length
  have p : 0 < r.countP (diff x y) := List.countP_pos_iff.mpr ⟨e,k,bne_iff_ne.mpr h⟩
  have t := count_diff x y r
  have a := dx _ m
  have c := dy _ m
  have u := List.countP_eq_countP_filter_add r x y
  have v := List.countP_eq_countP_filter_add r y x
  rw [List.countP_filter,List.countP_filter] at u v
  have eq : (fun i => y i && x i) = (fun i => x i && y i) := funext fun _ => Bool.and_comm _ _
  rw [eq] at v
  unfold trades
  omega

theorem reverse (m : G.move x y) : G.move y x := by
  have eq : diff y x = diff x y := by funext i; simp [diff,bne_comm]
  rw [move,eq]; exact m

/-- A degree-two set partitioned into two nonempty circuits. -/
def Two (D : Graph E) (m : Mask E) :=
  deg D.rows m ∧ ∃ a b, D.Circuit a ∧ D.Circuit b ∧
    ∀ e, (a e || b e) = m e ∧ (a e && b e) = false

theorem two_perm (p : H.rows.Perm G.rows) (m) : H.Two m ↔ G.Two m := by
  simp only [Two,circuit_perm p,deg,p.mem_iff]

end Graph

namespace Join
variable {A : Shore E} {B : Shore F} (J : Join A B K)

/-- The two circuits can be ordered so only the first uses the port. -/
private theorem order_parts {m : Mask E} (u : A.close.Two m) :
    ∃ c d, A.close.Circuit c ∧ A.close.Circuit d ∧
      (∀ e, (c e || d e) = m e ∧ (c e && d e) = false) ∧
      c ∘ A.port = m ∘ A.port ∧ empty (d ∘ A.port) := by
  obtain ⟨degm,c,d,a,b,w⟩ := u
  have s : sub c m := fun i e => by rw [← (w i).1,e]; rfl
  have t := cap_sub (by simp [Shore.cap]) (deg_even degm _ A.cap_in) (a.2.1 _ A.cap_in) s
  rcases t with z|z
  · refine ⟨d,c,b,a,fun i => by rw [Bool.or_comm,Bool.and_comm]; exact w i,
      funext fun i => ?_,fun i => z _ (A.mem_cap i)⟩
    exact (show d (A.port i) = (c (A.port i) || d (A.port i)) by rw [z _ (A.mem_cap i)]; rfl).trans
      (w _).1
  · refine ⟨c,d,a,b,w,funext fun i => z _ (A.mem_cap i),fun i => ?_⟩
    have k := z _ (A.mem_cap i)
    have l := w (A.port i)
    change d (A.port i) = false
    rw [← k] at l
    cases e : c (A.port i) <;> simp [e] at l <;> exact l

theorem two (a : A.close.Regular) (b : B.close.Regular) {m : Mask K}
    (u : A.close.Two (m ∘ J.l)) (v : B.close.Tour [] (m ∘ J.r)) : J.graph.Two m := by
  obtain ⟨c,d,lc,ld,w,pc,pd⟩ := order_parts u
  obtain ⟨s,sl,sr⟩ := J.paste c (m ∘ J.r) (pc.trans (J.restrictions m))
  obtain ⟨t,tl,tr⟩ := J.paste d blank (funext pd)
  have es := (J.parity a b s).mpr (by rw [sl,sr]; exact ⟨lc.2.1,v.2.2.2.1⟩)
  have et := (J.parity a b t).mpr (by rw [tl,tr]; exact ⟨ld.2.1,blank_even _⟩)
  refine ⟨(J.degree a b _).mpr ⟨u.1,v.2.1⟩,s,t,(J.circuit a b _ es).mpr ?_,
    (J.circuit a b _ et).mpr ?_,?_⟩
  · rw [sl,sr]
    refine .inr (.inr ⟨lc,v.2.2,?_⟩)
    intro no
    have p : empty ((m ∘ J.l) ∘ A.port) := by
      rw [← pc,← sl]; exact no
    have e : A.cap.countP (m ∘ J.l) = 0 := List.countP_eq_zero.mpr (by
      intro i g
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp g
      exact Bool.eq_false_iff.mp (p j))
    have := u.1 _ A.cap_in
    omega
  · rw [tl,tr]
    exact .inl ⟨ld,fun _ => rfl⟩
  · intro i
    rcases J.all i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [show s (J.l j) = _ from congrFun sl j,show t (J.l j) = _ from congrFun tl j]
      exact w _
    · rw [show s (J.r j) = _ from congrFun sr j,show t (J.r j) = _ from congrFun tr j]
      simp [blank]

#print axioms Graph.circuit_iff
#print axioms Graph.hamiltonian
#print axioms Graph.alternating
#print axioms two
end Join

namespace Driver
def middle : Mask (Fin 30) := Check.read 1072999857

set_option maxRecDepth 4096

theorem bypass : keeps wires middle ∧ g.Two middle ∧ middle ∘ out = signal 0 ∧
    g.move (atlas.tour 0) middle ∧ g.move (atlas.tour 5) middle := by
  have cert (u : Nat) (e : even g.rows (Check.read u)) (c : Check.check g.rows u true = true) :
      g.Circuit (Check.read u) := (Check.checked good.regular.triples e c).mpr rfl
  refine ⟨by unfold keeps; decide +kernel,⟨by unfold deg; decide +kernel,
    Check.read 499420592,Check.read 573579265,
    cert _ (by unfold even; decide +kernel) (by decide +kernel),
    cert _ (by unfold even; decide +kernel) (by decide +kernel),by decide +kernel⟩,
    funext (by decide +kernel),?_,?_⟩
  · change g.Circuit (diff (Check.read (code 0)) (Check.read 1072999857))
    rw [← Check.read_xor]
    exact cert _ (by unfold even; decide +kernel) (by decide +kernel)
  · change g.Circuit (diff (Check.read (code 5)) (Check.read 1072999857))
    rw [← Check.read_xor]
    exact cert _ (by unfold even; decide +kernel) (by decide +kernel)

#print axioms bypass
end Driver
end Exchange.Seam
