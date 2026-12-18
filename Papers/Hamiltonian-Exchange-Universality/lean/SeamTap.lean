import SeamRoutes

namespace Exchange.Seam
variable {E F K : Type} {A : Shore E} {B : Shore F} {h : Nat}

/-- Keep the exact activity of an arbitrary route, dropping right-only moves. -/
theorem Join.project (J : Join A B K) (a : A.close.Regular) (b : B.close.Regular)
    (q : Label → E) {x y n k} (w : Route J.graph (J.l ∘ q) x y n k) :
    ∃ i, i ≤ n ∧ Route A.close q (x ∘ J.l) (y ∘ J.l) i k := by
  induction w with
  | nil s => exact ⟨0,Nat.le_refl _,.nil (((J.tour a b [] [] _).mp s).1)⟩
  | @cons x y z n k s m t ih =>
    obtain ⟨i,l,r⟩ := ih
    have u := ((J.tour a b [] [] _).mp s).1
    by_cases e : x ∘ J.l = y ∘ J.l
    · have d : charge (J.l ∘ q) x y = 0 := by
        unfold charge
        exact if_pos (congrArg (· ∘ q) e)
      rw [d,Nat.zero_add,e]
      exact ⟨i,by omega,r⟩
    · have g : A.close.move (x ∘ J.l) (y ∘ J.l) := by
        rcases (J.move a b s.2.1 t.start.2.1).mp m with ⟨f,_⟩|⟨q,_⟩|⟨f,_⟩
        · exact f
        · contradiction
        · exact f
      exact ⟨i+1,by omega,.cons u g r⟩

/-- One mutually adjacent representative for each port selection. -/
structure Trio (D : Shore F) where
  pick : Label → Mask F
  legal : ∀ i, D.close.Tour [] (pick i)
  read : ∀ i, pick i ∘ D.port = signal i
  move : ∀ i j, i ≠ j → D.close.move (pick i) (pick j)

namespace Serial
variable (L : Serial h)

theorem second_port :
    ∃ B : Shore L.E, B.close.Good ∧ B.close.rows.Perm L.A.close.rows ∧
      B.close.order = L.A.close.order ∧ B.close.Through B.port ∧ Nonempty (Trio B) := by
  obtain ⟨q,read,choose,row,lim,eq,get,clique⟩ := L.tap
  obtain ⟨rest,a,p,ord,_⟩ := Graph.uncap (Graph.turned L.good) row
  have perm : L.A.close.turn.rows.Perm L.A.close.rows := List.perm_append_comm
  have u := p.trans perm
  let B : Shore L.E := ⟨L.A.close.black,rest,q⟩
  let M : Atlas B.close [] _ _ := L.M.perm u
  let i (k) : Place h L.b := (initial h,choose k)
  exact ⟨B,a,u,ord.trans (Nat.add_comm _ _),lim.perm a.regular L.good.regular u,
    ⟨⟨fun k => M.tour (i k),fun _ => M.legal _,
      fun k => (eq (i k)).trans (congrArg signal (get k)),
      fun k j ne => (M.adj _ _).mpr (.inr ⟨rfl,clique _ _ ne⟩)⟩⟩⟩

variable (J : Join L.A B K) (b : B.close.Regular) (T : Trio B)
include b

/-- Extend each left tour by its chosen representative. Even allowing every
other tour on the right cannot shorten distances or reduce activity. -/
theorem isometry :
    ∃ f : Place h L.b → Mask K, (∀ i, J.graph.Tour [] (f i) ∧
      f i ∘ J.l = L.M.tour i ∧ f i ∘ J.r = T.pick (colour (level i))) ∧
      ∀ i j q n k, Optimal L.A.close q (L.M.tour i) (L.M.tour j) n k →
        Optimal J.graph (J.l ∘ q) (f i) (f j) n k := by
  obtain ⟨f,e⟩ := Classical.axiomOfChoice fun i => J.paste _ _ ((L.read i).trans (T.read _).symm)
  have ok (i) : J.graph.Tour [] (f i) := (J.tour L.good.regular b [] [] _).mpr (by
    rw [(e i).1,(e i).2]; exact ⟨L.M.legal _,T.legal _⟩)
  have read (i) : f i ∘ J.seam = L.M.tour i ∘ L.A.port := congrArg (· ∘ L.A.port) (e i).1
  have next (i j) (m : L.A.close.move (L.M.tour i) (L.M.tour j)) : J.graph.move (f i) (f j) := by
    rw [J.move L.good.regular b (ok i).2.1 (ok j).2.1,read,read,(e i).1,(e j).1,(e i).2,(e j).2]
    by_cases d : colour (level i) = colour (level j)
    · exact .inl ⟨m,congrArg T.pick d⟩
    · exact .inr (.inr ⟨m,T.move _ _ d,by rw [L.read,L.read,Ne,signal_eq]; exact d⟩)
  have lift {x y n k q} (w : Route L.A.close q x y n k) {i j}
      (s : L.M.tour i = x) (t : L.M.tour j = y) : Route J.graph (J.l ∘ q) (f i) (f j) n k := by
    induction w generalizing i with
    | nil =>
      obtain rfl := L.M.inj _ _ (s.trans t.symm)
      exact .nil (ok _)
    | @cons x y z n k _ m tail ih =>
      obtain ⟨v,d⟩ := L.M.onto _ tail.start
      subst x y
      have c : charge q (L.M.tour i) (L.M.tour v) = charge (J.l ∘ q) (f i) (f v) := by
        change _ = charge q (f i ∘ J.l) (f v ∘ J.l)
        rw [(e i).1,(e v).1]
      rw [c]
      exact .cons (ok _) (next _ _ m) (ih rfl t)
  refine ⟨f,fun i => ⟨ok i,e i⟩,fun i j q _ _ best => ⟨lift best.attain rfl rfl,?_⟩⟩
  intro n k w
  obtain ⟨l,le,p⟩ := J.project L.good.regular b q w
  rw [(e i).1,(e j).1] at p
  obtain ⟨m,g⟩ := best.lower l k p
  exact ⟨Nat.le_trans m le,g⟩

#print axioms Join.project
#print axioms second_port
#print axioms isometry
end Serial

/-- The endpoints agree on the whole right shore, not only on the cut. -/
def LocalWitness (J : Join A B K) (h : Nat) :=
  J.graph.Good ∧ J.graph.order = 200*h+146 ∧ J.graph.Short [] 14 ∧
    J.graph.Cut J.seam (100*h+73) (100*h+73) ∧
    ∃ s t, J.graph.Tour [] s ∧ J.graph.Tour [] t ∧ s ∘ J.r = t ∘ J.r ∧
      s ∘ J.seam = signal 0 ∧ t ∘ J.seam = signal 0 ∧
      Optimal J.graph J.seam s t (9*2^h-4) (3*2^h) ∧
      (∀ e, Optimal J.graph (focus J.seam e) s t (9*2^h-4) (2*2^h)) ∧
      J.graph.Shortcut J.seam s t ∧
      ∀ n, (Within (fun x => J.graph.Tour [] x ∨ J.graph.Two x) J.graph.move s t n ↔ 2 ≤ n) ∧
        (Within (deg J.graph.rows) J.graph.move s t n ↔ 2 ≤ n)

theorem balanced_detour (h : Nat) :
    ∃ (E K : Type) (A B : Shore E) (J : Join A B K),
      A.close.Good ∧ B.close.Good ∧ B.close.rows.Perm A.close.rows ∧
      A.inside.length = 100*h+73 ∧ B.inside.length = 100*h+73 ∧ LocalWitness J h := by
  obtain ⟨L⟩ := Serial.exists_chain h
  obtain ⟨B,b,p,v,q,⟨T⟩⟩ := L.second_port
  obtain ⟨K,⟨J⟩⟩ := Join.exists_join L.good.regular b.regular
  have g := J.good L.good.regular b.regular L.good.2.2.2.2
    (fun _ m _ n => b.2.2.2.2 _ m _ (.tail _ n))
  have size := J.size
  rw [v,L.size] at size
  obtain ⟨f,e,d⟩ := L.isometry J b.regular T
  let i := start h L.b
  let j := goal h L.b
  obtain ⟨s,l,r⟩ := e i
  obtain ⟨t,u,w⟩ := e j
  obtain ⟨a,c,y⟩ := marked h L.b
  have zero : colour (level i) = 0 := by rw [show level i = 0 from a]; rfl
  have endZero : colour (level j) = 0 := by
    rw [show level j = 3*2^h from c]; exact Fin.ext (by simp [colour])
  rw [zero] at r
  rw [endZero] at w
  have right := w.trans r.symm
  have label : (f i ∘ J.r) ∘ B.port = signal 0 := by rw [r,T.read]
  have shot := J.shortcut L.good.regular b.regular s t (by rw [l,u]; exact L.short)
    right label J.seam (fun z eq => (J.restrictions z).trans (by rw [eq,label]))
  have val : distance i j = 9*2^h-4 := by unfold i j; omega
  have opt := d i j _ _ _ (L.metric i j)
  rw [val,show gap (level i) (level j) = 3*2^h by simp [i,j,gap,a,c]] at opt
  have each (e) : Optimal J.graph (focus J.seam e) (f i) (f j) (9*2^h-4) (2*2^h) := by
    have u := d i j _ _ _ ((Serial.rules L.b).single_edge L.M L.read i j trivial e)
    rw [val,show level i = 0 from a,show level j = 3*2^h from c,full_turns] at u
    exact u
  have bound := two_budget s t shot opt (by have := Nat.two_pow_pos h; omega)
  have order (A : Shore L.E) (n : A.close.order = 74+100*h) : A.inside.length = 100*h+73 := by
    simp only [Shore.inside,Graph.order,Shore.close,List.length_cons,List.length_append] at n ⊢
    omega
  exact ⟨L.E,K,L.A,B,J,L.good,b,p,order _ L.size,order _ (v.trans L.size),g,by omega,
    J.short L.good.regular b.regular L.limit (L.limit.perm b.regular L.good.regular p) L.exposed q,
    by simpa only [order _ L.size,order _ (v.trans L.size)] using J.cut L.good.regular b.regular,
    f i,f j,s,t,right.symm,(J.restrictions _).trans label,
    (J.restrictions _).trans (by rw [right,label]),opt,each,shot,
    fun n => ⟨bound _ (fun _ => Or.inl) (fun _ => Or.inr) n,
      bound _ (fun _ x => x.2.1) (fun _ x => x.1) n⟩⟩

#print axioms balanced_detour
end Exchange.Seam
