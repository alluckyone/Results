import ClockMetric

namespace Exchange.Seam.Clock

/-- Unlike an atlas, a projection may have several lifts of one tour.
Each physical move must lift from *every* representative of its source. -/
structure Chart {X E : Type} (G : Graph E) (M : Space X) where
  tour : X → Mask E
  legal : ∀ x, G.Tour [] (tour x)
  onto : ∀ s, G.Tour [] s → ∃ x, tour x = s
  send : ∀ {x y}, M.edge x y → G.move (tour x) (tour y)
  lift : ∀ {x t}, G.Tour [] t → G.move (tour x) t → ∃ y, M.edge x y ∧ tour y = t

namespace Chart
variable {X Y E F K : Type} {G H : Graph E} {M : Space X} {N : Space Y}

section
variable (P : Chart G M)

def perm (p : H.rows.Perm G.rows) : Chart H M where
  tour := P.tour
  legal x := (Graph.tour_perm p _).mpr (P.legal x)
  onto _ h := P.onto _ ((Graph.tour_perm p _).mp h)
  send m := (Graph.circuit_perm p _).mpr (P.send m)
  lift t m := P.lift ((Graph.tour_perm p _).mp t) ((Graph.circuit_perm p _).mp m)

theorem project {x y n} (w : M.Path x y n) :
    Walk (G.Tour []) G.move (P.tour x) (P.tour y) n :=
  w.lift _ (fun x _ => P.legal x) P.send

theorem lift_walk {s t n} (w : Walk (G.Tour []) G.move s t n) {x} (e : P.tour x = s) :
    ∃ y, M.Path x y n ∧ P.tour y = t := by
  induction w generalizing x with
  | nil => exact ⟨_,.nil trivial,e⟩
  | cons _ m tail ih =>
    obtain ⟨y,f,a⟩ := P.lift tail.start (e.symm ▸ m)
    obtain ⟨z,g,b⟩ := ih a
    exact ⟨z,.cons trivial f g,b⟩

theorem within (x t n) : Within (G.Tour []) G.move (P.tour x) t n ↔
    ∃ y, P.tour y = t ∧ M.same x y ∧ M.dist x y ≤ n := by
  constructor
  · rintro ⟨k,w,b⟩
    obtain ⟨y,v,f⟩ := P.lift_walk w rfl
    obtain ⟨c,d⟩ := Space.lower v
    exact ⟨y,f,c,Nat.le_trans d b⟩
  · rintro ⟨y,rfl,c,b⟩
    exact ⟨_,P.project (M.attain c),b⟩

theorem reach (x t) : Reach (G.Tour []) G.move (P.tour x) t ↔
    ∃ y, P.tour y = t ∧ M.same x y := by
  constructor
  · rintro ⟨n,w⟩
    obtain ⟨y,v,f⟩ := P.lift_walk w rfl
    exact ⟨y,f,(Space.lower v).1⟩
  · rintro ⟨y,rfl,c⟩
    exact ⟨_,P.project (M.attain c)⟩

def Reads (port : Label → E) (p : Port M) :=
  ∀ x, P.tour x ∘ port = signal (hue (p.val x))

#print axioms lift_walk
#print axioms within
#print axioms reach
end

variable {A : Shore E} {B : Shore F} {p : Port M} {q : Port N}
  (J : Join A B K) (a : A.close.Regular) (b : B.close.Regular)
  (L : Chart A.close M) (R : Chart B.close N)

include a b in
/-- Construct the projection on *all* compatible lifted pairs. A preimage
of the endpoint alone would not suffice for the distance lower bound. -/
theorem link (l : L.Reads A.port p) (r : R.Reads B.port q) :
    ∃ P : Chart J.graph (Pair.space p q), ∀ i,
      P.tour i ∘ J.l = L.tour i.l ∧ P.tour i ∘ J.r = R.tour i.r := by
  have ok (i : Pair p q) : L.tour i.l ∘ A.port = R.tour i.r ∘ B.port := by
    rw [l,r,i.agree]
  obtain ⟨f,h⟩ := Classical.axiomOfChoice fun i => J.paste _ _ (ok i)
  have legal (i) : J.graph.Tour [] (f i) := (J.tour a b [] [] _).mpr (by
    rw [(h i).1,(h i).2]; exact ⟨L.legal _,R.legal _⟩)
  have pair {s x y} (u : L.tour x = s ∘ J.l) (v : R.tour y = s ∘ J.r) :
      hue (p.val x) = hue (q.val y) := by
    rw [← signal_eq,← l,← r,u,v,J.restrictions]
  have seam (i) : f i ∘ J.seam = signal (hue (p.val i.l)) :=
    (congrArg (· ∘ A.port) (h i).1).trans (l _)
  refine ⟨⟨f,legal,?_,?_,?_⟩,h⟩
  · intro s t
    obtain ⟨u,v⟩ := (J.tour a b [] [] _).mp t
    obtain ⟨x,hx⟩ := L.onto _ u
    obtain ⟨y,hy⟩ := R.onto _ v
    let i : Pair p q := ⟨x,y,pair hx hy⟩
    exact ⟨i,J.ext ((h i).1.trans hx) ((h i).2.trans hy)⟩
  · intro i j e
    rw [J.move a b (legal i).2.1 (legal j).2.1,seam,seam,(h i).1,(h i).2,
      (h j).1,(h j).2,Ne,signal_eq]
    rcases e with ⟨m,t⟩ | ⟨s,n⟩ | ⟨m,n,d⟩
    · exact .inl ⟨L.send m,congrArg R.tour t⟩
    · exact .inr (.inl ⟨congrArg L.tour s,R.send n⟩)
    · exact .inr (.inr ⟨L.send m,R.send n,d⟩)
  · intro i t g m
    obtain ⟨u,v⟩ := (J.tour a b [] [] _).mp g
    rw [J.move a b (legal i).2.1 g.2.1,seam,(h i).1,(h i).2] at m
    rcases m with ⟨k,w⟩ | ⟨w,k⟩ | ⟨k,o,d⟩
    · obtain ⟨x,e,hx⟩ := L.lift u k
      let j : Pair p q := ⟨x,i.r,pair hx w⟩
      exact ⟨j,.inl ⟨e,rfl⟩,J.ext ((h j).1.trans hx) ((h j).2.trans w)⟩
    · obtain ⟨y,e,hy⟩ := R.lift v k
      let j : Pair p q := ⟨i.l,y,pair w hy⟩
      exact ⟨j,.inr (.inl ⟨rfl,e⟩),J.ext ((h j).1.trans w) ((h j).2.trans hy)⟩
    · obtain ⟨x,e,hx⟩ := L.lift u k
      obtain ⟨y,o',hy⟩ := R.lift v o
      let j : Pair p q := ⟨x,y,pair hx hy⟩
      have hj : f j = t := J.ext ((h j).1.trans hx) ((h j).2.trans hy)
      rw [← hj,seam,Ne,signal_eq] at d
      exact ⟨j,.inr (.inr ⟨e,o',d⟩),hj⟩

theorem keep_left {P : Chart J.graph (Pair.space p q)}
    (h : ∀ i, P.tour i ∘ J.l = L.tour i.l) {u v} (s : L.Reads u v) :
    P.Reads (J.l ∘ u) (Pair.left p q v) :=
  fun i => (congrArg (· ∘ u) (h i)).trans (s _)

theorem keep_right {P : Chart J.graph (Pair.space p q)}
    (h : ∀ i, P.tour i ∘ J.r = R.tour i.r) {u v} (s : R.Reads u v) :
    P.Reads (J.r ∘ u) (Pair.right p q v) :=
  fun i => (congrArg (· ∘ u) (h i)).trans (s _)

#print axioms link
#print axioms keep_left
#print axioms keep_right
end Chart
end Exchange.Seam.Clock
