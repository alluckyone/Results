import SeamJoin
import SeamDevices

namespace Exchange.Seam
variable {E F K X Y Z : Type} {G H : Graph E} {ws : List E}
    {R : X → X → Prop} {S : Y → Y → Prop} {T : Z → Z → Prop}

namespace Graph
def turn (D : Graph E) : Graph E := ⟨D.black,D.white⟩

theorem turned (g : G.Good) : G.turn.Good :=
  ⟨g.2.1,g.1,g.2.2.2.1,g.2.2.1,fun x m y n => (g.2.2.2.2 y n x m).symm⟩

theorem uncap (g : G.Good) {p : Label → E} (port : List.ofFn p ∈ G.black) :
    ∃ rest, let A : Shore E := ⟨G.white,rest,p⟩
      A.close.Good ∧ A.close.rows.Perm G.rows ∧ A.close.order = G.order ∧
      ∀ r ∈ G.black, r ≠ List.ofFn p → r ∈ rest := by
  classical
  obtain ⟨rest,w⟩ : ∃ rest, G.black.Perm (List.ofFn p :: rest) := ⟨_,List.perm_cons_erase port⟩
  have b := w.flatten
  exact ⟨rest,
    ⟨g.1,⟨b.nodup_iff.mp g.2.1.1,fun i => b.mem_iff.mp (g.2.1.2 i)⟩,
      g.2.2.1,fun _ m => g.2.2.2.1 _ (w.symm.subset m),
      fun _ m _ n => g.2.2.2.2 _ m _ (w.symm.subset n)⟩,
    w.symm.append_left _,congrArg (_ + ·) w.length_eq.symm,
    fun _ m d => (List.mem_cons.mp (w.subset m)).resolve_left d⟩

theorem circuit_perm (p : H.rows.Perm G.rows) (x) : H.Circuit x ↔ G.Circuit x := by
  simp only [Circuit,even,p.mem_iff]

theorem tour_perm (p : H.rows.Perm G.rows) (x) : H.Tour ws x ↔ G.Tour ws x := by
  simp only [Tour,circuit_perm p,deg,p.mem_iff]
end Graph

namespace Atlas
variable (M : Atlas G ws X R)

def perm (p : H.rows.Perm G.rows) : Atlas H ws X R where
  tour := M.tour
  legal i := (Graph.tour_perm p _).mpr (M.legal i)
  onto x h := M.onto x ((Graph.tour_perm p _).mp h)
  inj := M.inj
  adj i j := (Graph.circuit_perm p _).trans (M.adj i j)

theorem same (i j) : M.tour i = M.tour j ↔ i = j :=
  ⟨M.inj _ _,congrArg M.tour⟩

def reindex (f : Y → X) (inv : X → Y) (l : ∀ i, inv (f i) = i)
    (r : ∀ j, f (inv j) = j) (edge : ∀ i j, R (f i) (f j) ↔ S i j) : Atlas G ws Y S where
  tour i := M.tour (f i)
  legal i := M.legal _
  onto x h := by
    obtain ⟨i,rfl⟩ := M.onto _ h
    exact ⟨inv i,by rw [r]⟩
  inj i j h := (l i).symm.trans ((congrArg inv (M.inj _ _ h)).trans (l j))
  adj i j := (M.adj _ _).trans (edge i j)
end Atlas

/-- One side changes alone, or both change with the seam. -/
def Sync (a b : Prop) (l r d : Prop) :=
  (a ∧ r) ∨ (l ∧ b) ∨ (a ∧ b ∧ d)

namespace Join
variable {A : Shore E} {B : Shore F} (J : Join A B K)

theorem restrictions (x : Mask K) :
    (x ∘ J.l) ∘ A.port = (x ∘ J.r) ∘ B.port :=
  funext fun i => congrArg x (J.matchAt i)

theorem combine (L : Atlas A.close ws X R) {vs : List F} (D : Atlas B.close vs Y S)
    (a : A.close.Regular) (b : B.close.Regular) {us : List K}
    (tour_iff : ∀ z, J.graph.Tour us z ↔
      A.close.Tour ws (z ∘ J.l) ∧ B.close.Tour vs (z ∘ J.r))
    (l : Z → X) (r : Z → Y)
    (agree : ∀ i, L.tour (l i) ∘ A.port = D.tour (r i) ∘ B.port)
    (allPairs : ∀ x y, L.tour x ∘ A.port = D.tour y ∘ B.port → ∃ i, l i = x ∧ r i = y)
    (unique : ∀ i j, l i = l j → r i = r j → i = j)
    (step : ∀ i j, Sync (R (l i) (l j)) (S (r i) (r j)) (l i = l j) (r i = r j)
      (L.tour (l i) ∘ A.port ≠ L.tour (l j) ∘ A.port) ↔ T i j) :
    ∃ M : Atlas J.graph us Z T, ∀ i,
      M.tour i ∘ J.l = L.tour (l i) ∧ M.tour i ∘ J.r = D.tour (r i) := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice fun i => J.paste _ _ (agree i)
  have legal (i) := (tour_iff (f i)).mpr (by
    rw [(h i).1,(h i).2]; exact ⟨L.legal _,D.legal _⟩)
  refine ⟨⟨f,legal,?_,?_,?_⟩,h⟩
  · intro z t
    obtain ⟨u,v⟩ := (tour_iff _).mp t
    obtain ⟨x,hx⟩ := L.onto _ u
    obtain ⟨y,hy⟩ := D.onto _ v
    obtain ⟨i,il,ir⟩ := allPairs x y (by rw [hx,hy]; exact J.restrictions z)
    exact ⟨i,J.ext (by rw [(h i).1,il,hx]) (by rw [(h i).2,ir,hy])⟩
  · intro i j e
    exact unique i j (L.inj _ _ (by rw [← (h i).1,← (h j).1,e]))
      (D.inj _ _ (by rw [← (h i).2,← (h j).2,e]))
  · intro i j
    have seamEq (k) : f k ∘ J.seam = L.tour (l k) ∘ A.port :=
      congrArg (· ∘ A.port) (h k).1
    rw [J.move a b (legal i).2.1 (legal j).2.1,← step,Sync,seamEq,seamEq,
      (h i).1,(h j).1,(h i).2,(h j).2,L.adj,D.adj,L.same,D.same]

theorem mapPort (f : E → F) (p : Label → E) :
    List.ofFn (f ∘ p) = (List.ofFn p).map f := rfl

theorem white_in {x} (h : x ∈ A.white) : x.map J.l ∈ J.graph.white :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem black_in {x} (h : x ∈ A.black) : x.map J.l ∈ J.graph.black :=
  List.mem_append_right _ (List.mem_map_of_mem h)

#print axioms combine
end Join

/-- A parenthesized Cartesian power of the four path choices. -/
inductive Box where
  | point
  | four
  | prod (l r : Box)

namespace Box
@[reducible] def V : Box → Type
  | point => Unit
  | four => Phase
  | prod a b => V a × V b

def edge : (b : Box) → V b → V b → Prop
  | point, _, _ => False
  | four, i, j => i ≠ j
  | prod a b, x, y => Cart (edge a) (edge b) x y

def width : Box → Nat
  | point => 0
  | four => 1
  | prod a b => width a + width b

def low : (b : Box) → V b
  | point => ()
  | four => 0
  | prod a b => (low a,low b)

def high : (b : Box) → V b
  | point => ()
  | four => 3
  | prod a b => (high a,high b)

def dist : (b : Box) → V b → V b → Nat
  | point, _, _ => 0
  | four, i, j => if (i : Phase) = j then 0 else 1
  | prod a b, (i,j), (k,l) => dist a i k + dist b j l

theorem group (b : Box) (M : Atlas G ws ((X × Phase) × b.V) (Cart (Cart R (· ≠ ·)) b.edge)) :
    ∃ N : Atlas G ws (X × (four.prod b).V) (Cart R (four.prod b).edge),
      ∀ i j k, N.tour (i,j,k) = M.tour ((i,j),k) := by
  refine ⟨M.reindex (fun (x,y,z) => ((x,y),z)) (fun ((x,y),z) => (x,y,z))
    (fun _ => rfl) (fun _ => rfl) ?_,fun _ _ _ => rfl⟩
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  change Cart (Cart R (· ≠ ·)) b.edge ((x,y),z) ((u,v),w) ↔
    Cart R (Cart (· ≠ ·) b.edge) (x,y,z) (u,v,w)
  simp only [Cart,Prod.mk.injEq,or_and_right,and_or_left,and_assoc,or_assoc]
end Box
end Exchange.Seam
