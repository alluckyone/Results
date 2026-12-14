import ToeplitzPaths

namespace Toeplitz

def leftGrid (j : Nat) : Grid := ⟨(j+1)%2,j⟩
def rightGrid (a j : Nat) : Grid := ⟨2*a-1+j%2,j⟩
def topGrid (b i : Nat) : Grid := ⟨i,2*b-1+i%2⟩
def bottomGrid (i : Nat) : Grid := ⟨i,(i+1)%2⟩

def LeftSide (lo hi : Nat) (p : Grid) := lo≤p.v ∧ p.v≤hi ∧ p.u=(p.v+1)%2
def RightSide (a lo hi : Nat) (p : Grid) := lo≤p.v ∧ p.v≤hi ∧ p.u=2*a-1+p.v%2
def TopSide (b lo hi : Nat) (p : Grid) := lo≤p.u ∧ p.u≤hi ∧ p.v=2*b-1+p.u%2
def BottomSide (lo hi : Nat) (p : Grid) := lo≤p.u ∧ p.u≤hi ∧ p.v=(p.u+1)%2

def leftCert (lo hi : Nat) (h : lo≤hi) :
    PathCert (leftGrid lo) (leftGrid hi) (LeftSide lo hi) :=
  (trackCert leftGrid lo hi h (fun _ _ e => congrArg Grid.v e)
    (by intro i _ _; simp only [Diag,leftGrid]; exact ⟨by omega,Or.inl True.intro⟩)).restrict (by
      rintro ⟨u,v⟩
      simp only [LeftSide,leftGrid,Grid.mk.injEq]
      constructor
      · rintro ⟨i,hi,H,E,rfl⟩; exact ⟨hi,H,E.symm⟩
      · rintro ⟨L,U,E⟩; exact ⟨v,L,U,E.symm,rfl⟩)

def rightCert (a lo hi : Nat) (h : lo≤hi) :
    PathCert (rightGrid a lo) (rightGrid a hi) (RightSide a lo hi) :=
  (trackCert (rightGrid a) lo hi h (fun _ _ e => congrArg Grid.v e)
    (by intro i _ _; simp only [Diag,rightGrid]; exact ⟨by omega,Or.inl True.intro⟩)).restrict (by
      rintro ⟨u,v⟩
      simp only [RightSide,rightGrid,Grid.mk.injEq]
      constructor
      · rintro ⟨i,hi,H,E,rfl⟩; exact ⟨hi,H,E.symm⟩
      · rintro ⟨L,U,E⟩; exact ⟨v,L,U,E.symm,rfl⟩)

def topCert (b lo hi : Nat) (h : lo≤hi) :
    PathCert (topGrid b lo) (topGrid b hi) (TopSide b lo hi) :=
  (trackCert (topGrid b) lo hi h (fun _ _ e => congrArg Grid.u e)
    (by intro i _ _; simp only [Diag,topGrid]; exact ⟨Or.inl True.intro,by omega⟩)).restrict (by
      rintro ⟨u,v⟩
      simp only [TopSide,topGrid,Grid.mk.injEq]
      constructor
      · rintro ⟨i,hi,H,E,J⟩; exact ⟨E ▸ hi,E ▸ H,by rw [← E]; exact J.symm⟩
      · rintro ⟨L,U,E⟩; exact ⟨u,L,U,rfl,E.symm⟩)

def bottomCert (lo hi : Nat) (h : lo≤hi) :
    PathCert (bottomGrid lo) (bottomGrid hi) (BottomSide lo hi) :=
  (trackCert bottomGrid lo hi h (fun _ _ e => congrArg Grid.u e)
    (by intro i _ _; simp only [Diag,bottomGrid]; exact ⟨Or.inl True.intro,by omega⟩)).restrict (by
      rintro ⟨u,v⟩
      simp only [BottomSide,bottomGrid,Grid.mk.injEq]
      constructor
      · rintro ⟨i,hi,H,E,J⟩; exact ⟨E ▸ hi,E ▸ H,by rw [← E]; exact J.symm⟩
      · rintro ⟨L,U,E⟩; exact ⟨u,L,U,rfl,E.symm⟩)

def arcA (a b w : Nat) (p : Grid) :=
  (LeftSide w (2*b) p ∨ TopSide b 2 (2*a-1) p) ∨ RightSide a (w+3) (2*b-1) p
def arcB (a w : Nat) (p : Grid) :=
  (LeftSide 0 (w-1) p ∨ BottomSide 2 (2*a-2) p) ∨ RightSide a 0 (w+2) p

def arcACert (a b w : Nat) (ha : 3≤a) (hb : 4≤b) (_hw : 3≤w)
    (hwr : w+3≤2*b-1) :
    PathCert (leftGrid w) (rightGrid a (w+3)) (arcA a b w) := by
  let L := leftCert w (2*b) (by omega)
  let T := topCert b 2 (2*a-1) (by omega)
  let R := (rightCert a (w+3) (2*b-1) hwr).reverse
  let LT := L.join T (by simp only [Diag,leftGrid,topGrid]; omega) (by
    intro p hp hq
    simp only [LeftSide,TopSide] at *
    omega)
  exact LT.join R (by simp only [Diag,topGrid,rightGrid]; omega) (by
    intro p hp hq
    simp only [LeftSide,TopSide,RightSide] at *
    omega)

def arcBCert (a b w : Nat) (ha : 3≤a) (_hb : 4≤b) (hw : 3≤w)
    (_hwr : w+3≤2*b-1) :
    PathCert (leftGrid (w-1)) (rightGrid a (w+2)) (arcB a w) := by
  let L := (leftCert 0 (w-1) (by omega)).reverse
  let B := bottomCert 2 (2*a-2) (by omega)
  let R := rightCert a 0 (w+2) (by omega)
  let LB := L.join B (by exact ⟨Or.inl rfl,Or.inl rfl⟩) (by
    intro p hp hq
    simp only [LeftSide,BottomSide] at *
    omega)
  exact LB.join R (by simp only [Diag,bottomGrid,rightGrid]; omega) (by
    intro p hp hq
    simp only [LeftSide,BottomSide,RightSide] at *
    omega)

def Interior (a b : Nat) (p : Grid) :=
  2≤p.u ∧ p.u+2≤2*a ∧ 2≤p.v ∧ p.v+2≤2*b ∧ (p.u+p.v)%2=1

theorem ring_covers (a b w : Nat) (ha : 3≤a) (hb : 4≤b)
    (hw : 3≤w) (hwr : w+3≤2*b-1) (p : Grid) :
    (arcA a b w p ∨ Interior a b p) ∨ arcB a w p ↔ diamondPoint a b p := by
  simp only [arcA,arcB,LeftSide,RightSide,TopSide,BottomSide,Interior,diamondPoint]
  omega

theorem arca_interior (a b w : Nat) (ha : 3≤a) (p : Grid) (h : arcA a b w p) :
    ¬ Interior a b p := by
  simp only [arcA,LeftSide,RightSide,TopSide,Interior] at *
  omega

theorem arcb_interior (a b w : Nat) (ha : 3≤a) (p : Grid) (h : arcB a w p) :
    ¬ Interior a b p := by
  simp only [arcB,LeftSide,RightSide,BottomSide,Interior] at *
  omega

theorem arca_arcb (a b w : Nat) (ha : 3≤a) (_hb : 4≤b)
    (hw : 3≤w) (hwr : w+3≤2*b-1) (p : Grid) (h : arcA a b w p) : ¬ arcB a w p := by
  simp only [arcA,arcB,LeftSide,RightSide,TopSide,BottomSide] at *
  omega

def shiftTwo (p : Grid) : Grid := ⟨p.u+2,p.v+2⟩

def shiftInner (a b : Nat) (ha : 2≤a) (hb : 2≤b) {s t : Grid}
    (P : PathCert s t (diamondPoint (a-2) (b-2))) :
    PathCert (shiftTwo s) (shiftTwo t) (Interior a b) where
  nodes := P.nodes.map shiftTwo
  first := head_map _ _ _ P.first
  last := last_map _ _ _ P.last
  adjacent := chain_map _ _ _ _ P.adjacent (by
    intro p q _ _ h
    simp only [Diag,shiftTwo] at *
    omega)
  noRepeat := nodup_map_on _ _ P.noRepeat (by
    rintro ⟨i,j⟩ ⟨k,l⟩ _ _ h
    simp only [shiftTwo,Grid.mk.injEq] at *
    omega)
  exactly := by
    intro p
    simp only [List.mem_map,P.exactly]
    constructor
    · rintro ⟨q,h,rfl⟩
      simp only [shiftTwo,Interior,diamondPoint] at *
      omega
    · intro hh
      refine ⟨⟨p.u-2,p.v-2⟩,?_,?_⟩
      · simp only [diamondPoint,Interior] at *
        omega
      · cases p
        simp only [shiftTwo,Interior,Grid.mk.injEq] at *
        omega

def midRow (a : Nat) : Nat := a-(a+1)%2
def startGrid (a : Nat) : Grid := ⟨0,midRow a⟩
def endGrid (a : Nat) : Grid := ⟨2*a,midRow a+2⟩

theorem midRow_specs (a : Nat) (h : 3≤a) :
    3≤midRow a ∧ midRow a≤a ∧ midRow a%2=1 ∧ midRow (a-2)+2=midRow a := by
  unfold midRow
  omega

def laterStep (a : Nat) (ha : 3≤a)
    (I : PathCert (startGrid (a-2)) (endGrid (a-2)) (diamondPoint (a-2) (a-2+1))) :
    PathCert (startGrid a) (endGrid a) (diamondPoint a (a+1)) := by
  let b := a+1
  let w := midRow a
  obtain ⟨hw,hw',wodd,wrec⟩ := midRow_specs a ha
  have hbridge : w+3≤2*b-1 := by unfold b w; omega
  let A := arcACert a b w ha (by unfold b; omega) hw hbridge
  let B := arcBCert a b w ha (by unfold b; omega) hw hbridge
  have J : a-2+1=b-2 := by unfold b; omega
  let inner := (shiftInner a b (by omega) (by unfold b; omega)
    (show PathCert (startGrid (a-2)) (endGrid (a-2)) (diamondPoint (a-2) (b-2)) from J ▸ I)).reverse
  let F := (A.join inner (by
    unfold Diag rightGrid shiftTwo endGrid
    simp only
    change w%2=1 at wodd
    change midRow (a-2)+2=w at wrec
    omega) (arca_interior a b w ha))
  let G := F.join B (by
    unfold Diag leftGrid shiftTwo startGrid
    simp only
    change w%2=1 at wodd
    change midRow (a-2)+2=w at wrec
    omega) (by
    intro p h
    rcases h with h|h
    · exact arca_arcb a b w ha (by unfold b; omega) hw hbridge p h
    · intro k; exact arcb_interior a b w ha p k h)
  have P : leftGrid w=startGrid a := by
    unfold leftGrid startGrid
    simp only [Grid.mk.injEq]
    change w%2=1 at wodd
    change (w+1)%2=0 ∧ w=w
    omega
  have Q : rightGrid a (w+2)=endGrid a := by
    unfold rightGrid endGrid
    simp only [Grid.mk.injEq]
    change w%2=1 at wodd
    change 2*a-1+(w+2)%2=2*a ∧ w+2=w+2
    omega
  exact P ▸ Q ▸ (G.restrict (ring_covers a b w ha (by unfold b; omega) hw hbridge))


def base1Nodes : List Grid :=
  [⟨0,1⟩,⟨1,0⟩,⟨2,1⟩,⟨1,2⟩,⟨0,3⟩,⟨1,4⟩,⟨2,3⟩]

def base2Nodes : List Grid :=
  [⟨0,1⟩,⟨1,0⟩,⟨2,1⟩,⟨3,0⟩,⟨4,1⟩,⟨3,2⟩,⟨2,3⟩,⟨1,2⟩,
    ⟨0,3⟩,⟨1,4⟩,⟨0,5⟩,⟨1,6⟩,⟨2,5⟩,⟨3,6⟩,⟨4,5⟩,⟨3,4⟩,⟨4,3⟩]

instance (a b : Nat) (p : Grid) : Decidable (diamondPoint a b p) :=
  inferInstanceAs (Decidable (p.u≤2*a ∧ p.v≤2*b ∧ (p.u+p.v)%2=1))

instance (p q : Grid) : Decidable (Diag p q) :=
  inferInstanceAs (Decidable ((p.u+1=q.u ∨ q.u+1=p.u) ∧ (p.v+1=q.v ∨ q.v+1=p.v)))

theorem check_chain (L : List Grid)
    (h : ∀ i : Fin (L.length-1), Diag (getElem L i.val (by omega)) (getElem L (i.val+1) (by omega))) : Chain Diag L := by
  intro i hi
  exact h ⟨i,by omega⟩

def laterBase1 : PathCert (startGrid 1) (endGrid 1) (diamondPoint 1 2) where
  nodes := base1Nodes
  first := rfl
  last := rfl
  adjacent := check_chain base1Nodes (by decide)
  noRepeat := by decide
  exactly := by
    intro p
    constructor
    · intro h
      have F : base1Nodes.all (fun x => decide (diamondPoint 1 2 x)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.1 F p h)
    · intro ho
      have hu := ho.1
      have hv := ho.2.1
      have F : ∀ u : Fin 3, ∀ v : Fin 5, diamondPoint 1 2 ⟨u.val,v.val⟩ →
          (⟨u.val,v.val⟩ : Grid) ∈ base1Nodes := by decide
      exact F ⟨p.u,by omega⟩ ⟨p.v,by omega⟩ ho

def laterBase2 : PathCert (startGrid 2) (endGrid 2) (diamondPoint 2 3) where
  nodes := base2Nodes
  first := rfl
  last := rfl
  adjacent := check_chain base2Nodes (by decide)
  noRepeat := by decide
  exactly := by
    intro p
    constructor
    · intro h
      have F : base2Nodes.all (fun x => decide (diamondPoint 2 3 x)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.1 F p h)
    · intro ho
      have hu := ho.1
      have hv := ho.2.1
      have F : ∀ u : Fin 5, ∀ v : Fin 7, diamondPoint 2 3 ⟨u.val,v.val⟩ →
          (⟨u.val,v.val⟩ : Grid) ∈ base2Nodes := by decide
      exact F ⟨p.u,by omega⟩ ⟨p.v,by omega⟩ ho

noncomputable def laterPath (a : Nat) (ha : 1≤a) :
    PathCert (startGrid a) (endGrid a) (diamondPoint a (a+1)) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : 3≤a
    · exact laterStep a h (ih (a-2) (by omega) (by omega))
    · by_cases h1 : a=1
      · subst a; exact laterBase1
      · have h2 : a=2 := by omega
        subst a; exact laterBase2

theorem chain_route (a start last : Nat) (l : List Nat) (h : Chain (Adj a) (start::l))
    (e : (start::l).getLast?=some last) (r : Adj a last start) :
    Route a start start l := by
  suffices H : ∀ x l, Chain (Adj a) (x::l) → (x::l).getLast?=some last →
      Route a start x l by exact H start l h e
  intro x l
  induction l generalizing x with
  | nil =>
    intro _ E
    simp only [List.getLast?_singleton,Option.some.injEq] at E
    simpa only [Route,E] using r
  | cons y l ih =>
    intro H E
    have F := H 0 (by simp)
    have G : Chain (Adj a) (y::l) := by
      intro i hi
      exact H (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)
    exact ⟨F,ih y G (by simpa using E)⟩

theorem later_size (a : Nat) : diamondSize a (a+1)=2*a*(a+1)+(2*a+1) := by
  rw [central_eq]
  simp only [diamondSize,Nat.add_mul,Nat.one_mul]
  omega

theorem closing_seam (a : Nat) (ha : 3≤a) :
    Adj a (labelOf a (endGrid a)) (labelOf a (startGrid a)) := by
  obtain ⟨hh,hw,hp,_⟩ := midRow_specs a ha
  have H : diamondPoint a (a+1) (startGrid a) := by
    simp only [startGrid,diamondPoint]
    omega
  have K : diamondPoint a (a+1) (endGrid a) := by
    simp only [endGrid,diamondPoint]
    omega
  have P := (diamond_label_full a (a+1) _ (by omega) H).2
  have Q := (diamond_label_full a (a+1) _ (by omega) K).2
  simp only [startGrid,endGrid,Nat.mul_add,Nat.mul_one] at P Q
  unfold Adj
  simp only [startGrid,endGrid]
  omega

theorem later_central (a : Nat) (ha : 3≤a) : Hamiltonian a (2*a*(a+1)+(2*a+1)) := by
  rw [← later_size]
  let P := laterPath a (by omega)
  let f := labelOf a
  let l := P.nodes.map f
  have F := head_map f _ _ P.first
  have L := last_map f _ _ P.last
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 F
  have Ch : Chain (Adj a) l := chain_map _ _ _ _ P.adjacent (fun p q hp hq h =>
    diag_adj a (a+1) p q (by omega) ((P.exactly p).1 hp) ((P.exactly q).1 hq) h)
  have Hn : l.Nodup := nodup_map_on f _ P.noRepeat (by
    intro x y hx hy E
    have X := coords_of_label a (a+1) x (by omega) ((P.exactly x).1 hx)
    have Y := coords_of_label a (a+1) y (by omega) ((P.exactly y).1 hy)
    exact X ▸ Y ▸ congrArg (coords a) E)
  have M : ∀ x, x ∈ l ↔ x<diamondSize a (a+1) := by
    intro x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hx
      exact (diamond_label_full a (a+1) p (by omega) ((P.exactly p).1 hp)).1
    · intro hx
      exact List.mem_map.2 ⟨coords a x,(P.exactly _).2 (coords_label_full a (a+1) x (by omega) hx).1,
        labelOf_coords a (a+1) x (by omega) hx⟩
  change l = f (startGrid a)::t at ht
  change l.getLast?=some (f (endGrid a)) at L
  rw [ht] at L Ch Hn M
  refine ⟨f (startGrid a),t,?_,Hn,M, chain_route a _ _ _ Ch L (closing_seam a ha)⟩
  unfold diamondSize
  have Bound := Nat.mul_le_mul_left (a+1) (show 1≤2*a+1 by omega)
  simp only [Nat.mul_one] at Bound
  omega

#print axioms later_central

end Toeplitz
