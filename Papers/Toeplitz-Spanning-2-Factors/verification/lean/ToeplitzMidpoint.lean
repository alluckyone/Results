import Std
namespace ToeplitzMidpoint

/-- Input u is twice the prefix; C is the quarter-scaled reference.
The output is the unscaled rounded integer. -/
def round (u C : Int) : Int :=
  if u % 2 = 0 then u/2 else if 2*u < C then u/2+1 else u/2

theorem round_error (u C : Int) :
    -1 ≤ 2*round u C-u ∧ 2*round u C-u ≤ 1 := by
  unfold round
  split
  · omega
  · split <;> omega

theorem round_up_tie (u C : Int) (h : 2*round u C-u=1) : 2*u<C := by
  unfold round at h
  split at h
  · omega
  · split at h <;> omega

theorem round_down_tie (u C : Int) (hodd : C%2=1) (h : 2*round u C-u= -1) : C<2*u := by
  unfold round at h
  split at h
  · omega
  · split at h <;> omega

theorem round_pin (v C : Int) : round (2*v) C = v := by
  unfold round
  split <;> omega

/-- A shared midpoint preserves each pair-sum unit window. -/
theorem preserve_window (u v A B L : Int)
    (hu : A%2=1) (hv : B%2=1) (hc : A+B=4*L+2)
    (hl : 2*L≤u+v) (hh : u+v≤2*L+2) :
    L ≤ round u A+round v B ∧ round u A+round v B≤L+1 := by
  have ea := round_error u A
  have eb := round_error v B
  constructor
  · by_cases F : L ≤ round u A+round v B
    · exact F
    · have H₁ : 2*round u A-u= -1 := by omega
      have H₂ : 2*round v B-v= -1 := by omega
      have U := round_down_tie u A hu H₁
      have V := round_down_tie v B hv H₂
      omega
  · by_cases F : round u A+round v B≤L+1
    · exact F
    · have H₁ : 2*round u A-u=1 := by omega
      have H₂ : 2*round v B-v=1 := by omega
      have U := round_up_tie u A H₁
      have V := round_up_tie v B H₂
      omega

/-- at the left side: prefix ends on class i; at the right: on class i+1. -/
def window (left : Bool) (l : Int) : Int := if left then 2*l else 2*l-1

theorem common_midpoint (startsLeft endsLeft : Bool) (k l A B : Int)
    (hcount : k-l = if startsLeft=endsLeft then if startsLeft then 1 else -1 else 0)
    (hcenter : A+B=if startsLeft then -2 else 2) :
    (4*k+A)+(4*l+B) = 4*window endsLeft l+2 := by
  cases startsLeft <;> cases endsLeft <;> simp [window] at * <;> omega

/-- A cut's signed imbalance and unsigned crossing weight. -/
def signCut (left : Bool) (x y l : Int) : Int := if left then x+y-2*l else -(x+y-2*l)

theorem edge_window (left : Bool) (x y l : Int) :
    (0 ≤ signCut left x y l ∧ signCut left x y l ≤ 1) ↔
      (window left l ≤ x+y ∧ x+y≤window left l+1) := by
  cases left <;> simp [window, signCut] <;> omega

/-- For a path vertex in class i, incoming and outgoing weights
are the prefix increment. Boundary cuts have imbalance zero. -/
theorem left_incidence (before after y l : Int) :
    signCut false before y l + signCut true after y l = after-before := by
  simp [signCut]; omega

/-- For a path vertex in class i+1, its interface contribution
is the complement of its prefix increment to degree 2. -/
theorem right_incidence (x before after l : Int) :
    signCut true x before l + signCut false x after (l+1) = 2-after+before := by
  simp [signCut]; omega

theorem reconstruct_degree_two (before after y l x t : Int) :
    (signCut false before y l+signCut true after y l) +
    (signCut true x before t+signCut false x after (t+1)) = 2 := by
  rw [left_incidence,right_incidence]
  omega

theorem endpoint_balance (u v l : Int) (h : u+v=2*l) :
    ∀ b, signCut b u v l=0 := by
  intro b; cases b <;> simp [signCut] <;> omega

/-- A function on any prefix-index set, any family of cuts and any
pinned endpoints can be rounded simultaneously. -/
theorem round_system {ι χ : Type} (X M : ι → Int) (a b : χ → ι) (L : χ → Int)
    (P : ι → Prop) (value : ι → Int)
    (href : ∀ i,M i % 2=1)
    (hc : ∀ e,M (a e)+M (b e)=4*L e+2)
    (hbound : ∀ e,2*L e≤X (a e)+X (b e) ∧ X (a e)+X (b e)≤2*L e+2)
    (hpin : ∀ i,P i → X i=2*value i) :
    ∃ Y : ι→Int,
      (∀ i,P i → Y i=value i) ∧
      (∀ e,L e≤Y (a e)+Y (b e) ∧ Y (a e)+Y (b e)≤L e+1) := by
  refine ⟨fun i => round (X i) (M i), ?_, ?_⟩
  · intro i h
    change round (X i) (M i)=value i
    rw [hpin i h,round_pin]
  · intro e
    exact preserve_window _ _ _ _ _ (href _) (href _) (hc e) (hbound e).1 (hbound e).2

#print axioms common_midpoint
#print axioms reconstruct_degree_two
#print axioms round_system

/-- Propagating x_i+x_(i+1)=rhs_i along the list of interfaces. -/
def propagate : List Int → Int → Int
  | [], x => x
  | r::rs, x => propagate rs (r-x)

theorem propagate_shift (rs : List Int) (x y : Int) :
    propagate rs x = if rs.length%2=0 then propagate rs y+x-y else propagate rs y-x+y := by
  induction rs generalizing x y with
  | nil => simp [propagate]; omega
  | cons r rs ih =>
    simp only [List.length_cons,propagate]
    have H := ih (r-x) (r-y)
    by_cases p : rs.length%2=0
    · have q : (rs.length+1)%2≠0 := by omega
      simp only [if_pos p,if_neg q] at H ⊢
      omega
    · have q : (rs.length+1)%2=0 := by omega
      simp only [if_neg p,if_pos q] at H ⊢
      omega

theorem propagate_even (rs : List Int) (x : Int)
    (hr : ∀ r∈rs,r%2=0) (hx : x%2=0) :
    propagate rs x%2=0 := by
  induction rs generalizing x with
  | nil => exact hx
  | cons r rs ih =>
    change propagate rs (r-x)%2=0
    have hp := hr r (by simp)
    apply ih _ _ (by omega)
    intro s hs
    exact hr s (by simp [hs])

theorem odd_cycle_pins (rs : List Int) (hodd : rs.length%2=1)
    (heven : ∀ r∈rs,r%2=0) :
    ∃ x : Int, propagate rs x=x ∧ ∀ y,propagate rs y=y → y=x := by
  let x := propagate rs 0/2
  have E := propagate_even rs 0 heven (by decide)
  have S (y : Int) : propagate rs y=propagate rs 0-y := by
    rw [propagate_shift rs y 0,if_neg (by omega)]
    omega
  refine ⟨x,?_,?_⟩
  · rw [S]
    dsimp [x]
    omega
  · intro y hy
    rw [S] at hy
    dsimp [x]
    omega

theorem periodic_quarters (rs : List Int) (x : Int)
    (hr : ∀ r∈rs,r%4=2) :
    propagate rs x%4 = if rs.length%2=0 then x%4 else (2-x)%4 := by
  induction rs generalizing x with
  | nil => simp [propagate]
  | cons r rs ih =>
    simp only [List.length_cons,propagate]
    have p₀ := hr r (by simp)
    have h := ih (r-x) (by intro s hs; exact hr s (by simp [hs]))
    by_cases q : rs.length%2=0
    · have qq : (rs.length+1)%2≠0 := by omega
      simp only [if_pos q, if_neg qq] at h ⊢
      omega
    · have qq : (rs.length+1)%2=0 := by omega
      simp only [if_neg q, if_pos qq] at h ⊢
      omega

/-- For center equation RHS ±2, the cyclic solution begins with an odd
quarter-coordinate and every propagation step preserves its mod-4 class. -/
theorem odd_cycle_centers (rs : List Int) (hodd : rs.length%2=1)
    (hquarters : ∀ r∈rs,r%4=2) :
    ∃ x : Int, x%2=1 ∧ propagate rs x=x ∧
      ∀ y,propagate rs y=y → y=x := by
  obtain ⟨x,hx,H⟩ := odd_cycle_pins rs hodd (by
    intro r hr
    have := hquarters r hr
    omega)
  refine ⟨x,?_,hx,H⟩
  have u := periodic_quarters rs 0 hquarters
  have v := propagate_shift rs x 0
  simp only [if_neg (by omega : rs.length%2≠0)] at u v
  omega

theorem quarters_step (r x : Int) (hr : r%4=2) (hx : x%2=1) :
    (r-x)%4=x%4 := by omega

#print axioms odd_cycle_pins
#print axioms odd_cycle_centers


/-- Round the nonnegative remainder r in a positive common denominator d.
Here q is the floor and c is a quarter-scaled reference. -/
def nearest (d q r c : Int) : Int :=
  if 2*r<d then q else if d<2*r then q+1 else if 4*q+2<c then q+1 else q

def residual (d q r c : Int) : Int := if nearest d q r c=q then r else r-d

theorem nearest_decompose (d q r c : Int) :
    d*nearest d q r c+residual d q r c=d*q+r := by
  unfold residual nearest
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i h'
    · simp [h,h',Int.mul_add]; omega
    · split <;> rename_i h''
      · simp [h,h',h'',Int.mul_add]; omega
      · simp [h,h',h'']

theorem residual_bounds (d q r c : Int) (hr : 0≤r) (hh : r<d) :
    -d≤2*residual d q r c ∧ 2*residual d q r c≤d := by
  unfold residual nearest
  split <;> rename_i h
  · simp [h]; omega
  · split <;> rename_i h'
    · omega
    · split <;> rename_i h''
      · omega
      · omega

theorem residual_pos_eq (d q r c : Int) (_hr : 0≤r) (hh : r<d)
    (hc : c%2=1) (h : 2*residual d q r c=d) :
    nearest d q r c=q ∧ c<4*q+2 := by
  unfold residual at h
  unfold nearest at h ⊢
  split <;> rename_i ht
  · simp [ht] at h <;> omega
  · split <;> rename_i ht'
    · simp [ht,ht'] at h <;> omega
    · split <;> rename_i ht''
      · simp [ht,ht',ht''] at h <;> omega
      · constructor
        · rfl
        · omega

theorem residual_neg_eq (d q r c : Int) (hr : 0≤r) (hh : r<d)
    (h : 2*residual d q r c= -d) :
    nearest d q r c=q+1 ∧ 4*q+2<c := by
  unfold residual at h
  unfold nearest at h ⊢
  split <;> rename_i ht
  · simp [ht] at h <;> omega
  · split <;> rename_i ht'
    · simp [ht,ht'] at h <;> omega
    · split <;> rename_i ht''
      · exact ⟨rfl,ht''⟩
      · simp [ht,ht',ht''] at h <;> omega

/-- The same window theorem for arbitrary rational coordinates with common
positive denominator d, with no half-integrality hypothesis. -/
theorem nearest_window (d p q r s A B L : Int)
    (hr : 0≤r) (hrd : r<d) (hs : 0≤s) (hsd : s<d)
    (ha : A%2=1) (hb : B%2=1) (hm : A+B=4*L+2)
    (lower : 0≤d*(p+q-L)+r+s) (upper : d*(p+q-L)+r+s≤d) :
    L≤nearest d p r A+nearest d q s B ∧
      nearest d p r A+nearest d q s B≤L+1 := by
  have D : 0≤d := by omega
  let X := nearest d p r A
  let Y := nearest d q s B
  let R := residual d p r A
  let S := residual d q s B
  have H₁ : -d≤2*R ∧ 2*R≤d := residual_bounds _ _ _ _ hr hrd
  have H₂ : -d≤2*S ∧ 2*S≤d := residual_bounds _ _ _ _ hs hsd
  have E₁ : d*X+R=d*p+r := nearest_decompose _ _ _ _
  have E₂ : d*Y+S=d*q+s := nearest_decompose _ _ _ _
  have E : d*(X+Y-L)+R+S=d*(p+q-L)+r+s := by
    simp only [Int.mul_sub,Int.mul_add]
    omega
  change L≤X+Y ∧ X+Y≤L+1
  constructor
  · by_cases F : L≤X+Y
    · exact F
    · have V : d*(X+Y-L)≤ -d := by
        have M := Int.mul_le_mul_of_nonneg_left (show X+Y-L≤ -1 by omega) D
        simpa using M
      have RP : 2*R=d := by omega
      have SP : 2*S=d := by omega
      have I : X=p ∧ A<4*p+2 := residual_pos_eq _ _ _ _ hr hrd ha RP
      have J : Y=q ∧ B<4*q+2 := residual_pos_eq _ _ _ _ hs hsd hb SP
      omega
  · by_cases F : X+Y≤L+1
    · exact F
    · have V : 2*d≤d*(X+Y-L) := by
        have M := Int.mul_le_mul_of_nonneg_left (show 2≤X+Y-L by omega) D
        rwa [Int.mul_comm d 2] at M
      have RN : 2*R= -d := by omega
      have SN : 2*S= -d := by omega
      have I : X=p+1 ∧ 4*p+2<A := residual_neg_eq _ _ _ _ hr hrd RN
      have J : Y=q+1 ∧ 4*q+2<B := residual_neg_eq _ _ _ _ hs hsd SN
      omega

#print axioms nearest_window


theorem nearest_pin (d q c : Int) (hd : 0<d) : nearest d q 0 c=q := by
  simp [nearest,hd]

/-- Rational prefixes stored as a floor and a remainder, with a common
positive denominator. The same range and pin system is preserved. -/
theorem nearest_system {ι χ : Type} (d : Int) (Q R M : ι→Int)
    (a b : χ→ι) (L : χ→Int) (P : ι→Prop) (value : ι→Int)
    (hd : 0<d) (hr : ∀ i,0≤R i ∧ R i<d) (href : ∀ i,M i%2=1)
    (hc : ∀ e,M (a e)+M (b e)=4*L e+2)
    (hbound : ∀ e, let z := d*(Q (a e)+Q (b e)-L e)+R (a e)+R (b e); 0≤z ∧ z≤d)
    (hpin : ∀ i,P i → Q i=value i ∧ R i=0) :
    ∃ Y : ι→Int,
      (∀ i,P i → Y i=value i) ∧
      (∀ e,L e≤Y (a e)+Y (b e) ∧ Y (a e)+Y (b e)≤L e+1) := by
  refine ⟨fun i => nearest d (Q i) (R i) (M i), ?_, ?_⟩
  · intro i h
    change nearest d (Q i) (R i) (M i)=value i
    rw [(hpin i h).1,(hpin i h).2,nearest_pin _ _ _ hd]
  · intro e
    exact nearest_window d _ _ _ _ _ _ _ (hr _).1 (hr _).2
      (hr _).1 (hr _).2 (href _) (href _) (hc e) (hbound e).1 (hbound e).2

structure PrefixCut (ι : Type) where
  left : Bool
  x : ι
  y : ι
  l : Int

def PrefixCut.lo (c : PrefixCut ι) : Int := window c.left c.l
def PrefixCut.weight (c : PrefixCut ι) (Y : ι→Int) : Int :=
  signCut c.left (Y c.x) (Y c.y) c.l

structure VertexCuts (ι : Type) where
  pre : ι
  post : ι
  forwardOther : ι
  backwardOther : ι
  forwardCount : Int
  backwardCount : Int

def VertexCuts.fIn (p : VertexCuts ι) : PrefixCut ι :=
  ⟨false,p.pre,p.forwardOther,p.forwardCount⟩
def VertexCuts.fOut (p : VertexCuts ι) : PrefixCut ι :=
  ⟨true,p.post,p.forwardOther,p.forwardCount⟩
def VertexCuts.bIn (p : VertexCuts ι) : PrefixCut ι :=
  ⟨true,p.backwardOther,p.pre,p.backwardCount⟩
def VertexCuts.bOut (p : VertexCuts ι) : PrefixCut ι :=
  ⟨false,p.backwardOther,p.post,p.backwardCount+1⟩

theorem VertexCuts.degree (p : VertexCuts ι) (Y : ι→Int) :
    (p.fIn.weight Y+p.fOut.weight Y)+(p.bIn.weight Y+p.bOut.weight Y)=2 :=
  reconstruct_degree_two _ _ _ _ _ _

/-- Reconstruction for an indexed cut layout. Internal cuts provide actual
edge weights; endpoint cuts are removed because their weights are zero.
The layout conditions identify these four values as a vertex's incident
weights, with possible zero boundary slots. -/
theorem reconstruct_layout {ι χ ν β : Type}
    (cut : χ→PrefixCut ι) (vertex : ν→VertexCuts ι) (boundary : β→PrefixCut ι)
    (Y : ι→Int)
    (hbound : ∀ e,(cut e).lo≤Y (cut e).x+Y (cut e).y ∧
      Y (cut e).x+Y (cut e).y≤(cut e).lo+1)
    (hboundary : ∀ e,Y (boundary e).x+Y (boundary e).y=2*(boundary e).l) :
    (∀ e,(cut e).weight Y=0 ∨ (cut e).weight Y=1) ∧
    (∀ e,(boundary e).weight Y=0) ∧
    (∀ v,
      ((vertex v).fIn.weight Y+(vertex v).fOut.weight Y) +
      ((vertex v).bIn.weight Y+(vertex v).bOut.weight Y)=2) := by
  refine ⟨?_,?_,fun v => (vertex v).degree Y⟩
  · intro e
    have H := (edge_window (cut e).left (Y (cut e).x) (Y (cut e).y) (cut e).l).2 (hbound e)
    change (cut e).weight Y ≥ 0 ∧ (cut e).weight Y≤1 at H
    omega
  · intro e
    exact endpoint_balance _ _ _ (hboundary e) _

#print axioms nearest_system
#print axioms reconstruct_layout


/-- On two interleaved residue classes, the union path has precisely the
consecutive cross-class edges (no edge skips a vertex), assuming the gap
between the representatives equals one of the two positive jumps. -/
theorem interface_adjacency (a b x y i j : Int) (ha : 0<a) (hab : a<b)
    (hgap : y-x=a ∨ y-x=b) :
    (let d := (y+j*(a+b))-(x+i*(a+b)); d=a ∨ d=b ∨ d= -a ∨ d= -b)
      ↔ j=i ∨ j+1=i := by
  have M : 0≤a+b := by omega
  have A : (y+j*(a+b))-(x+i*(a+b)) =
      y-x+(j-i)*(a+b) := by
    rw [Int.sub_mul]; omega
  dsimp
  rw [A]
  constructor
  · intro H
    by_cases F : j=i
    · exact Or.inl F
    · by_cases G : j+1=i
      · exact Or.inr G
      · by_cases K : 1≤j-i
        · have Z := Int.mul_le_mul_of_nonneg_right K M
          simp only [Int.one_mul] at Z
          omega
        · have Z := Int.mul_le_mul_of_nonneg_right (show j-i≤ -2 by omega) M
          have ZZ : (-2:Int)*(a+b)= -2*a + -2*b := Int.mul_add ..
          rw [ZZ] at Z
          omega
  · rintro (F|G)
    · rw [F,Int.sub_self,Int.zero_mul,Int.add_zero]
      omega
    · have T : j-i= -1 := by omega
      rw [T,Int.neg_mul,Int.one_mul]
      omega

/-- The end-to-end algebraic certificate for a layout supplied by an
ordered cyclic-interface graph. The geometry-to-layout instantiation,
which specifies actual edge indexing, is a separate obligation. -/
theorem round_reconstruct_layout {ι χ ν β : Type}
    (d : Int) (Q R M : ι→Int)
    (cut : χ→PrefixCut ι) (vertex : ν→VertexCuts ι) (boundary : β→PrefixCut ι)
    (P : ι→Prop) (value : ι→Int)
    (hd : 0<d) (hr : ∀ i,0≤R i ∧ R i<d) (href : ∀ i,M i%2=1)
    (hc : ∀ e,M (cut e).x+M (cut e).y=4*(cut e).lo+2)
    (hbound : ∀ e,
      let z := d*(Q (cut e).x+Q (cut e).y-(cut e).lo)+R (cut e).x+R (cut e).y
      0≤z ∧ z≤d)
    (hpin : ∀ i,P i → Q i=value i ∧ R i=0)
    (hboundary : ∀ e,P (boundary e).x ∧ P (boundary e).y ∧
      value (boundary e).x+value (boundary e).y=2*(boundary e).l) :
    ∃ Y : ι→Int,
      (∀ i,P i → Y i=value i) ∧
      (∀ e,(cut e).weight Y=0 ∨ (cut e).weight Y=1) ∧
      (∀ e,(boundary e).weight Y=0) ∧
      (∀ v,
        ((vertex v).fIn.weight Y+(vertex v).fOut.weight Y) +
        ((vertex v).bIn.weight Y+(vertex v).bOut.weight Y)=2) := by
  obtain ⟨Y,HP,HB⟩ := nearest_system d Q R M (fun e => (cut e).x)
    (fun e => (cut e).y) (fun e => (cut e).lo) P value hd hr href hc hbound hpin
  refine ⟨Y,HP,reconstruct_layout cut vertex boundary Y HB ?_⟩
  intro e
  rw [HP _ (hboundary e).1,HP _ (hboundary e).2.1]
  exact (hboundary e).2.2

#print axioms interface_adjacency
#print axioms round_reconstruct_layout


/-- Edge set of the finite Toeplitz graph, with the smaller label first. -/
def FiniteEdge (n a b x y : Int) : Prop :=
  0≤x ∧ x<y ∧ y<n ∧ (y-x=a ∨ y-x=b)

/-- The centered prefix graph's edges, including one pin if appropriate. -/
def PrefixEdge (n a b u v : Int) : Prop :=
  -(a+b)≤u ∧ u<v ∧ 0≤v ∧ v<n ∧ u<n-(a+b) ∧ (v-u=a ∨ v-u=b)

/-- An exact label-level equivalence; the forward map sends (x,y) to
(y-m,x), and the inverse sends (u,v) to (v,u+m). -/
theorem edge_prefix_bijection (n a b u v : Int) (ha : 0<a) (hab : a<b) :
    PrefixEdge n a b u v ↔ FiniteEdge n a b v (u+a+b) := by
  unfold PrefixEdge FiniteEdge
  omega

theorem edge_prefix_inverse (n a b x y : Int) (ha : 0<a) (hab : a<b) :
    FiniteEdge n a b x y ↔ PrefixEdge n a b (y-(a+b)) x := by
  rw [edge_prefix_bijection _ _ _ _ _ ha hab]
  have H : y-(a+b)+a+b=y := by omega
  rw [H]

/-- The graph on unpinned prefix labels is the smaller Toeplitz graph. -/
theorem prefix_internal (n a b u v : Int) (ha : 0<a) (hab : a<b)
    (hu : 0≤u) (hv : v<n-(a+b)) :
    PrefixEdge n a b u v ↔ FiniteEdge (n-(a+b)) a b u v := by
  unfold PrefixEdge FiniteEdge
  omega

theorem prefix_edge_pin_exclusion (n a b u v : Int) (h : PrefixEdge n a b u v) :
    ¬ (u<0 ∧ v<0) ∧ ¬ (n-(a+b)≤u ∧ n-(a+b)≤v) := by
  unfold PrefixEdge at h
  omega

/-- Let r_i be the representative of an interface start class and
r_(i+1) the result of moving by a modulo a+b. Their unsigned gap is
one of a,b. -/
theorem consecutive_residue_gap (a b x : Int) (ha : 0<a) (hab : a<b)
    (hx : 0≤x ∧ x<a+b) :
    ((x+a)%(a+b))-x=a ∨ x-((x+a)%(a+b))=b := by
  by_cases H : x+a < a+b
  · left
    rw [Int.emod_eq_of_lt (by omega) H]
    omega
  · right
    have E : x+a=(x-b)+(a+b) := by omega
    rw [E,Int.add_emod_self,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Every graph edge joins two classes adjacent in the modular +a order;
this formulation requires no coprimality assumption. -/
theorem edge_consecutive_residue {n a b x y : Int}
    (h : FiniteEdge n a b x y) :
    (x+a)%(a+b)=y%(a+b) ∨ (y+a)%(a+b)=x%(a+b) := by
  rcases h.2.2.2 with H|H
  · exact Or.inl (congrArg (fun t => t%(a+b)) (show x+a=y by omega))
  · right
    rw [show y+a=x+(a+b) by omega,Int.add_emod_self]

#print axioms edge_prefix_bijection
#print axioms consecutive_residue_gap
#print axioms edge_consecutive_residue

end ToeplitzMidpoint
