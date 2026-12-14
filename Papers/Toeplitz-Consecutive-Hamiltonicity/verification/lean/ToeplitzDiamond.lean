import ToeplitzObstruction

namespace Toeplitz

def diamondSize (a b : Nat) := b*(2*a+1)+a

structure Grid where
  u : Nat
  v : Nat
  deriving DecidableEq, Repr

def diamondPoint (a b : Nat) (p : Grid) : Prop :=
  p.u ≤ 2*a ∧ p.v ≤ 2*b ∧ (p.u+p.v)%2=1

def coords (a x : Nat) : Grid :=
  let m := 2*a+1
  let t := x/m
  let r := x%m
  if r<a then ⟨2*(a-r)-1,2*t⟩ else ⟨2*(2*a-r),2*t+1⟩

def labelOf (a : Nat) (p : Grid) : Nat := ((2*a+1)*(p.v+1)-p.u)/2-1

theorem coords_label_full (a b x : Nat) (ha : 0<a) (hx : x < diamondSize a b) :
    diamondPoint a b (coords a x) ∧
    2*(x+1)+(coords a x).u=(2*a+1)*((coords a x).v+1) := by
  let m := 2*a+1
  let t := x/m
  let r := x%m
  have hdecomp : x = t*m+r := by
    have H := Nat.mod_add_div x m
    rw [Nat.mul_comm, Nat.add_comm] at H
    exact H.symm
  have hr : r<m := Nat.mod_lt x (by unfold m; omega)
  have ht : t≤b := by
    by_cases hb : t≤b
    · exact hb
    · have E := Nat.mul_le_mul_right m (show b+1≤t by omega)
      rw [Nat.add_mul,Nat.one_mul] at E
      have K : (m : Nat) = 2*a+1 := rfl
      change x < b*m+a at hx
      omega
  have H : coords a x = if r<a then ⟨2*(a-r)-1,2*t⟩ else ⟨2*(2*a-r),2*t+1⟩ := rfl
  rw [H]
  have E : t*m*2 = m*(2*t) := by
    rw [Nat.mul_comm t m,Nat.mul_assoc,Nat.mul_comm t 2]
  split
  · rename_i hl
    simp only [diamondPoint,Nat.mul_add,Nat.mul_one]
    rw [← E]
    have K : (m : Nat) = 2*a+1 := rfl
    omega
  · rename_i hl
    have ht' : t<b := by
      change x < b*m+a at hx
      by_cases he : t=b
      · rw [he] at hdecomp; omega
      · omega
    simp only [diamondPoint,Nat.mul_add,Nat.mul_one]
    rw [← E]
    have K : (m : Nat) = 2*a+1 := rfl
    omega

theorem labelOf_coords (a b x : Nat) (ha : 0<a) (hx : x<diamondSize a b) :
    labelOf a (coords a x)=x := by
  have H := (coords_label_full a b x ha hx).2
  unfold labelOf
  omega

theorem diamond_rep_unique (a x : Nat) {p q : Grid}
    (ph : p.u≤2*a) (qh : q.u≤2*a)
    (P : 2*(x+1)+p.u=(2*a+1)*(p.v+1))
    (Q : 2*(x+1)+q.u=(2*a+1)*(q.v+1)) : p=q := by
  cases p with
  | mk u v =>
    cases q with
    | mk j k =>
      simp only [Nat.mul_add,Nat.mul_one] at *
      rcases Nat.lt_trichotomy v k with h|rfl|h
      · have H := Nat.mul_le_mul_left (2*a+1) (show v+1≤k by omega)
        rw [Nat.mul_add,Nat.mul_one] at H
        omega
      · congr 1; omega
      · have H := Nat.mul_le_mul_left (2*a+1) (show k+1≤v by omega)
        rw [Nat.mul_add,Nat.mul_one] at H
        omega

theorem diamond_label_full (a b : Nat) (p : Grid) (_ha : 0<a)
    (h : diamondPoint a b p) :
    labelOf a p < diamondSize a b ∧
    2*(labelOf a p+1)+p.u=(2*a+1)*(p.v+1) := by
  obtain ⟨hu,hv,hpar⟩ := h
  let m := 2*a+1
  have hm : (m:Nat)=2*a+1 := rfl
  let M := m*(p.v+1)
  have hlo : m ≤ M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1≤p.v+1 by omega)
  have hMmod : M%2 = (p.v+1)%2 := by
    have P : m%2=1 := by omega
    rw [show M=m*(p.v+1) by rfl, Nat.mul_mod, P, Nat.one_mul, Nat.mod_mod]
  have hEven : (M-p.u)%2=0 := by omega
  have hTop : m*(2*b+1)=2*(b*m+a)+1 := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,Nat.mul_comm m b]
    omega
  have hM : M≤2*(b*m+a)+1 :=
    hTop ▸ Nat.mul_le_mul_left m (show p.v+1≤2*b+1 by omega)
  change (M-p.u)/2-1 < b*m+a ∧ 2*((M-p.u)/2-1+1)+p.u=M
  omega

theorem coords_of_label (a b : Nat) (p : Grid) (ha : 0<a)
    (h : diamondPoint a b p) : coords a (labelOf a p)=p := by
  obtain ⟨hx,hl⟩ := diamond_label_full a b p ha h
  have H := coords_label_full a b (labelOf a p) ha hx
  exact diamond_rep_unique a _ H.1.1 h.1 H.2 hl

def Diag (p q : Grid) : Prop :=
  (p.u+1=q.u ∨ q.u+1=p.u) ∧ (p.v+1=q.v ∨ q.v+1=p.v)

def Seam (a : Nat) (p q : Grid) : Prop :=
  (p.u=0 ∧ q.u=2*a ∨ q.u=0 ∧ p.u=2*a) ∧
  (p.v=q.v ∨ p.v+2=q.v ∨ q.v+2=p.v)

theorem diag_symm {p q : Grid} (h : Diag p q) : Diag q p := by
  exact ⟨h.1.symm,h.2.symm⟩

theorem grid_edges (a b x y : Nat) (ha : 0<a)
    (hx : x<diamondSize a b) (hy : y<diamondSize a b)
    (he : Adj a x y) : Diag (coords a x) (coords a y) ∨ Seam a (coords a x) (coords a y) := by
  have X := coords_label_full a b x ha hx
  have Y := coords_label_full a b y ha hy
  let p := coords a x
  let q := coords a y
  have hpu : p.u≤2*a := X.1.1
  have hqu : q.u≤2*a := Y.1.1
  have xp : 2*(x+1)+p.u=(2*a+1)*(p.v+1) := X.2
  have yq : 2*(y+1)+q.u=(2*a+1)*(q.v+1) := Y.2
  suffices aux : ∀ u v j k i l : Nat, u≤2*a → j≤2*a →
      2*(i+1)+u=(2*a+1)*(v+1) → 2*(l+1)+j=(2*a+1)*(k+1) →
      (i+a=l ∨ i+(a+1)=l) →
      Diag ⟨u,v⟩ ⟨j,k⟩ ∨ Seam a ⟨u,v⟩ ⟨j,k⟩ by
    rcases he with h|h|h|h
    · exact aux _ _ _ _ _ _ hpu hqu xp yq (Or.inl h)
    · rcases aux _ _ _ _ _ _ hqu hpu yq xp (Or.inl h) with hh|hh
      · exact Or.inl (diag_symm hh)
      · exact Or.inr ⟨hh.1.symm, by rcases hh.2 with h|h|h; exact Or.inl h.symm; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
    · exact aux _ _ _ _ _ _ hpu hqu xp yq (Or.inr h)
    · rcases aux _ _ _ _ _ _ hqu hpu yq xp (Or.inr h) with hh|hh
      · exact Or.inl (diag_symm hh)
      · exact Or.inr ⟨hh.1.symm, by rcases hh.2 with h|h|h; exact Or.inl h.symm; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
  intro u v j k i l hu hj h₁ h₂ hD
  simp only [Diag,Seam,Nat.mul_add,Nat.mul_one] at *
  have E : k=v ∨ k=v+1 ∨ k=v+2 := by
    by_cases B : k<v
    · have K := Nat.mul_le_mul_left (2*a+1) (show k+1≤v by omega)
      rw [Nat.mul_add,Nat.mul_one] at K
      omega
    · by_cases C : v+3≤k
      · have K := Nat.mul_le_mul_left (2*a+1) C
        simp only [Nat.mul_add,Nat.mul_succ,Nat.mul_zero,Nat.add_zero] at K
        have H : (2*a+1)*3 = 6*a+3 := by omega
        omega
      · omega
  have F : (2*a+1)*2=4*a+2 := by omega
  rcases E with E|E|E <;> rw [E] at h₂ <;>
    (try simp only [Nat.mul_add,Nat.mul_one,F] at h₂) <;> omega

theorem diag_adj (a b : Nat) (p q : Grid) (ha : 0<a)
    (hp : diamondPoint a b p) (hq : diamondPoint a b q) (h : Diag p q) :
    Adj a (labelOf a p) (labelOf a q) := by
  have P := (diamond_label_full a b p ha hp).2
  have Q := (diamond_label_full a b q ha hq).2
  obtain ⟨hx,hy⟩ := h
  unfold Adj
  rcases hy with E|E
  · rw [← E] at Q
    simp only [Nat.mul_add,Nat.mul_one] at P Q
    omega
  · rw [← E] at P
    simp only [Nat.mul_add,Nat.mul_one] at P Q
    omega

#print axioms coords_label_full
#print axioms coords_of_label
#print axioms grid_edges
#print axioms diag_adj


def transpose (p : Grid) : Grid := ⟨p.v,p.u⟩

theorem transpose_point (a : Nat) (p : Grid) (h : diamondPoint a a p) :
    diamondPoint a a (transpose p) := by
  obtain ⟨hu,hv,hp⟩ := h
  exact ⟨hv,hu,by simpa [transpose,Nat.add_comm] using hp⟩

def oddU (a x : Nat) : Bool := decide ((coords a x).u%2=1)
def transposeLabel (a x : Nat) : Nat := labelOf a (transpose (coords a x))

theorem transpose_bound (a x : Nat) (ha : 0<a) (hx : x<diamondSize a a) :
    transposeLabel a x<diamondSize a a :=
  (diamond_label_full a a _ ha (transpose_point a _ (coords_label_full a a x ha hx).1)).1

theorem transpose_involutive (a x : Nat) (ha : 0<a) (hx : x<diamondSize a a) :
    transposeLabel a (transposeLabel a x)=x := by
  unfold transposeLabel
  rw [coords_of_label a a _ ha (transpose_point a _ (coords_label_full a a x ha hx).1)]
  exact labelOf_coords a a x ha hx

theorem transpose_flip (a x : Nat) (ha : 0<a) (hx : x<diamondSize a a) :
    oddU a (transposeLabel a x) = !oddU a x := by
  unfold oddU transposeLabel
  rw [coords_of_label a a _ ha (transpose_point a _ (coords_label_full a a x ha hx).1)]
  obtain ⟨_,_,H⟩ := (coords_label_full a a x ha hx).1
  unfold transpose
  simp only
  by_cases h : (coords a x).u%2=1
  · have J : ¬ (coords a x).v%2=1 := by omega
    simp [h,J]
  · have J : (coords a x).v%2=1 := by omega
    simp [h,J]

theorem diamond_balanced (a : Nat) (ha : 0<a) :
    vertexScore (oddU a) (List.range (diamondSize a a)) = 0 := by
  let R := List.range (diamondSize a a)
  let s := transposeLabel a
  have hd : (R.map s).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj h e
    have Li := (List.mem_range.1 (List.getElem_mem (l := R) hi))
    have Lj := (List.mem_range.1 (List.getElem_mem (l := R) hj))
    have I := transpose_involutive a _ ha Li
    have J := transpose_involutive a _ ha Lj
    have E : R[i]=R[j] := I ▸ J ▸ congrArg s e
    simp [R] at E
    omega
  have hp : (R.map s).Perm R :=
    perm_of_nodup_members _ _ hd List.nodup_range (by
      intro v
      constructor
      · intro hv
        obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hv
        exact List.mem_range.2 (transpose_bound a x ha (List.mem_range.1 hx))
      · intro hv
        have H := List.mem_range.1 hv
        exact List.mem_map.2 ⟨s v,List.mem_range.2 (transpose_bound a v ha H),
          transpose_involutive a v ha H⟩)
  have inv : ∀ l : List Nat, l ⊆ R →
      vertexScore (oddU a) (l.map s) = - vertexScore (oddU a) l := by
    intro l hl
    induction l with
    | nil => simp [vertexScore]
    | cons y ys ih =>
      have Hy := transpose_flip a y ha (List.mem_range.1 (hl (by simp : y∈y::ys)))
      have H := ih (fun e he => hl (List.mem_cons_of_mem _ he))
      simp only [vertexScore,List.map_cons,List.sum_cons] at *
      have K : sign (oddU a (s y)) = -sign (oddU a y) := by
        change sign (oddU a (transposeLabel a y)) = _
        rw [Hy]
        cases oddU a y <;> decide
      rw [K,H]
      omega
  have H := inv R (fun _ h => h)
  have F := (hp.filter (oddU a)).length_eq
  rw [vertexScore_count,vertexScore_count,F,hp.length_eq] at H
  have S := vertexScore_count (oddU a) R
  change vertexScore (oddU a) R = 0
  omega

theorem diag_opposite (a x y : Nat) (h : Diag (coords a x) (coords a y)) :
    oddU a x ≠ oddU a y := by
  have H := h.1
  unfold oddU
  by_cases X : (coords a x).u%2=1
  · have Y : ¬ (coords a y).u%2=1 := by omega
    simp [X,Y]
  · have Y : (coords a y).u%2=1 := by omega
    simp [X,Y]

theorem seam_even (a x y : Nat) (h : Seam a (coords a x) (coords a y)) :
    oddU a x = false ∧ oddU a y = false := by
  have H := h.1
  have X : ¬ (coords a x).u%2=1 := by omega
  have Y : ¬ (coords a y).u%2=1 := by omega
  simp [oddU,X,Y]

theorem no_square_seams (a x : Nat) (l : List Nat) (ha : 0<a)
    (h : Witness a (diamondSize a a) x l) :
    ∀ e ∈ edges x x l, Diag (coords a e.1) (coords a e.2) := by
  obtain ⟨hd,hm,hr⟩ := h
  have pd := perm_of_nodup_members (x::l) (List.range (diamondSize a a)) hd List.nodup_range
    (by simpa only [List.mem_range] using hm)
  have VS := route_score (oddU a) x l
  have B := diamond_balanced a ha
  rw [vertexScore_count] at B
  rw [vertexScore_count,(pd.filter (oddU a)).length_eq,pd.length_eq,sum_weights] at VS
  have grid (e : Nat × Nat) (he : e ∈ edges x x l) :
      Diag (coords a e.1) (coords a e.2) ∨ Seam a (coords a e.1) (coords a e.2) := by
    have ⟨hl,ht⟩ := edges_mem he
    exact grid_edges a a _ _ ha ((hm _).1 hl) ((hm _).1 (List.mem_cons.2 ht)) (edges_adj he hr)
  have emptyP : (edges x x l).filter (pp (oddU a)) = [] := by
    cases H : (edges x x l).filter (pp (oddU a)) with
    | nil => rfl
    | cons e es =>
      have Hep : e ∈ (edges x x l).filter (pp (oddU a)) := by simp [H]
      obtain ⟨He,Hp⟩ := List.mem_filter.1 Hep
      rcases grid e He with D|S
      · simp only [pp,Bool.and_eq_true] at Hp
        exact False.elim (diag_opposite a e.1 e.2 D (Hp.1.trans Hp.2.symm))
      · exact False.elim (by simp [pp,(seam_even a e.1 e.2 S).1] at Hp)
  rw [emptyP] at VS
  intro e he
  rcases grid e he with hd|hs
  · exact hd
  · obtain ⟨F,G⟩ := seam_even a e.1 e.2 hs
    have H : e ∈ (edges x x l).filter (qq (oddU a)) :=
      List.mem_filter.2 ⟨he,by simp [qq,F,G]⟩
    have L := List.length_pos_of_mem H
    simp only [List.length_nil,List.length_range] at VS
    simp only [List.length_range] at B
    omega

#print axioms diamond_balanced
#print axioms no_square_seams


def Extreme (a b : Nat) (p : Grid) : Prop :=
  p.u=0 ∨ p.u=2*a ∨ p.v=0 ∨ p.v=2*b

def Shell (a b : Nat) (p : Grid) : Prop :=
  p.u≤1 ∨ 2*a-1≤p.u ∨ p.v≤1 ∨ 2*b-1≤p.v

theorem extreme_to_shell (a b : Nat) (p q : Grid)
    (E : Extreme a b p) (h : Diag p q) : Shell a b q := by
  unfold Extreme at E
  unfold Shell
  obtain ⟨H,K⟩ := h
  omega

theorem force_link {α : Type} (R : α → α → Prop) (p q r : α)
    (two : ∃ y z, y≠z ∧ ∀ w, R p w ↔ (w=y ∨ w=z))
    (bound : ∀ w, R p w → w=q ∨ w=r) : R p q := by
  obtain ⟨y,z,hne,H⟩ := two
  have hy := (H y).2 (Or.inl rfl)
  have hz := (H z).2 (Or.inr rfl)
  rcases bound y hy with rfl|E
  · exact hy
  · rcases bound z hz with rfl|F
    · exact hz
    · exact False.elim (hne (E.trans F.symm))

theorem only_links {α : Type} (R : α → α → Prop) (p q r w : α)
    (two : ∃ y z, y≠z ∧ ∀ w, R p w ↔ w=y ∨ w=z)
    (hne : q≠r) (Q : R p q) (S : R p r) (W : R p w) : w=q ∨ w=r := by
  obtain ⟨y,z,Hne,H⟩ := two
  have hw := (H w).1 W
  rcases (H q).1 Q with rfl|rfl <;> rcases (H r).1 S with rfl|rfl
  · exact False.elim (hne rfl)
  · exact hw
  · exact hw.symm
  · exact False.elim (hne rfl)

theorem shell_closed (a b : Nat) (ha : 2≤a) (hb : 2≤b) (R : Grid → Grid → Prop)
    (sym : ∀ p q, R p q → R q p)
    (diag : ∀ p q, R p q → Diag p q)
    (pts : ∀ p q, R p q → diamondPoint a b p ∧ diamondPoint a b q)
    (two : ∀ p, diamondPoint a b p → ∃ y z, y≠z ∧ ∀ w, R p w ↔ w=y ∨ w=z)
    (p w : Grid) (h : R p w) (hs : Shell a b p) : Shell a b w := by
  by_cases hE : Extreme a b p
  · exact extreme_to_shell a b p w hE (diag p w h)
  have PP := (pts p w h).1
  obtain ⟨hu,hv,hpar⟩ := PP
  unfold Extreme at hE
  have edges_r :
      (p.u=1 ∨ p.u=2*a-1 ∨ p.v=1 ∨ p.v=2*b-1) := by unfold Shell at hs; omega
  rcases edges_r with L|R'|B|T
  · let q : Grid := ⟨0,p.v-1⟩
    let r : Grid := ⟨0,p.v+1⟩
    have Q : diamondPoint a b q := by unfold diamondPoint q; simp only; omega
    have S : diamondPoint a b r := by unfold diamondPoint r; simp only; omega
    have Hq : R p q := sym _ _ (force_link R q p ⟨1,p.v-2⟩ (two q Q) (by
      intro z hz
      have ⟨du,dv⟩ := diag q z hz
      have H : z.u=1 := by simp only [q] at du; omega
      rcases z with ⟨i,j⟩
      simp only [q] at *
      by_cases E : j=p.v
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have Hr : R p r := sym _ _ (force_link R r p ⟨1,p.v+2⟩ (two r S) (by
      intro z hz
      have ⟨du,dv⟩ := diag r z hz
      have H : z.u=1 := by simp only [r] at du; omega
      rcases z with ⟨i,j⟩
      simp only [r] at *
      by_cases E : j=p.v
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have hne : q≠r := by intro eq; have E := congrArg Grid.v eq; simp only [q,r] at E; omega
    rcases only_links R p q r w (two p ⟨hu,hv,hpar⟩) hne Hq Hr h with rfl|rfl <;> simp [Shell,q,r]
  · let q : Grid := ⟨2*a,p.v-1⟩
    let r : Grid := ⟨2*a,p.v+1⟩
    have Q : diamondPoint a b q := by unfold diamondPoint q; simp only; omega
    have S : diamondPoint a b r := by unfold diamondPoint r; simp only; omega
    have Hq : R p q := sym _ _ (force_link R q p ⟨2*a-1,p.v-2⟩ (two q Q) (by
      intro z hz
      have ⟨du,dv⟩ := diag q z hz
      have Pz := (pts q z hz).2.1
      have H : z.u=2*a-1 := by simp only [q] at du; omega
      rcases z with ⟨i,j⟩
      simp only [q] at *
      by_cases E : j=p.v
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have Hr : R p r := sym _ _ (force_link R r p ⟨2*a-1,p.v+2⟩ (two r S) (by
      intro z hz
      have ⟨du,dv⟩ := diag r z hz
      have Pz := (pts r z hz).2.1
      have H : z.u=2*a-1 := by simp only [r] at du; omega
      rcases z with ⟨i,j⟩
      simp only [r] at *
      by_cases E : j=p.v
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have hne : q≠r := by intro eq; have E := congrArg Grid.v eq; simp only [q,r] at E; omega
    rcases only_links R p q r w (two p ⟨hu,hv,hpar⟩) hne Hq Hr h with rfl|rfl <;>
      simp only [Shell,q,r] <;> omega
  · let q : Grid := ⟨p.u-1,0⟩
    let r : Grid := ⟨p.u+1,0⟩
    have Q : diamondPoint a b q := by unfold diamondPoint q; simp only; omega
    have S : diamondPoint a b r := by unfold diamondPoint r; simp only; omega
    have Hq : R p q := sym _ _ (force_link R q p ⟨p.u-2,1⟩ (two q Q) (by
      intro z hz
      have ⟨du,dv⟩ := diag q z hz
      have H : z.v=1 := by simp only [q] at dv; omega
      rcases z with ⟨i,j⟩
      simp only [q] at *
      by_cases E : i=p.u
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have Hr : R p r := sym _ _ (force_link R r p ⟨p.u+2,1⟩ (two r S) (by
      intro z hz
      have ⟨du,dv⟩ := diag r z hz
      have H : z.v=1 := by simp only [r] at dv; omega
      rcases z with ⟨i,j⟩
      simp only [r] at *
      by_cases E : i=p.u
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have hne : q≠r := by intro eq; have E := congrArg Grid.u eq; simp only [q,r] at E; omega
    rcases only_links R p q r w (two p ⟨hu,hv,hpar⟩) hne Hq Hr h with rfl|rfl <;> simp [Shell,q,r]
  · let q : Grid := ⟨p.u-1,2*b⟩
    let r : Grid := ⟨p.u+1,2*b⟩
    have Q : diamondPoint a b q := by unfold diamondPoint q; simp only; omega
    have S : diamondPoint a b r := by unfold diamondPoint r; simp only; omega
    have Hq : R p q := sym _ _ (force_link R q p ⟨p.u-2,2*b-1⟩ (two q Q) (by
      intro z hz
      have ⟨du,dv⟩ := diag q z hz
      have Pz := (pts q z hz).2.2.1
      have H : z.v=2*b-1 := by simp only [q] at dv; omega
      rcases z with ⟨i,j⟩
      simp only [q] at *
      by_cases E : i=p.u
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have Hr : R p r := sym _ _ (force_link R r p ⟨p.u+2,2*b-1⟩ (two r S) (by
      intro z hz
      have ⟨du,dv⟩ := diag r z hz
      have Pz := (pts r z hz).2.2.1
      have H : z.v=2*b-1 := by simp only [r] at dv; omega
      rcases z with ⟨i,j⟩
      simp only [r] at *
      by_cases E : i=p.u
      · left; cases p; simp_all
      · right; congr 1 <;> omega))
    have hne : q≠r := by intro eq; have E := congrArg Grid.u eq; simp only [q,r] at E; omega
    rcases only_links R p q r w (two p ⟨hu,hv,hpar⟩) hne Hq Hr h with rfl|rfl <;>
      simp only [Shell,q,r] <;> omega

#print axioms shell_closed


def shellBool (a b : Nat) (p : Grid) : Bool :=
  decide (p.u≤1 ∨ 2*a-1≤p.u ∨ p.v≤1 ∨ 2*b-1≤p.v)

theorem shellBool_iff (a b : Nat) (p : Grid) : shellBool a b p = true ↔ Shell a b p := by
  simp only [shellBool,decide_eq_true_eq,Shell]

theorem central_hole (a : Nat) (ha : 3≤a) : ¬ Hamiltonian a (2*a*(a+1)) := by
  rw [central_eq]
  change ¬ Hamiltonian a (diamondSize a a)
  rintro ⟨start,l,hn,hd,hm,hr⟩
  let es := edges start start l
  let R := fun p q : Grid => diamondPoint a a p ∧ diamondPoint a a q ∧
    link es (labelOf a p) (labelOf a q)
  have W : Witness a (diamondSize a a) start l := ⟨hd,hm,hr⟩
  have apos : 0<a := by omega
  have zs := no_square_seams a start l apos W
  have sym (p q : Grid) (h : R p q) : R q p :=
    ⟨h.2.1,h.1,link_symm.1 h.2.2⟩
  have di (p q : Grid) (h : R p q) : Diag p q := by
    rcases h.2.2 with h'|h'
    · have D := zs (labelOf a p,labelOf a q) h'
      simpa only [coords_of_label a a p apos h.1, coords_of_label a a q apos h.2.1] using D
    · have D := diag_symm (zs (labelOf a q,labelOf a p) h')
      simpa only [coords_of_label a a p apos h.1, coords_of_label a a q apos h.2.1] using D
  have pts (p q : Grid) (h : R p q) : diamondPoint a a p ∧ diamondPoint a a q := ⟨h.1,h.2.1⟩
  have two (p : Grid) (h : diamondPoint a a p) :
      ∃ y z, y≠z ∧ ∀ w, R p w ↔ w=y ∨ w=z := by
    have inR := (diamond_label_full a a p apos h).1
    obtain ⟨y,z,hy,hz,hne,H⟩ := link_neighbors a (diamondSize a a) start (labelOf a p) l inR hn W
    have py := (coords_label_full a a y apos hy).1
    have pz := (coords_label_full a a z apos hz).1
    have ey := labelOf_coords a a y apos hy
    have ez := labelOf_coords a a z apos hz
    refine ⟨coords a y,coords a z,fun E => hne (ey ▸ ez ▸ congrArg (labelOf a) E),fun w => ?_⟩
    constructor
    · intro Hw
      rcases (H (labelOf a w)).1 Hw.2.2 with E|E
      · exact Or.inl (by rw [← E,coords_of_label a a w apos Hw.2.1])
      · exact Or.inr (by rw [← E,coords_of_label a a w apos Hw.2.1])
    · rintro (rfl|rfl)
      · exact ⟨h,py,(H _).2 (Or.inl ey)⟩
      · exact ⟨h,pz,(H _).2 (Or.inr ez)⟩
  let f := fun x : Nat => shellBool a a (coords a x)
  have cs := closed_cycle_constant f start start l (by
    intro e he
    have E := edges_mem he
    have hx := (hm e.1).1 E.1
    have hy := (hm e.2).1 (List.mem_cons.2 E.2)
    let p := coords a e.1
    let q := coords a e.2
    have hp := (coords_label_full a a e.1 apos hx).1
    have hq := (coords_label_full a a e.2 apos hy).1
    have Hj : R p q := by
      refine ⟨hp,hq,?_⟩
      change link es (labelOf a (coords a e.1)) (labelOf a (coords a e.2))
      rw [labelOf_coords a a e.1 apos hx,labelOf_coords a a e.2 apos hy]
      exact Or.inl (by simpa only [Prod.eta] using he)
    have HS : Shell a a p ↔ Shell a a q := ⟨
      shell_closed a a (by omega) (by omega) R sym di pts two p q Hj,
      shell_closed a a (by omega) (by omega) R sym di pts two q p (sym p q Hj)⟩
    change shellBool a a p = shellBool a a q
    cases HP : shellBool a a p <;> cases HQ : shellBool a a q
    · rfl
    · exact False.elim (Bool.noConfusion (HP.symm.trans
        ((shellBool_iff a a p).2 (HS.2 ((shellBool_iff a a q).1 HQ)))))
    · exact False.elim (Bool.noConfusion (HQ.symm.trans
        ((shellBool_iff a a q).2 (HS.1 ((shellBool_iff a a p).1 HP)))))
    · rfl)
  let p : Grid := ⟨1,0⟩
  let q : Grid := ⟨2,3⟩
  have hp : diamondPoint a a p := by simp [diamondPoint,p]; omega
  have hq : diamondPoint a a q := by simp [diamondPoint,q]; omega
  have P := cs.1 (labelOf a p) ((hm _).2 (diamond_label_full a a p apos hp).1)
  have Q := cs.1 (labelOf a q) ((hm _).2 (diamond_label_full a a q apos hq).1)
  change shellBool a a (coords a (labelOf a p)) = f start at P
  change shellBool a a (coords a (labelOf a q)) = f start at Q
  rw [coords_of_label a a p apos hp] at P
  rw [coords_of_label a a q apos hq] at Q
  have hp' : Shell a a p := Or.inl (by decide)
  have hq' : ¬ Shell a a q := by simp [Shell,q]; omega
  exact hq' ((shellBool_iff a a q).1 ((Q.trans P.symm).trans ((shellBool_iff a a p).2 hp')))

#print axioms central_hole

end Toeplitz
