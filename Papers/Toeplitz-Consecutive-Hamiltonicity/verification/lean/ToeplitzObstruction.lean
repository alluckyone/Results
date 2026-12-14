import ToeplitzCycles

namespace Toeplitz

def edges (t x : Nat) : List Nat → List (Nat × Nat)
  | [] => [(x,t)]
  | y::l => (x,y)::edges t y l

def ordered (e : Nat × Nat) : Nat × Nat :=
  if e.1 ≤ e.2 then e else (e.2,e.1)

theorem ordered_eq {x y z w : Nat} (h : ordered (x,y) = ordered (z,w)) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  simp only [ordered,Prod.mk.injEq] at *
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem edges_mem {t x : Nat} {l : List Nat} {e : Nat × Nat}
    (h : e ∈ edges t x l) : e.1 ∈ x::l ∧ (e.2 = t ∨ e.2 ∈ l) := by
  induction l generalizing x with
  | nil =>
    simp only [edges, List.mem_singleton] at h
    subst e
    simp
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl|h'
    · simp
    · obtain ⟨hy,ht⟩ := ih h'
      exact ⟨List.mem_cons_of_mem _ hy, ht.imp_right (List.mem_cons_of_mem _)⟩

theorem edges_adj {a t x : Nat} {l : List Nat} {e : Nat × Nat}
    (h : e ∈ edges t x l) (r : Route a t x l) : Adj a e.1 e.2 := by
  induction l generalizing x with
  | nil =>
    simp only [edges, List.mem_singleton] at h
    subst e
    exact r
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl|h'
    · exact r.1
    · exact ih h' r.2

theorem open_edges_unique (t x : Nat) (l : List Nat) (h : (x::l).Nodup)
    (ht : t ∉ x::l) : ((edges t x l).map ordered).Nodup := by
  induction l generalizing x with
  | nil => simp [edges]
  | cons y l ih =>
    have hx := (List.nodup_cons.1 h).1
    have hl := (List.nodup_cons.1 h).2
    simp only [edges, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih y hl (fun hh => ht (List.mem_cons_of_mem _ hh))⟩
    intro H
    obtain ⟨⟨z,w⟩,he,heq⟩ := List.mem_map.1 H
    obtain ⟨hz,hw⟩ := edges_mem he
    rcases ordered_eq heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hx hz
    · rcases hw with rfl|hw
      · exact ht (by simp)
      · exact hx (List.mem_cons_of_mem _ hw)

theorem cycle_edges_unique (x y z : Nat) (l : List Nat) (h : (x::y::z::l).Nodup) :
    ((edges x x (y::z::l)).map ordered).Nodup := by
  have hx := (List.nodup_cons.1 h).1
  have htail := (List.nodup_cons.1 h).2
  change (ordered (x,y) :: (edges x y (z::l)).map ordered).Nodup
  rw [List.nodup_cons]
  refine ⟨?_,open_edges_unique x y (z::l) htail hx⟩
  intro H
  obtain ⟨⟨u,v⟩,he,heq⟩ := List.mem_map.1 H
  rcases ordered_eq heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hx (edges_mem he).1
  · rcases List.mem_cons.1 he with he'|he'
    · have E : z=v := congrArg Prod.snd he'.symm
      exact hx (by rw [← E]; simp)
    · exact (List.nodup_cons.1 htail).1 (edges_mem he').1

def sign (b : Bool) : Int := if b then 1 else -1

def vertexScore (f : Nat → Bool) (l : List Nat) : Int :=
  (l.map (fun x => sign (f x))).sum

def pp (f : Nat → Bool) (e : Nat × Nat) : Bool := f e.1 && f e.2
def qq (f : Nat → Bool) (e : Nat × Nat) : Bool := !f e.1 && !f e.2

def wEdge (f : Nat → Bool) (e : Nat × Nat) : Int :=
  (if pp f e then 1 else 0) - (if qq f e then 1 else 0)

theorem wedge_twice (f : Nat → Bool) (x y : Nat) :
    2 * wEdge f (x,y) = sign (f x) + sign (f y) := by
  unfold wEdge pp qq sign
  simp only
  cases f x <;> cases f y <;> decide

theorem route_weights (f : Nat → Bool) (t x : Nat) (l : List Nat) :
    2 * ((edges t x l).map (wEdge f)).sum =
      sign (f x) + sign (f t) + 2 * vertexScore f l := by
  induction l generalizing x with
  | nil =>
    simp only [edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, vertexScore, Int.mul_zero]
    exact wedge_twice f x t
  | cons y l ih =>
    have E := wedge_twice f x y
    have K := ih y
    simp only [edges,List.map_cons,List.sum_cons,vertexScore] at *
    rw [Int.mul_add, E, K, Int.mul_add]
    omega

theorem route_score (f : Nat → Bool) (x : Nat) (l : List Nat) :
    ((edges x x l).map (wEdge f)).sum = vertexScore f (x::l) := by
  have H := route_weights f x x l
  simp only [vertexScore, List.map_cons, List.sum_cons] at *
  omega

theorem sum_weights (f : Nat → Bool) (es : List (Nat × Nat)) :
    (es.map (wEdge f)).sum =
      ((es.filter (pp f)).length : Int) - ((es.filter (qq f)).length : Int) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, wEdge]
    rw [ih]
    cases pp f e <;> cases qq f e <;> simp <;> omega

theorem pp_ordered (f : Nat → Bool) (e : Nat × Nat) : pp f (ordered e) = pp f e := by
  rcases e with ⟨x,y⟩
  unfold ordered
  split <;> simp [pp,Bool.and_comm]

theorem ordered_filter (f : Nat → Bool) (es : List (Nat × Nat)) :
    (es.map ordered).filter (pp f) = (es.filter (pp f)).map ordered := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.filter_cons,pp_ordered,ih]
    split <;> rfl


theorem len_le_of_nodup_subset {α : Type} [DecidableEq α] (xs ys : List α)
    (hd : xs.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x l ih =>
    have hx := hs (by simp : x ∈ x::l)
    have ⟨hn,ht⟩ := List.nodup_cons.1 hd
    have H : l ⊆ ys.erase x := by
      intro z hz
      apply (List.mem_erase_of_ne (show z ≠ x from fun eq => hn (eq ▸ hz))).2
      exact hs (List.mem_cons_of_mem _ hz)
    have K := ih (ys.erase x) ht H
    rw [List.length_erase_of_mem hx] at K
    have pos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem perm_of_nodup_members {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ v, v ∈ xs ↔ v ∈ ys) : xs.Perm ys := by
  have C (l : List α) (v : α) (H : l.Nodup) :
      l.count v = if v ∈ l then 1 else 0 := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have ⟨hd,ht⟩ := List.nodup_cons.1 H
      by_cases E : z=v
      · subst z
        simp [List.count_cons, ih ht, hd]
      · have E' : v ≠ z := Ne.symm E
        simp [List.count_cons, ih ht, E, E']
  exact List.perm_iff_count.2 (fun v => by rw [C xs v hx, C ys v hy]; simp [h v])

theorem vertexScore_count (f : Nat → Bool) (l : List Nat) :
    vertexScore f l = 2*((l.filter f).length : Int)-(l.length : Int) := by
  induction l with
  | nil => simp [vertexScore]
  | cons a l ih =>
    simp only [vertexScore,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [ih]
    cases h : f a <;> simp [List.filter_cons,sign,h] <;> omega

theorem ordered_mem_range {a n : Nat} {e : Nat × Nat} (ha : 0 < a)
    (he : Adj a e.1 e.2) (h1 : e.1<n) (h2 : e.2<n) :
    (ordered e).1 < (ordered e).2 ∧ (ordered e).2 < n ∧
    ((ordered e).1+a=(ordered e).2 ∨ (ordered e).1+(a+1)=(ordered e).2) := by
  rcases e with ⟨x,y⟩
  simp only [Adj] at he
  simp only [ordered]
  split <;> simp only at * <;> omega

theorem witnessed_cycle_form {a n : Nat} (h : Hamiltonian a n) :
    ∃ x y z l, Witness a n x (y::z::l) := by
  obtain ⟨x,t,hn,hd,hm,hr⟩ := h
  cases t with
  | nil =>
    have h0 := (hm 0).2 (by omega)
    have h1 := (hm 1).2 (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h0 h1
    omega
  | cons y t =>
    cases t with
    | nil =>
      have h0 := (hm 0).2 (by omega)
      have h1 := (hm 1).2 (by omega)
      have h2 := (hm 2).2 (by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h0 h1 h2
      omega
    | cons z l => exact ⟨x,y,z,l,hd,hm,hr⟩

/-- Combinatorial obstruction using a list containing every edge internal to the P side. -/
theorem graph_partition_bound (a n : Nat) (ha : 0 < a) (f : Nat → Bool)
    (allowed : List (Nat × Nat))
    (cover : ∀ x y : Nat, x < y → y < n → (x+a=y ∨ x+(a+1)=y) →
      f x = true → f y = true → (x,y) ∈ allowed)
    (h : Hamiltonian a n) :
    2*(((List.range n).filter f).length : Int)-(n : Int) ≤ (allowed.length : Int) := by
  obtain ⟨x,y,z,l,hd,hm,hr⟩ := witnessed_cycle_form h
  let t := y::z::l
  let Es := edges x x t
  have pd := perm_of_nodup_members (x::t) (List.range n) hd List.nodup_range (by simpa [t] using hm)
  have pv := (pd.filter f).length_eq
  have pn := pd.length_eq
  have w := route_score f x t
  rw [vertexScore_count, pv, pn, List.length_range, sum_weights] at w
  have Hel : ((Es.filter (pp f)).map ordered).Nodup := by
    rw [← ordered_filter]
    exact List.Pairwise.filter _ (cycle_edges_unique x y z l hd)
  have Hsub : (Es.filter (pp f)).map ordered ⊆ allowed := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 hj
    obtain ⟨he,hep⟩ := List.mem_filter.1 he
    have hadj := edges_adj he hr
    obtain ⟨hl,hrr⟩ := edges_mem he
    have hleft := (hm e.1).1 hl
    have hright := (hm e.2).1 (List.mem_cons.2 hrr)
    obtain ⟨hxy,hyn,had⟩ := ordered_mem_range ha hadj hleft hright
    have H : pp f (ordered e) = true := by rwa [pp_ordered]
    simp only [pp,Bool.and_eq_true] at H
    exact cover _ _ hxy hyn had H.1 H.2
  have L := len_le_of_nodup_subset _ _ Hel Hsub
  rw [List.length_map] at L
  dsimp only [Es] at L
  omega

#print axioms graph_partition_bound


def inList (P : List Nat) (x : Nat) : Bool := decide (x ∈ P)

theorem graph_partition_list (a n : Nat) (ha : 0 < a) (P : List Nat)
    (pd : P.Nodup) (pb : ∀ x, x ∈ P → x<n)
    (allowed : List (Nat × Nat))
    (cover : ∀ x y : Nat, x < y → y < n → (x+a=y ∨ x+(a+1)=y) →
      x ∈ P → y ∈ P → (x,y) ∈ allowed)
    (h : Hamiltonian a n) : 2*(P.length : Int)-(n : Int) ≤ (allowed.length : Int) := by
  have hd : ((List.range n).filter (inList P)).Nodup :=
    List.nodup_range.filter (inList P)
  have H := perm_of_nodup_members _ P hd pd (by
    intro x
    simp only [List.mem_filter,List.mem_range,inList,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨pb x hx,hx⟩⟩)
  have B := graph_partition_bound a n ha (inList P) allowed (by
    simpa only [inList,decide_eq_true_eq] using cover) h
  rwa [H.length_eq] at B

theorem in_segment (x start len : Nat) :
    x ∈ List.range' start len ↔ start ≤ x ∧ x < start+len := by
  simp only [List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨x-start,by omega,by omega⟩

def uniformRuns (gap width k : Nat) : List Nat :=
  (List.range k).flatMap (fun t => List.range' (t*gap) width)

theorem uniformRuns_mem (gap width k x : Nat) :
    x ∈ uniformRuns gap width k ↔ ∃ t, t<k ∧ t*gap ≤ x ∧ x < t*gap+width := by
  simp only [uniformRuns,List.mem_flatMap,List.mem_range,in_segment]

theorem uniformRuns_succ (gap width k : Nat) :
    uniformRuns gap width (k+1) = uniformRuns gap width k ++ List.range' (k*gap) width := by
  simp [uniformRuns,List.range_succ,List.flatMap_append]

theorem uniformRuns_length (gap width k : Nat) : (uniformRuns gap width k).length = k*width := by
  induction k with
  | zero => simp [uniformRuns]
  | succ k ih => rw [uniformRuns_succ,List.length_append,ih,List.length_range',Nat.succ_mul]

theorem uniformRuns_nodup (gap width k : Nat) (hg : width ≤ gap) :
    (uniformRuns gap width k).Nodup := by
  induction k with
  | zero => simp [uniformRuns]
  | succ k ih =>
    simp only [uniformRuns_succ,List.Nodup,List.pairwise_append]
    refine ⟨ih,List.nodup_range' 1,?_⟩
    intro x hx y hy
    obtain ⟨t,ht,_,hx'⟩ := (uniformRuns_mem gap width k x).1 hx
    have H := Nat.mul_le_mul_right gap (show t+1 ≤ k by omega)
    rw [Nat.succ_mul] at H
    have Y := (in_segment y (k*gap) width).1 hy
    omega

/-- The paper's long-remainder obstruction (case 2(c)). -/
theorem below_critical_large (a q r : Nat) (ha : 2 ≤ a)
    (hr : a+q+1 ≤ r) (hr' : r < 2*a+1) :
    ¬ Hamiltonian a (q*(2*a+1)+r) := by
  intro H
  let n := q*(2*a+1)+r
  let g := 2*a+2
  let P := uniformRuns g (a+1) (q+1)
  let A := (List.range (q+1)).map (fun t => (t*g,t*g+a))
  have idq : q*g=q*(2*a+1)+q := by
    change q*((2*a+1)+1)=q*(2*a+1)+q
    rw [Nat.mul_add,Nat.mul_one]
  have bound := graph_partition_list a n (by omega) P (uniformRuns_nodup _ _ _ (by omega))
    (by
      intro x hx
      obtain ⟨t,ht,_,hx'⟩ := (uniformRuns_mem g (a+1) (q+1) x).1 hx
      have H := Nat.mul_le_mul_right g (show t≤q by omega)
      unfold n
      omega) A (by
      intro x y _ _ had hx hy
      obtain ⟨t,ht,hx1,hx2⟩ := (uniformRuns_mem g (a+1) (q+1) x).1 hx
      obtain ⟨u,hu,hy1,hy2⟩ := (uniformRuns_mem g (a+1) (q+1) y).1 hy
      have htu : t=u := by
        rcases Nat.lt_trichotomy t u with h|h|h
        · have E := Nat.mul_le_mul_right g (show t+1≤u by omega)
          rw [Nat.succ_mul] at E
          have Eg : (g : Nat) = 2*a+2 := rfl
          omega
        · exact h
        · have E := Nat.mul_le_mul_right g (show u+1≤t by omega)
          rw [Nat.succ_mul] at E
          have Eg : (g : Nat) = 2*a+2 := rfl
          omega
      subst u
      have X : x=t*g := by omega
      have Y : y=t*g+a := by omega
      exact List.mem_map.2 ⟨t,List.mem_range.2 ht,Prod.ext X.symm Y.symm⟩) H
  simp only [P,uniformRuns_length,A,List.length_map,List.length_range] at bound
  have mulId (q a : Nat) : 2*((q+1)*(a+1)) = q*(2*a+1)+q+2*a+2 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,← Nat.mul_assoc]
    rw [Nat.mul_comm 2 q]
    omega
  have E : 2*(((q+1)*(a+1) : Nat) : Int) =
      ((q*(2*a+1) : Nat) : Int)+(q : Int)+2*(a : Int)+2 := by
    exact_mod_cast mulId q a
  unfold n at bound
  omega

#print axioms below_critical_large


def shortBlock (a t : Nat) : List Nat :=
  List.range' (t*(2*a+1)) (a-t) ++
  List.range' (t*(2*a+1)+(2*a-t)) (t+1)

theorem shortBlock_mem (a t v : Nat) :
    v ∈ shortBlock a t ↔ (t*(2*a+1) ≤ v ∧ v < t*(2*a+1)+(a-t)) ∨
    (t*(2*a+1)+(2*a-t) ≤ v ∧ v < t*(2*a+1)+(2*a-t)+(t+1)) := by
  simp only [shortBlock,List.mem_append,in_segment]

theorem shortBlock_bounds (a t v : Nat) (ht : t≤a) (h : v ∈ shortBlock a t) :
    t*(2*a+1) ≤ v ∧ v < (t+1)*(2*a+1) := by
  rw [shortBlock_mem] at h
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem shortBlock_nodup (a t : Nat) (ht : t≤a) : (shortBlock a t).Nodup := by
  simp only [shortBlock,List.Nodup,List.pairwise_append,in_segment]
  exact ⟨List.nodup_range' 1,List.nodup_range' 1,by intro x hx y hy; omega⟩

def shortRuns (a q : Nat) : List Nat := (List.range q).flatMap (shortBlock a)

theorem shortRuns_mem (a q v : Nat) :
    v ∈ shortRuns a q ↔ ∃ t, t<q ∧ v ∈ shortBlock a t := by
  simp only [shortRuns,List.mem_flatMap,List.mem_range]

theorem shortRuns_succ (a q : Nat) :
    shortRuns a (q+1) = shortRuns a q ++ shortBlock a q := by
  simp [shortRuns,List.range_succ,List.flatMap_append]

theorem shortRuns_length (a q : Nat) (hq : q≤a) :
    (shortRuns a q).length = q*(a+1) := by
  induction q with
  | zero => simp [shortRuns]
  | succ q ih =>
    rw [shortRuns_succ,List.length_append, ih (by omega),Nat.succ_mul]
    simp only [shortBlock,List.length_append,List.length_range']
    omega

theorem shortRuns_nodup (a q : Nat) (hq : q≤a) :
    (shortRuns a q).Nodup := by
  induction q with
  | zero => simp [shortRuns]
  | succ q ih =>
    simp only [shortRuns_succ,List.Nodup,List.pairwise_append]
    refine ⟨ih (by omega),shortBlock_nodup a q (by omega),?_⟩
    intro x hx y hy
    obtain ⟨t,ht,hm⟩ := (shortRuns_mem a q x).1 hx
    have X := shortBlock_bounds a t x (by omega) hm
    have Y := shortBlock_bounds a q y (by omega) hy
    have E := Nat.mul_le_mul_right (2*a+1) (show t+1≤q by omega)
    omega

def shortEdge (a t : Nat) : Nat × Nat :=
  (t*(2*a+1)+(a-t)-1, t*(2*a+1)+(2*a-t))

theorem inside_shortBlock (a t x y : Nat) (ht : t < a)
    (hx : x ∈ shortBlock a t) (hy : y ∈ shortBlock a t)
    (he : x+a=y ∨ x+(a+1)=y) : shortEdge a t = (x,y) := by
  rw [shortBlock_mem] at hx hy
  unfold shortEdge
  apply Prod.ext <;> simp only <;> omega

theorem across_shortBlocks (a t u x y : Nat) (htu : t < u) (hu : u < a)
    (hx : x ∈ shortBlock a t) (hy : y ∈ shortBlock a u) :
    ¬ (x+a=y ∨ x+(a+1)=y) := by
  have X := shortBlock_bounds a t x (by omega) hx
  have Y := shortBlock_bounds a u y (by omega) hy
  rcases Nat.lt_or_eq_of_le (show t+1 ≤ u by omega) with hfar|hnear
  · have E := Nat.mul_le_mul_right (2*a+1) (show t+1+1≤u by omega)
    rw [Nat.add_mul,Nat.one_mul] at E
    omega
  · subst u
    rw [shortBlock_mem] at hx hy
    simp only [Nat.add_mul,Nat.one_mul] at *
    omega

theorem across_shortFinal (a q r t x y : Nat) (ht : t<q) (hr : q+r≤a)
    (hx : x ∈ shortBlock a t) (hy : y ∈ List.range' (q*(2*a+1)) r) :
    ¬ (x+a=y ∨ x+(a+1)=y) := by
  have X := shortBlock_bounds a t x (by omega) hx
  have Y := (in_segment y (q*(2*a+1)) r).1 hy
  rcases Nat.lt_or_eq_of_le (show t+1 ≤ q by omega) with hfar|hnear
  · have E := Nat.mul_le_mul_right (2*a+1) (show t+1+1≤q by omega)
    rw [Nat.add_mul,Nat.one_mul] at E
    omega
  · subst q
    rw [shortBlock_mem] at hx
    simp only [Nat.add_mul,Nat.one_mul] at *
    omega

/-- The paper's short-remainder obstruction (case 2(a)). -/
theorem below_critical_small (a q r : Nat) (ha : 2 ≤ a) (hr0 : 0<r)
    (hr : q+r≤a) : ¬ Hamiltonian a (q*(2*a+1)+r) := by
  intro H
  let m := 2*a+1
  let n := q*m+r
  let P := shortRuns a q ++ List.range' (q*m) r
  let A := (List.range q).map (shortEdge a)
  have firstBound (x : Nat) (hx : x ∈ shortRuns a q) : x<q*m := by
    obtain ⟨t,ht,hm⟩ := (shortRuns_mem a q x).1 hx
    have X := shortBlock_bounds a t x (by omega) hm
    have E := Nat.mul_le_mul_right m (show t+1≤q by omega)
    have Xb : x<(t+1)*m := X.2
    omega
  have pd : P.Nodup := by
    simp only [P,List.Nodup,List.pairwise_append,in_segment]
    exact ⟨shortRuns_nodup a q (by omega),List.nodup_range' 1,
      by intro x hx y hy; have X := firstBound x hx; omega⟩
  have hb := graph_partition_list a n (by omega) P pd (by
    intro x hx
    rcases List.mem_append.1 hx with hi|ht
    · have X := firstBound x hi
      unfold n; omega
    · exact ((in_segment x (q*m) r).1 ht).2) A (by
    intro x y hxy hyn he hx hy
    rcases List.mem_append.1 hx with hf|ht <;> rcases List.mem_append.1 hy with gf|gt
    · obtain ⟨i,hi,hm⟩ := (shortRuns_mem a q x).1 hf
      obtain ⟨j,hj,hn⟩ := (shortRuns_mem a q y).1 gf
      rcases Nat.lt_trichotomy i j with hc|rfl|hc
      · exact False.elim (across_shortBlocks a i j x y hc (by omega) hm hn he)
      · exact List.mem_map.2
          ⟨i,List.mem_range.2 hi,inside_shortBlock a i x y (by omega) hm hn he⟩
      · have X := shortBlock_bounds a i x (by omega) hm
        have Y := shortBlock_bounds a j y (by omega) hn
        have K := Nat.mul_le_mul_right (2*a+1) (show j+1≤i by omega)
        omega
    · obtain ⟨i,hi,hm⟩ := (shortRuns_mem a q x).1 hf
      exact False.elim (across_shortFinal a q r i x y hi hr hm gt he)
    · have X := (in_segment x (q*m) r).1 ht
      have Y := firstBound y gf
      omega
    · have X := (in_segment x (q*m) r).1 ht
      have Y := (in_segment y (q*m) r).1 gt
      omega) H
  simp only [P,List.length_append,shortRuns_length a q (by omega),List.length_range',
    A,List.length_map,List.length_range] at hb
  have E : 2*(q*(a+1)) = q*(2*a+1)+q := by
    simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm 2 q]
    omega
  have F : 2*((q*(a+1) : Nat) : Int) = ((q*(2*a+1) : Nat) : Int)+(q : Int) := by
    exact_mod_cast E
  unfold n m at hb
  omega

#print axioms below_critical_small


def bit (b : Bool) : Nat := if b then 1 else 0

structure MiddleCert (a q n : Nat) where
  vertices : List Nat
  candidates : List (Nat × Nat)
  nodup : vertices.Nodup
  bounds : ∀ x, x ∈ vertices → x<n
  cover : ∀ x y, x < y → y < n → (x+a=y ∨ x+(a+1)=y) →
    x ∈ vertices → y ∈ vertices → (x,y) ∈ candidates
  score : 2*(vertices.length : Int) - (n : Int) - (candidates.length : Int) =
    (a : Int) - (q : Int)

def frontEdge (a : Nat) (p : Bool) : List (Nat × Nat) :=
  if p then [(0,a)] else []

def bridgeEdge (u offset : Nat) (b : Bool) : List (Nat × Nat) :=
  if b then [] else [(u-1,offset)]

theorem frontEdge_length (a : Nat) (p : Bool) : (frontEdge a p).length = bit p := by
  cases p <;> rfl

theorem bridgeEdge_length (u offset : Nat) (p : Bool) :
    (bridgeEdge u offset p).length + bit p = 1 := by
  cases p <;> rfl

theorem bit_le_one (p : Bool) : bit p ≤ 1 := by cases p <;> decide

theorem first_block_candidates (a x y : Nat) (p : Bool)
    (h : x+a=y ∨ x+(a+1)=y) (hy : y<a+bit p) : (x,y) ∈ frontEdge a p := by
  cases p <;> simp only [bit, Bool.false_eq_true, ↓reduceIte, frontEdge,List.mem_singleton] at *
  · omega
  · apply Prod.ext <;> simp only <;> omega

def middleBase (a : Nat) (p : Bool) : MiddleCert a 0 (a+bit p) where
  vertices := List.range (a+bit p)
  candidates := frontEdge a p
  nodup := List.nodup_range
  bounds := by simp
  cover := by
    intro x y _ hy he _ _
    exact first_block_candidates a x y p he hy
  score := by
    simp only [List.length_range,frontEdge_length]
    omega

def middle_prepended (a q n : Nat) (ha : 1≤a) (p b : Bool)
    (old : MiddleCert a q n) : MiddleCert a (q+1) (2*a+bit p+bit b+n) := by
  let u := a+bit p
  let v := a+bit b
  let offset := u+v
  let plus := fun x : Nat => offset+x
  let shifted := old.vertices.map plus
  let oldEdges := old.candidates.map (fun e => (plus e.1, plus e.2))
  refine ⟨List.range u ++ shifted, frontEdge a p ++ bridgeEdge u offset b ++ oldEdges,
    ?_,?_,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨List.nodup_range,?_,?_⟩
    · simp only [shifted,List.pairwise_map]
      exact old.nodup.imp (fun h eq => h (by unfold plus at eq; omega))
    · intro x hx y hy e
      have X := List.mem_range.1 hx
      obtain ⟨w,_,rfl⟩ := List.mem_map.1 hy
      unfold plus offset at e
      omega
  · intro x hx
    rcases List.mem_append.1 hx with hf|hs
    · have X := List.mem_range.1 hf
      unfold u at X
      omega
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hs
      have W := old.bounds w hw
      unfold plus offset u v
      omega
  · intro x y hxy hyn he hx hy
    rcases List.mem_append.1 hx with hf|hs <;> rcases List.mem_append.1 hy with gf|gs
    · exact List.mem_append_left _ (List.mem_append_left _
        (first_block_candidates a x y p he (List.mem_range.1 gf)))
    · have X := List.mem_range.1 hf
      obtain ⟨w,_,rfl⟩ := List.mem_map.1 gs
      have he' : x+a=offset+w ∨ x+(a+1)=offset+w := he
      have E : (offset : Nat) = u+a+bit b := by simp [offset,v,Nat.add_assoc]
      have hb : b=false := by
        cases B : b
        · rfl
        · simp [bit,B] at E
          omega
      have W : w=0 := by simp [hb,bit] at E; omega
      have X' : x=u-1 := by simp [hb,bit] at E; omega
      apply List.mem_append_left _
      apply List.mem_append_right _
      simp [bridgeEdge,hb,plus,W,X']
    · obtain ⟨w,_,rfl⟩ := List.mem_map.1 hs
      have Y := List.mem_range.1 gf
      unfold plus offset at hxy
      omega
    · obtain ⟨x',hx',rfl⟩ := List.mem_map.1 hs
      obtain ⟨y',hy',rfl⟩ := List.mem_map.1 gs
      have E : (offset : Nat) = 2*a+bit p+bit b := by unfold offset u v; omega
      have hxy' : x'<y' := by unfold plus at hxy; omega
      have hyn' : y'<n := by unfold plus at hyn; omega
      have he' : x'+a=y' ∨ x'+(a+1)=y' := by unfold plus at he; omega
      exact List.mem_append_right _ (List.mem_map.2
        ⟨(x',y'),old.cover x' y' hxy' hyn' he' hx' hy',rfl⟩)
  · simp only [List.length_append,List.length_range,shifted,List.length_map,
      frontEdge_length,oldEdges]
    have B := bridgeEdge_length u offset b
    have S := old.score
    unfold u
    dsimp only [u] at B
    omega

theorem middle_exists (a q k : Nat) (ha : 1≤a) (hk : k≤2*q+1) :
    Nonempty (MiddleCert a q ((2*q+1)*a+k)) := by
  induction q generalizing k with
  | zero =>
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl|rfl
    · exact ⟨by simpa [bit] using middleBase a false⟩
    · exact ⟨by simpa [bit] using middleBase a true⟩
  | succ q ih =>
    let p := decide (0<k)
    let b := decide (1<k)
    let j := k-(bit p+bit b)
    have hsum : j+bit p+bit b=k := by
      dsimp [j,p,b,bit]
      by_cases h0 : 0<k <;> by_cases h1 : 1<k <;> simp [h0,h1] <;> omega
    have hle : j≤2*q+1 := by
      dsimp [j,p,b,bit]
      by_cases h0 : 0<k <;> by_cases h1 : 1<k <;> simp [h0,h1] <;> omega
    obtain ⟨cert⟩ := ih j hle
    have C := middle_prepended a q _ ha p b cert
    have E : 2*a+bit p+bit b+((2*q+1)*a+j)=(2*(q+1)+1)*a+k := by
      have eq : 2*(q+1)+1 = 2*q+1+2 := by omega
      simp only [eq, Nat.add_mul]
      omega
    rw [E] at C
    exact ⟨C⟩

/-- Alternating blocks handle the remaining interval of remainders. -/
theorem below_critical_middle (a q r : Nat) (ha : 2≤a) (hq : q<a)
    (hlo : a≤q+r) (hhi : r≤a+q+1) :
    ¬ Hamiltonian a (q*(2*a+1)+r) := by
  let k := q+r-a
  obtain ⟨C⟩ := middle_exists a q k (by omega) (by omega)
  have E : (2*q+1)*a+k=q*(2*a+1)+r := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,
      Nat.mul_comm q 2]
    unfold k
    omega
  rw [E] at C
  intro H
  have B := graph_partition_list a _ (by omega) C.vertices C.nodup C.bounds C.candidates C.cover H
  have S := C.score
  omega

theorem below_critical (a q r : Nat) (ha : 2≤a) (_hq0 : 1≤q) (hq : q<a)
    (hr0 : 0<r) (hr : r<2*a+1) : ¬ Hamiltonian a (q*(2*a+1)+r) := by
  by_cases hs : q+r≤a
  · exact below_critical_small a q r ha hr0 hs
  · by_cases hl : a+q+1≤r
    · exact below_critical_large a q r ha hl hr
    · exact below_critical_middle a q r ha hq (by omega) (by omega)

#print axioms below_critical


theorem edges_snoc (t x z : Nat) (l : List Nat) :
    edges t x (l ++ [z]) = edges z x l ++ [(z,t)] := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [List.cons_append,edges,ih]

def SameEdges (r s : List (Nat × Nat)) : Prop :=
  ∀ e, e ∈ r ↔ e ∈ s

theorem rotate_one_edges (x y : Nat) (l : List Nat) :
    SameEdges (edges x x (y::l)) (edges y y (l++[x])) := by
  intro e
  rw [edges_snoc]
  simp only [edges,List.mem_cons,List.mem_append,List.mem_singleton]
  simpa only [List.not_mem_nil,or_false] using (or_comm (a := e=(x,y)) (b := e∈edges x y l))

theorem rotate_to_edges (a n x v : Nat) (p l : List Nat)
    (h : Witness a n x (p ++ v::l)) :
    ∃ k, Witness a n v k ∧ SameEdges (edges x x (p ++ v::l)) (edges v v k) := by
  induction p generalizing x l with
  | nil =>
    exact ⟨l++[x],cycle_step_witness a n x v l h,rotate_one_edges x v l⟩
  | cons y p ih =>
    have H := cycle_step_witness a n x y (p ++ v::l) h
    have H' : Witness a n y (p ++ v::(l++[x])) := by
      simpa only [List.append_assoc,List.cons_append] using H
    obtain ⟨k,Hk,He⟩ := ih y (l++[x]) H'
    refine ⟨k,Hk,fun e => (rotate_one_edges x y (p++v::l) e).trans ?_⟩
    simpa only [List.append_assoc,List.cons_append] using He e

theorem witness_at_edges (a n x v : Nat) (l : List Nat) (hv : v < n)
    (h : Witness a n x l) :
    ∃ k, Witness a n v k ∧ SameEdges (edges x x l) (edges v v k) := by
  rcases List.mem_cons.1 ((h.2.1 v).2 hv) with rfl|hl
  · exact ⟨l,h,fun _ => Iff.rfl⟩
  · obtain ⟨p,r,he⟩ := List.append_of_mem hl
    subst l
    exact rotate_to_edges a n x v p r h

def link (es : List (Nat × Nat)) (x y : Nat) : Prop :=
  (x,y) ∈ es ∨ (y,x) ∈ es

theorem link_symm {es : List (Nat × Nat)} {x y : Nat} :
    link es x y ↔ link es y x := or_comm

theorem link_neighbors (a n x v : Nat) (l : List Nat) (hv : v<n) (hn : 3≤n)
    (h : Witness a n x l) :
    ∃ y z, y<n ∧ z<n ∧ y≠z ∧
      ∀ w, link (edges x x l) v w ↔ (w=y ∨ w=z) := by
  obtain ⟨k,hk,hkeep⟩ := witness_at_edges a n x v l hv h
  cases k with
  | nil =>
    have h0 := (hk.2.1 0).2 (by omega)
    have h1 := (hk.2.1 1).2 (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h0 h1
    omega
  | cons y ys =>
    have hne : ys ≠ [] := by
      intro e
      subst ys
      have h0 := (hk.2.1 0).2 (by omega)
      have h1 := (hk.2.1 1).2 (by omega)
      have h2 := (hk.2.1 2).2 (by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h0 h1 h2
      omega
    let z := ys.getLast hne
    have hz : z ∈ ys := List.getLast_mem hne
    have hDecomp : ys.dropLast ++ [z] = ys := List.dropLast_concat_getLast hne
    have hylt := (hk.2.1 y).1 (by simp)
    have hzlt := (hk.2.1 z).1 (by simp [hz])
    have hyz : y≠z := by
      intro E
      exact (List.nodup_cons.1 (List.nodup_cons.1 hk.1).2).1 (E ▸ hz)
    have hv_mem : v ∉ y::ys := (List.nodup_cons.1 hk.1).1
    have hvz : v≠z := by intro E; exact hv_mem (E ▸ List.mem_cons_of_mem _ hz)
    refine ⟨y,z,hylt,hzlt,hyz,fun w => ?_⟩
    unfold link
    rw [hkeep (v,w),hkeep (w,v)]
    rw [← hDecomp]
    simp only [edges,edges_snoc,List.mem_cons,List.mem_append,
      List.mem_singleton,Prod.mk.injEq,List.not_mem_nil,or_false]
    constructor
    · rintro ((⟨_,rfl⟩|H|⟨E,_⟩)|(⟨_,E⟩|H|⟨rfl,_⟩))
      · exact Or.inl rfl
      · exact False.elim (hv_mem (by
          have K := (edges_mem H).1
          rcases List.mem_cons.1 K with E|Kv
          · exact List.mem_cons.2 (Or.inl E)
          · have V := List.mem_append_left [z] Kv
            rw [hDecomp] at V
            exact List.mem_cons_of_mem _ V))
      · exact False.elim (hvz E)
      · exact False.elim (hv_mem (by simp [E]))
      · rcases (edges_mem H).2 with E|H'
        · exact False.elim (hvz E)
        · exact False.elim (hv_mem (by
            have K := List.mem_append_left [z] H'
            rw [hDecomp] at K
            exact List.mem_cons_of_mem _ K))
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact Or.inl (Or.inl ⟨True.intro,rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,True.intro⟩))

theorem closed_cycle_constant (f : Nat → Bool) (x t : Nat) (l : List Nat)
    (h : ∀ e ∈ edges t x l, f e.1 = f e.2) :
    (∀ w ∈ x::l, f w = f x) ∧ f t = f x := by
  induction l generalizing x with
  | nil =>
    have H := h (x,t) (by simp [edges])
    exact ⟨by simp, H.symm⟩
  | cons y l ih =>
    have H := h (x,y) (by simp [edges])
    have K := ih y (fun e he => h e (List.mem_cons_of_mem _ he))
    exact ⟨fun w hw => (List.mem_cons.1 hw).elim (fun E => E ▸ rfl)
      (fun hw' => (K.1 w hw').trans H.symm),K.2.trans H.symm⟩

#print axioms link_neighbors

end Toeplitz
