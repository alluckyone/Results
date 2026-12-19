import SeamRows

namespace Exchange.Seam

/-- An exact parametrization, including the converse for arbitrary edge masks. -/
structure Atlas {E : Type} (G : Graph E) (ws : List E) (X : Type) (R : X → X → Prop) where
  tour : X → Mask E
  legal : ∀ i, G.Tour ws (tour i)
  onto : ∀ x, G.Tour ws x → ∃ i, tour i = x
  inj : ∀ i j, tour i = tour j → i = j
  adj : ∀ i j, G.move (tour i) (tour j) ↔ R i j

namespace Check

variable {n : Nat} {X : Type}

def read (u : Nat) : Mask (Fin n) := fun i => u.testBit i.val

def bits : List (Fin n) → Nat
  | [] => 0
  | i :: t => 2^i.val ||| bits t

theorem bit (r : List (Fin n)) (i : Nat) :
    (bits r).testBit i = true ↔ ∃ j ∈ r, j.val = i := by
  induction r with
  | nil => simp [bits]
  | cons a r ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem entry (r : List (Fin n)) (i : Fin n) :
    read (bits r) i = true ↔ i ∈ r := by
  rw [read,bit]
  exact ⟨fun ⟨_,m,e⟩ => Fin.ext e ▸ m,fun m => ⟨i,m,rfl⟩⟩

def options : List (Fin n) → List (Fin n × Fin n × Fin n)
  | [i,j,k] => [(i,j,k),(j,k,i),(k,i,j)]
  | _ => []

/-- The first edge of a branch is omitted, the other two are present.
Remember both decisions at every subsequent row. -/
def scan : Rows (Fin n) → Nat → Nat → List Nat
  | [], u, _ => [u]
  | r::rs, u,v => (options r).flatMap fun (i,j,k) =>
    if read u i || read v j || read v k then []
    else scan rs (u ||| bits [j,k]) (v ||| bits [i])

private theorem choose {r : List (Fin n)} (x : Mask (Fin n))
    (t : r.length = 3) (d : r.countP x = 2) :
    ∃ i j k, (i,j,k) ∈ options r ∧ x i = false ∧ x j = true ∧ x k = true ∧
      ∀ e ∈ r, x e = true → e ∈ [j,k] := by
  match r with
  | [a,b,c] =>
    simp only [List.countP_cons,List.countP_nil] at d
    by_cases p : x a = true
    · by_cases q : x b = true
      · have g : x c = false := by apply Bool.eq_false_iff.mpr; intro h; simp [p,q,h] at d
        exact ⟨c,a,b,by simp [options],g,p,q,by simp [g]⟩
      have g : x c = true := by by_cases f : x c = true <;> simp_all
      exact ⟨b,c,a,by simp [options],Bool.eq_false_iff.mpr q,g,p,by simp [q]⟩
    · have q : x b = true := by
        by_cases f : x b = true
        · exact f
        by_cases u : x c = true <;> simp [p,f,u] at d
      have g : x c = true := by by_cases f : x c = true <;> simp_all
      exact ⟨a,b,c,by simp [options],Bool.eq_false_iff.mpr p,q,g,by simp [p]⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at t

private theorem extend {rs : Rows (Fin n)} {x : Mask (Fin n)} {u v : Nat}
    (t : triples rs) (d : deg rs x)
    (p : sub (read u) x) (q : ∀ i, read v i = true → x i = false)
    (all : ∀ i, x i = true → read u i = true ∨ i ∈ rs.flatten) :
    ∃ m ∈ scan rs u v, read m = x := by
  induction rs generalizing u v with
  | nil =>
    refine ⟨u,.head _,funext fun i => Bool.eq_iff_iff.mpr ⟨p _,fun g => ?_⟩⟩
    simpa using all i g
  | cons r rs ih =>
    obtain ⟨i,j,k,m,hi,hj,hk,h⟩ := choose x (t r (.head _)) (d r (.head _))
    have valid : (read u i || read v j || read v k) = false := by
      simp only [Bool.or_eq_false_iff]
      apply And.intro
      · exact ⟨Bool.eq_false_iff.mpr fun e => by rw [p i e] at hi; contradiction,
          Bool.eq_false_iff.mpr fun e => by rw [q j e] at hj; contradiction⟩
      exact Bool.eq_false_iff.mpr fun e => by rw [q k e] at hk; contradiction
    have add (a) (l : List (Fin n)) (e) :
        read (a ||| bits l) e = true ↔ read a e = true ∨ e ∈ l := by
      rw [← entry]; simp only [read,Nat.testBit_or,Bool.or_eq_true]
    have p' : sub (read (u ||| bits [j,k])) x := by
      intro e he
      rcases (add _ _ _).mp he with g|g
      · exact p _ g
      rcases List.mem_cons.mp g with rfl|g
      · exact hj
      · exact (List.mem_singleton.mp g).symm ▸ hk
    have q' : ∀ e, read (v ||| bits [i]) e = true → x e = false := by
      intro e he
      rcases (add _ _ _).mp he with g|g
      · exact q _ g
      · exact (List.mem_singleton.mp g).symm ▸ hi
    have all' : ∀ e, x e = true → read (u ||| bits [j,k]) e = true ∨ e ∈ rs.flatten := by
      intro e he
      rw [add]
      rcases all _ he with a|a
      · exact .inl (.inl a)
      exact (List.mem_append.mp a).imp_left (fun g => .inr (h _ g he))
    obtain ⟨w,a,b⟩ := ih (fun z g => t _ (.tail _ g)) (fun z g => d _ (.tail _ g)) p' q' all'
    exact ⟨w,List.mem_flatMap.mpr ⟨_,m,by simp only [valid,Bool.false_eq_true,↓reduceIte]; exact a⟩,b⟩

theorem exhaustive {G : Graph (Fin n)} {rs} (h : G.Regular) (perm : List.Perm rs G.rows)
    {ws x} (d : G.Tour ws x) : ∃ m ∈ scan rs (bits ws) 0, read m = x := by
  apply extend (fun r m => h.triples r (perm.subset m)) (fun r m => d.2.1 r (perm.subset m))
  · exact fun i g => d.1 i ((entry _ _).mp g)
  · simp [read]
  · exact fun i _ => .inr (perm.flatten.symm.subset (by
      rw [Graph.rows,List.flatten_append]; exact List.mem_append_left _ (h.1.2 i)))

/- Flood the selected edges through vertex rows. There is no convergence
assumption: success covers the whole mask, failure needs a proper even subset. -/
def grow (u v r : Nat) := if v &&& r == 0 then v else v ||| (u &&& r)

def flood (rows : List Nat) (u : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let w := rows.foldl (grow u) v
    if w == v || w == u then w else flood rows u k w

private def Paint (x y : Mask (Fin n)) (b : Bool) (v : Nat) :=
  ∀ i, read v i = true → x i = true ∧ y i = b

private theorem expands {G : Graph (Fin n)} {u : Nat} {y}
    (t : triples G.rows) (e : even G.rows (read u)) (s : sub y (read u))
    (a : even G.rows y) (rs : Rows (Fin n)) (ok : rs ⊆ G.rows) (b : Bool) (v : Nat)
    (p : Paint (read u) y b v) :
    sub (read v) (read ((rs.map bits).foldl (grow u) v) : Mask (Fin n)) ∧
      Paint (read u) y b ((rs.map bits).foldl (grow u) v) := by
  induction rs generalizing v with
  | nil => exact ⟨fun _ => id,p⟩
  | cons r rs ih =>
    have m := ok (List.mem_cons_self (a := r) (l := rs))
    have next : sub (read v : Mask (Fin n)) (read (grow u v (bits r))) ∧
        Paint (read u) y b (grow u v (bits r)) := by
      unfold grow
      split
      · exact ⟨fun _ => id,p⟩
      next h =>
        have hit : ∃ i ∈ r, read v i = true := by
          apply Classical.byContradiction
          intro bad
          apply h
          apply beq_iff_eq.mpr
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff,Ne,Bool.and_eq_true,bit]
          rintro ⟨w,j,g,rfl⟩
          exact bad ⟨j,g,w⟩
        obtain ⟨i,g,w⟩ := hit
        obtain ⟨hx,hy⟩ := p i w
        have same := cap_sub (t _ m) (e _ m) (a _ m) s
        constructor
        · intro j hj
          exact (Nat.testBit_or _ _ _).trans (by rw [show v.testBit j.val = true from hj]; rfl)
        intro j hj
        simp only [read,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at hj
        rcases hj with d|⟨d,z⟩
        · exact p j d
        refine ⟨d,?_⟩
        have jmem := (entry r j).mp z
        rcases same with l|l
        · exact (l j jmem).trans ((l i g).symm.trans hy)
        · exact (l j jmem).trans (d.trans (hx.symm.trans ((l _ g).symm.trans hy)))
    obtain ⟨l,f⟩ := ih (fun _ m => ok (.tail _ m)) _ next.2
    exact ⟨fun i h => l _ (next.1 i h),f⟩

private theorem painted {G : Graph (Fin n)} {u : Nat} {y}
    (t : triples G.rows) (e : even G.rows (read u)) (s : sub y (read u))
    (a : even G.rows y) (i : Fin n) (hi : read u i = true) (k) :
    let w := flood (G.rows.map bits) u k (2^i.val)
    read w i = true ∧ Paint (read u) y (y i) w := by
  have loop (v : Nat) (hv : read v i = true) (p : Paint (read u) y (y i) v) :
      let w := flood (G.rows.map bits) u k v
      read w i = true ∧ Paint (read u) y (y i) w := by
    induction k generalizing v with
    | zero => exact ⟨hv,p⟩
    | succ k ih =>
      have q := expands t e s a G.rows (fun _ => id) _ v p
      simp only [flood]
      split
      · exact ⟨q.1 i hv,q.2⟩
      · exact ih _ (q.1 i hv) q.2
  apply loop
  · simp [read,Nat.testBit_two_pow]
  · intro j h
    have eq : i = j := Fin.ext (of_decide_eq_true (by simpa [read,Nat.testBit_two_pow] using h))
    subst j
    exact ⟨hi,rfl⟩

def check (rs : Rows (Fin n)) (u : Nat) (want : Bool) : Bool :=
  let ids := List.ofFn (fun i : Fin n => i)
  match ids.find? (read u) with
  | none => !want
  | some i =>
    let w := flood (rs.map bits) u 12 (2^i.val)
    if want then w == u
    else (ids.any fun j => read u j && !read w j) &&
      rs.all fun r => r.countP (read w) % 2 == 0

theorem checked {G : Graph (Fin n)} {u : Nat} {want : Bool}
    (t : triples G.rows) (e : even G.rows (read u)) (c : check G.rows u want = true) :
    G.Circuit (read u) ↔ want = true := by
  unfold check at c
  dsimp only at c
  split at c
  next h =>
    have z : empty (read u : Mask (Fin n)) := fun i => Bool.eq_false_iff.mpr
      (List.find?_eq_none.mp h i (List.mem_ofFn.mpr ⟨i,rfl⟩))
    exact ⟨fun g => (g.1 z).elim,fun a => by simp [a] at c⟩
  next i h =>
    have hi := List.find?_some h
    let w := flood (G.rows.map bits) u 12 (2^i.val)
    cases want with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,List.any_eq_true,
        List.all_eq_true,beq_iff_eq] at c
      obtain ⟨⟨j,_,d,f⟩,a⟩ := c
      have p := painted t e (fun _ => id) e i hi 12
      refine ⟨fun g => ?_,fun bad => Bool.noConfusion bad⟩
      rcases g.2.2 (read w) (fun l b => (p.2 l b).1) a with z|z
      · exact (p.1.symm.trans (z i)).symm
      · have q : read w j = true := (congrFun z _).trans d
        exact (by rw [q] at f; exact f)
    | true =>
      have eq : w = u := beq_iff_eq.mp c
      refine ⟨fun _ => rfl,fun _ => ⟨fun z => by rw [z] at hi; contradiction,e,?_⟩⟩
      intro y s a
      have p : Paint (read u) y (y i) w := (painted t e s a i hi 12).2
      rw [eq] at p
      cases q : y i with
      | false =>
        left
        intro j
        exact Bool.eq_false_iff.mpr fun b =>
          Bool.noConfusion ((b.symm.trans (p _ (s _ b)).2).trans q)
      | true =>
        exact .inr (funext fun j => Bool.eq_iff_iff.mpr ⟨s _,fun b => (p _ b).2.trans q⟩)

theorem read_xor (u v : Nat) :
    (read (u ^^^ v) : Mask (Fin n)) = diff (read u) (read v) := by
  funext i
  simp only [read,diff,Nat.testBit_xor]

def legal (G : Graph (Fin n)) (ws : List (Fin n)) (u : Nat) :=
  ws.all (read u) && (G.rows.all (fun r => r.countP (read u) == 2)) && check G.rows u true

def certify (G : Graph (Fin n)) (ws : List (Fin n)) (rs : Rows (Fin n)) (us : List Nat) :=
  (scan rs (bits ws) 0).all fun m => us.contains m || check G.rows m false

def table {G : Graph (Fin n)} {ws : List (Fin n)} {R : X → X → Prop}
    (f : X → Nat) (isEdge : X → X → Bool)
    (reg : G.Regular) {rs} (perm : List.Perm rs G.rows) {ids : List X}
    (all : certify G ws rs (ids.map f) = true)
    (ok : ∀ i, legal G ws (f i) = true)
    (distinct : ∀ i j, (∀ e : Fin n, read (f i) e = read (f j) e) → i = j)
    (pairs : ∀ i j, check G.rows (f i ^^^ f j) (isEdge i j) = true)
    (spec : ∀ i j, isEdge i j = true ↔ R i j) : Atlas G ws X R := by
  have valid (i : X) : G.Tour ws (read (f i)) := by
    have e := ok i
    simp only [legal,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at e
    exact ⟨e.1.1,e.1.2,(checked reg.triples (deg_even e.1.2) e.2).mpr rfl⟩
  refine ⟨fun i => read (f i),valid,?_,fun i j h => distinct i j (congrFun h),?_⟩
  · intro x hx
    obtain ⟨m,h,rfl⟩ := exhaustive reg perm hx
    have pass := List.all_eq_true.mp all _ h
    simp only [Bool.or_eq_true] at pass
    rcases pass with b|b
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp b)
      exact ⟨i,rfl⟩
    · exact Bool.noConfusion ((checked reg.triples hx.2.2.2.1 b).mp hx.2.2)
  · intro i j
    rw [Graph.move,← read_xor,← spec]
    exact checked reg.triples (by rw [read_xor]; exact diff_even (valid _).2.1 (valid _).2.1)
      (pairs i j)

#print axioms exhaustive
#print axioms checked
#print axioms table
end Check
end Exchange.Seam
