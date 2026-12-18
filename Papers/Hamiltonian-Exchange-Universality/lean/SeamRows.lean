import SeamMetric

namespace Exchange.Seam

/- Edge IDs are the common ground set of two partitions into triples.
Each row is a vertex. There is no distinguished orientation of a tour. -/
abbrev Rows (E : Type) := List (List E)
abbrev Mask (E : Type) := E → Bool

structure Graph (E : Type) where
  white : Rows E
  black : Rows E

variable {E F : Type}

def cover (rs : Rows E) := rs.flatten.Nodup ∧ ∀ e, e ∈ rs.flatten
def triples (rs : Rows E) := ∀ r ∈ rs, r.length = 3
def thin (x y : List E) := ∀ e ∈ x, ∀ f ∈ x, e ∈ y → f ∈ y → e = f
def simple (rs ss : Rows E) := ∀ x ∈ rs, ∀ y ∈ ss, thin x y

def deg (rs : Rows E) (x : Mask E) := ∀ r ∈ rs, r.countP x = 2
def even (rs : Rows E) (x : Mask E) := ∀ r ∈ rs, r.countP x % 2 = 0
def sub (x y : Mask E) := ∀ e, x e = true → y e = true
def empty (x : Mask E) := ∀ e, x e = false
def diff (x y : Mask E) : Mask E := fun e => x e != y e
def blank : Mask E := fun _ => false
def keeps (ws : List E) (x : Mask E) := ∀ e ∈ ws, x e = true

namespace Graph
variable (G : Graph E)

def order := G.white.length + G.black.length
def rows := G.white ++ G.black
def Regular := cover G.white ∧ cover G.black ∧ triples G.white ∧ triples G.black
def Good := cover G.white ∧ cover G.black ∧ triples G.white ∧ triples G.black ∧
    simple G.white G.black

theorem Good.regular {H : Graph E} (h : H.Good) : H.Regular :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem Regular.triples {H : Graph E} (h : H.Regular) : Seam.triples H.rows :=
  List.forall_mem_append.mpr h.2.2

/-- Nonempty minimal even edge set, i.e. a single circuit. For the difference
of two degree-two sets, cubicity makes its edges alternate. -/
def Circuit (x : Mask E) :=
  ¬empty x ∧ even G.rows x ∧ ∀ y, sub y x → even G.rows y → empty y ∨ y = x

def Tour (ws : List E) (x : Mask E) := keeps ws x ∧ deg G.rows x ∧ G.Circuit x
def move (x y : Mask E) := G.Circuit (diff x y)

end Graph

theorem diff_empty (x y : Mask E) : empty (diff x y) ↔ x = y := by
  simp [empty,diff,funext_iff]

theorem blank_even (rs : Rows E) : even rs blank := by
  intro r _
  have : r.countP (blank : Mask E) = 0 := List.countP_eq_zero.mpr (by simp [blank])
  rw [this]

theorem deg_even {rs : Rows E} {x} (d : deg rs x) : even rs x :=
  fun r h => by rw [d r h]

theorem count_diff (x y : Mask E) (l : List E) :
    l.countP (diff x y) + 2*l.countP (fun e => x e && y e) = l.countP x + l.countP y := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [List.countP_cons]
    by_cases hx : x e = true <;> by_cases hy : y e = true <;>
      simp [diff,hx,hy,Bool.eq_false_iff.mpr] at ih ⊢ <;> omega

theorem diff_even {rs : Rows E} {x y} (a : deg rs x) (b : deg rs y) :
    even rs (diff x y) := by
  intro r m
  have h := count_diff x y r
  rw [a r m,b r m] at h
  omega

theorem cap_sub {r : List E} {x y : Mask E} (t : r.length = 3)
    (hx : r.countP x % 2 = 0) (hy : r.countP y % 2 = 0) (s : sub y x) :
    (∀ e ∈ r, y e = false) ∨ (∀ e ∈ r, y e = x e) := by
  by_cases z : r.countP y = 0
  · left
    simpa using List.countP_eq_zero.mp z
  right
  have b : r.countP x ≤ 3 := t ▸ List.countP_le_length
  have le := List.countP_mono_left (l := r) (fun e _ => s e)
  have eq : r.countP x = r.countP y := by omega
  have more : (r.filter fun e => !y e).countP x = 0 := by
    have c : (r.filter y).countP x = r.countP y := by
      rw [List.countP_filter]
      exact List.countP_congr fun e _ => by simp; exact s e
    have := List.countP_eq_countP_filter_add r x y
    omega
  intro e m
  cases h : y e with
  | true => exact (s e h).symm
  | false =>
    have := List.countP_eq_zero.mp more e (List.mem_filter.mpr ⟨m,by simp [h]⟩)
    exact (Bool.eq_false_iff.mpr this).symm

theorem row_count {rs : Rows E} {x} (d : deg rs x) :
    rs.flatten.countP x = 2 * rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := d r (by simp)
    have t := ih (fun e m => d e (by simp [m]))
    rw [List.flatten_cons,List.countP_append,this,t,List.length_cons]; omega

theorem row_parity {rs : Rows E} {x} (a : even rs x) : rs.flatten.countP x % 2 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have := a r (by simp)
    have t := ih (fun e m => a e (by simp [m]))
    rw [List.flatten_cons,List.countP_append]; omega

theorem cover_count {ws bs : Rows E} (a : cover ws) (b : cover bs) (x : Mask E) :
    ws.flatten.countP x = bs.flatten.countP x := by
  classical
  have single (l : List E) (d : l.Nodup) (e : E) (m : e ∈ l) : l.count e = 1 := by
    induction l with
    | nil => contradiction
    | cons f l ih =>
      obtain ⟨ne,h⟩ := List.nodup_cons.mp d
      by_cases t : f = e
      · subst f; simp [List.count_cons,List.count_eq_zero.mpr ne]
      · simp [List.count_cons,t,ih h ((List.mem_cons.mp m).resolve_left (Ne.symm t))]
  apply List.Perm.countP_eq
  exact List.perm_iff_count.mpr fun e =>
    (single _ a.1 e (a.2 e)).trans (single _ b.1 e (b.2 e)).symm

theorem degree_balance (G : Graph E) (good : G.Regular) : G.white.length = G.black.length := by
  have len {rs : Rows E} (t : triples rs) : rs.flatten.length = 3 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatten_cons,List.length_append,t _ (by simp),List.length_cons,
        ih (fun a m => t a (by simp [m]))]; omega
  have c := cover_count good.1 good.2.1 (fun _ => true)
  have all (l : List E) : l.countP (fun _ => true) = l.length :=
    List.countP_eq_length.mpr (fun _ _ => rfl)
  rw [all,all,len good.2.2.1,len good.2.2.2] at c
  omega

def rowsMap (f : E → F) (rs : Rows E) := rs.map (List.map f)

theorem deg_map (f : E → F) (rs : Rows E) (x : Mask F) :
    deg (rowsMap f rs) x ↔ deg rs (x ∘ f) := by
  simp [deg,rowsMap,List.countP_map]

theorem even_map (f : E → F) (rs : Rows E) (x : Mask F) :
    even (rowsMap f rs) x ↔ even rs (x ∘ f) := by
  simp [even,rowsMap,List.countP_map]

theorem deg_append (rs ss : Rows E) (x : Mask E) :
    deg (rs ++ ss) x ↔ deg rs x ∧ deg ss x := by
  simp only [deg,List.forall_mem_append]

theorem even_append (rs ss : Rows E) (x : Mask E) :
    even (rs ++ ss) x ↔ even rs x ∧ even ss x := by
  simp only [even,List.forall_mem_append]

theorem thin.symm {x y : List E} (h : thin x y) : thin y x :=
  fun e a f b c d => h e c f d a b

theorem thin_map {x y : List E} {f : E → F} (hf : ∀ a b, f a = f b → a = b)
    (h : thin x y) : thin (x.map f) (y.map f) := by
  rintro _ a _ b c d
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp a
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp b
  have pull {i} (hi : f i ∈ y.map f) : i ∈ y := by
    obtain ⟨j,m,eq⟩ := List.mem_map.mp hi
    exact hf _ _ eq ▸ m
  exact congrArg f (h e he g hg (pull c) (pull d))

theorem nodup_map {xs : List E} {f : E → F} (hf : ∀ a b, f a = f b → a = b)
    (d : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (hf _ _ eq)) d)

theorem nodup_append {xs ys : List E} (a : xs.Nodup) (b : ys.Nodup)
    (sep : ∀ e ∈ xs, e ∉ ys) : (xs ++ ys).Nodup := by
  apply List.pairwise_append.mpr
  exact ⟨a,b,fun e m f n eq => sep e m (eq ▸ n)⟩

theorem cap_away {r : List E} {rs : Rows E} (h : cover (r :: rs)) :
    ∀ e ∈ r, e ∉ rs.flatten := by
  intro e m n
  exact (List.pairwise_append.mp (show (r ++ rs.flatten).Nodup from h.1)).2.2 e m e n rfl

theorem cover_tail {r : List E} {rs : Rows E} (h : cover (r :: rs)) : rs.flatten.Nodup :=
  (List.pairwise_append.mp (show (r ++ rs.flatten).Nodup from h.1)).2.1

/-- An open shore has its black port removed. -/
structure Shore (E : Type) where
  white : Rows E
  black : Rows E
  port : Label → E

namespace Shore
variable (A : Shore E)

def cap := List.ofFn A.port
def close : Graph E := ⟨A.white,A.cap :: A.black⟩
def inside := A.white ++ A.black

theorem mem_cap (i) : A.port i ∈ A.cap := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem port_inj (h : A.close.Regular) (a b : Label) (eq : A.port a = A.port b) : a = b := by
  have nd := (List.pairwise_append.mp
    (show (A.cap ++ A.black.flatten).Nodup from h.2.1.1)).1
  have aux (i j : Label) (lt : i.val < j.val) : A.port i ≠ A.port j := by
    have u := List.pairwise_iff_getElem.mp nd i.val j.val
      (by simp [cap]) (by simp [cap]) lt
    simpa only [cap,List.getElem_ofFn] using u
  by_cases l : a.val < b.val
  · exact (aux a b l eq).elim
  by_cases r : b.val < a.val
  · exact (aux b a r eq.symm).elim
  exact Fin.ext (by omega)

theorem close_deg (h : A.close.Regular) (x) : deg A.close.rows x ↔ deg A.inside x := by
  simp only [Graph.rows,close,inside,deg_append]
  simp only [deg,List.forall_mem_cons]
  constructor
  · exact fun d => ⟨d.1,d.2.2⟩
  · rintro ⟨l,r⟩
    have a := degree_balance A.close h
    have b := cover_count h.1 h.2.1 x
    change A.white.length = A.black.length + 1 at a
    change A.white.flatten.countP x = (A.cap ++ A.black.flatten).countP x at b
    rw [List.countP_append,row_count l,row_count r] at b
    exact ⟨l,by omega,r⟩

theorem close_even (h : A.close.Regular) (x) : even A.close.rows x ↔ even A.inside x := by
  simp only [Graph.rows,close,inside,even_append]
  simp only [even,List.forall_mem_cons]
  constructor
  · exact fun d => ⟨d.1,d.2.2⟩
  · rintro ⟨l,r⟩
    have p := row_parity l
    have q := row_parity r
    have b := cover_count h.1 h.2.1 x
    change A.white.flatten.countP x = (A.cap ++ A.black.flatten).countP x at b
    rw [List.countP_append] at b
    exact ⟨l,by omega,r⟩

theorem cap_in : A.cap ∈ A.close.rows := List.mem_append_right _ (.head _)

#print axioms close_deg
#print axioms close_even
end Shore
end Exchange.Seam
