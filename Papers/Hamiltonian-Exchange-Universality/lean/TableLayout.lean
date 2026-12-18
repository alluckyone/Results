import Instances
import Work

namespace Exchange.Table
variable {V W : Type} {w d k : Nat} (G : Table V)

/-- A linear order on the actual vertex list, without unused positions. -/
def Banded (b : Nat) :=
  ∃ p : V → Nat, (∀ u ∈ G.vs, p u < G.vs.length) ∧
    (∀ u ∈ G.vs, ∀ v ∈ G.vs, p u = p v → u = v) ∧
    ∀ e ∈ G.es, p e.1 ≤ p e.2+b ∧ p e.2 ≤ p e.1+b

theorem banded_rename (f : V → W) (inj : ∀ a b, f a = f b → a = b)
    (h : G.Banded d) : (G.rename f).Banded d := by
  classical
  obtain ⟨p,range,one,edge⟩ := h
  let r (v : W) := if e : ∃ u, f u = v then p e.choose else 0
  have eq (a) : r (f a) = p a := by
    have e : ∃ u, f u = f a := ⟨a,rfl⟩
    rw [show r (f a) = _ from dif_pos e,inj _ _ e.choose_spec]
  refine ⟨r,?_,?_,?_⟩ <;> simp only [rename,List.forall_mem_map,eq,List.length_map,
    Prod.map_fst,Prod.map_snd]
  · exact range
  · exact fun u a v b t => congrArg f (one _ a _ b t)
  · exact edge

variable (g : V → Nat)

def stripe (i : Nat) := G.vs.filter fun v => decide (g v = i)
private def below (i : Nat) := G.vs.countP fun v => decide (g v < i)

private theorem below_succ (i : Nat) : G.below g (i+1) = G.below g i + (G.stripe g i).length := by
  unfold below stripe
  rw [← List.countP_eq_length_filter]
  induction G.vs with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons,decide_eq_true_eq,ih]
    split <;> split <;> split <;> omega

variable [DecidableEq V]

private def index (xs : List V) (x : V) := xs.findIdx (fun y => decide (y = x))

private theorem index_lt {xs : List V} {x} (m : x ∈ xs) : index xs x < xs.length :=
  List.findIdx_lt_length.mpr ⟨x,m,by simp⟩

private theorem index_inj {xs : List V} {x y} (mem : y ∈ xs)
    (h : index xs x = index xs y) : x = y := by
  have lt := index_lt mem
  exact (of_decide_eq_true ((List.findIdx_eq lt).mp h).1).symm.trans
    (of_decide_eq_true (List.findIdx_getElem (w := lt)))

/-- Order stripes by number, breaking ties by the original vertex list.
Counting the preceding vertices compresses every gap, including empty stripes. -/
theorem banded_of_stripes (ok : G.well) (size : ∀ i, (G.stripe g i).length ≤ w)
    (span : ∀ e ∈ G.es, g e.1 ≤ g e.2+d ∧ g e.2 ≤ g e.1+d) : G.Banded ((d+1)*w) := by
  let p (v : V) := G.below g (g v) + index (G.stripe g (g v)) v
  have mem (v) (m : v ∈ G.vs) : v ∈ G.stripe g (g v) := List.mem_filter.mpr ⟨m,by simp⟩
  have lo (v) : G.below g (g v) ≤ p v := Nat.le_add_right ..
  have hi (v) (m : v ∈ G.vs) : p v < G.below g (g v+1) := by
    rw [below_succ]
    exact Nat.add_lt_add_left (index_lt (mem v m)) _
  have bounds (i j : Nat) :
      G.below g i ≤ G.below g (i+j) ∧ G.below g (i+j) ≤ G.below g i + j*w := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ,below_succ,Nat.succ_mul]
      have := size (i+j)
      constructor <;> omega
  have mono {i j} (le : i ≤ j) : G.below g i ≤ G.below g j := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    exact (bounds _ r).1
  have near (u v) (m : u ∈ G.vs) (h : g u ≤ g v+d) : p u ≤ p v+(d+1)*w := by
    have := mono (show g u+1 ≤ g v+(d+1) by omega)
    have := (bounds (g v) (d+1)).2
    have := hi u m
    have := lo v
    omega
  refine ⟨p,fun u m => Nat.lt_of_lt_of_le (hi u m) List.countP_le_length,?_,?_⟩
  · intro u a v b h
    have eq : g u = g v := by
      have := lo u; have := lo v; have := hi u a; have := hi v b
      by_cases l : g u < g v
      · have := mono (show g u+1 ≤ g v from l); omega
      by_cases r : g v < g u
      · have := mono (show g v+1 ≤ g u from r); omega
      omega
    unfold p at h
    rw [eq] at h
    exact index_inj (mem v b) (Nat.add_left_cancel h)
  · intro e m
    obtain ⟨a,b⟩ := (ok.2.2 _ m).1
    exact ⟨near _ _ a (span e m).1,near _ _ b (span e m).2⟩

def ShortMoves (k b : Nat) :=
  ∀ X Y, G.allowed k X → G.allowed k Y → G.move X Y → ∃ l, l ≤ b ∧ DiffLength X Y l

/-- When every cross-stripe edge is fixed, connectedness traps the
entire difference in one stripe. Only its incidence rows are needed. -/
theorem short_of_stripes (ok : G.well) (size : ∀ i, (G.stripe g i).length ≤ w)
    (degree : ∀ v ∈ G.vs, (G.star v).length ≤ 3)
    (inside : ∀ X Y, G.allowed k X → G.allowed k Y → ∀ u v, delta X Y u v → g u = g v) :
    G.ShortMoves k (3*w) := by
  classical
  intro X Y a b step
  have host (u v) (h : delta X Y u v) : (u,v) ∈ G.es :=
    (delta_edge h).elim (a.1.1 _) (b.1.1 _)
  have vertices (u v) (h : delta X Y u v) := (ok.2.2 _ (host u v h)).1
  obtain ⟨⟨u,v,h⟩,piece⟩ := (Network.piece_iff vertices).mpr step.1
  let xs := G.stripe g (g u)
  have same (i j) (e : delta X Y i j) : g i = g u :=
    (piece (fun z => g z = g u) (fun x y d => by simp only [inside X Y a b x y d])
      u v i j h e).mp rfl
  let ds := G.es.filter (fun p => decide (delta X Y p.1 p.2))
  have mem (p) : p ∈ ds ↔ delta X Y p.1 p.2 := by
    unfold ds
    rw [List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp (host _ _)
  have nd : ds.Nodup := List.filter_sublist.nodup ok.2.1
  refine ⟨ds.length,?_,ds,nd,rfl,mem⟩
  have sub : ds.length ≤ (xs.flatMap G.star).length := by
    apply lower_card nd
    rintro ⟨i,j⟩ m
    have e := (mem _).mp m
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨(vertices i j e).1,
      decide_eq_true (same i j e)⟩,List.mem_filter.mpr ⟨host i j e,by simp⟩⟩
  have cap := Work.sum_bound_mem xs (fun z => (G.star z).length)
    (fun z m => degree z (List.mem_filter.mp m).1)
  rw [List.length_flatMap] at sub
  have : xs.length ≤ w := size _
  omega

theorem short_rename [DecidableEq W] (ok : G.well) (f : V → W)
    (inj : ∀ a b, f a = f b → a = b) (h : G.ShortMoves k d) : (G.rename f).ShortMoves k d := by
  intro X Y a b step
  have model := G.rename_model f inj ok k
  obtain ⟨x,rfl⟩ := model.onto X a
  obtain ⟨y,rfl⟩ := model.onto Y b
  obtain ⟨l,le,e⟩ := h x y ((model.legal _).mp a) ((model.legal _).mp b)
    ((model.edge _ _).mp step)
  exact ⟨l,le,length_image f inj e⟩

#print axioms banded_rename
#print axioms banded_of_stripes
#print axioms short_of_stripes
#print axioms short_rename
end Exchange.Table
