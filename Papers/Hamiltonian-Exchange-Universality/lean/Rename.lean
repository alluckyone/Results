import GraphTests
import OptionCycles

namespace Exchange.Table
variable {V W : Type} (G : Table V) (f : V → W)

def rename : Table W := ⟨G.vs.map f,G.es.map (Prod.map f f)⟩

/-- Specification only. Actual output masks are lists mapped by `Prod.map`. -/
noncomputable def image (X : State V) (p : W × W) : Bool := by
  classical exact decide (∃ a, X a = true ∧ Prod.map f f a = p)

theorem image_iff (X : State V) (p) :
    image f X p = true ↔ ∃ a, X a = true ∧ Prod.map f f a = p := by simp [image]

theorem image_mask [DecidableEq V] [DecidableEq W] (x : Mask V) :
    mark (x.map (Prod.map f f)) = image f (mark x) := by
  funext p
  rw [Bool.eq_iff_iff,marked,image_iff,List.mem_map]
  simp only [marked]

variable (inj : ∀ a b, f a = f b → a = b)
include inj

private theorem pair_inj (a b : V × V) (e : Prod.map f f a = Prod.map f f b) : a = b :=
  Prod.ext (inj _ _ (congrArg Prod.fst e)) (inj _ _ (congrArg Prod.snd e))

theorem well_rename (ok : G.well) : (G.rename f).well := by
  refine ⟨distinct_map inj ok.1,distinct_map (pair_inj f inj) ok.2.1,?_⟩
  rw [rename]
  intro p h
  obtain ⟨⟨u,v⟩,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨a,b⟩,ne,r⟩ := ok.2.2 (u,v) m
  refine ⟨⟨List.mem_map_of_mem a,List.mem_map_of_mem b⟩,fun e => ne (inj _ _ e),?_⟩
  intro q
  obtain ⟨y,n,e⟩ := List.mem_map.mp q
  exact r (pair_inj f inj y (u,v).swap e ▸ n)

theorem image_hit (X : State V) (p) : image f X (Prod.map f f p) = X p := by
  rw [Bool.eq_iff_iff,image_iff]
  exact ⟨fun ⟨a,h,e⟩ => pair_inj f inj a p e ▸ h,fun h => ⟨p,h,rfl⟩⟩

private theorem whole (X : State V) : (G.rename f).supports (image f X) ↔ G.supports X := by
  constructor
  · intro h p m
    obtain ⟨a,u,e⟩ := List.mem_map.mp (h _ ((image_iff _ _ _).mpr ⟨p,m,rfl⟩))
    exact pair_inj f inj a p e ▸ u
  · intro h p m
    obtain ⟨a,u,rfl⟩ := (image_iff _ _ _).mp m
    exact List.mem_map_of_mem (h _ u)

omit inj in
theorem preimage {Y} (h : (G.rename f).supports Y) : ∃ X, image f X = Y := by
  let X (a : V × V) := Y (Prod.map f f a)
  refine ⟨X,?_⟩
  funext p
  rw [Bool.eq_iff_iff,image_iff]
  constructor
  · rintro ⟨a,m,rfl⟩; exact m
  · intro m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (h _ m)
    exact ⟨a,m,rfl⟩

private theorem travel {R : V → V → Prop} {S : W → W → Prop}
    (e : ∀ u v, S (f u) (f v) ↔ R u v) (u v) :
    Reach (· ∈ (G.rename f).vs) S (f u) (f v) ↔ Reach (· ∈ G.vs) R u v := by
  have real : Realizes (· ∈ G.vs) R (· ∈ (G.rename f).vs) S f := by
    refine ⟨fun a => ?_,inj,fun b m => ?_,e⟩
    · exact ⟨fun m => by obtain ⟨x,h,r⟩ := List.mem_map.mp m; exact inj _ _ r ▸ h,
        fun h => List.mem_map_of_mem h⟩
    · obtain ⟨a,_,r⟩ := List.mem_map.mp m
      exact ⟨a,r⟩
  exact exists_congr fun _ => real.walk

theorem image_path (X : State V) (u v) :
    Reach (· ∈ (G.rename f).vs) (adj (image f X)) (f u) (f v) ↔
      Reach (· ∈ G.vs) (adj X) u v := by
  apply G.travel f inj
  intro a b
  unfold adj
  rw [show image f X (f a,f b) = _ from image_hit f inj X (a,b),
    show image f X (f b,f a) = _ from image_hit f inj X (b,a)]

private theorem diff (X Y : State V) (u v) :
    delta (image f X) (image f Y) (f u) (f v) ↔ delta X Y u v := by
  unfold delta
  rw [show image f X (f u,f v) = _ from image_hit f inj X (u,v),
    show image f Y (f u,f v) = _ from image_hit f inj Y (u,v)]

omit inj in
theorem diff_support {X Y : State V} {u v} (d : delta (image f X) (image f Y) u v) :
    ∃ a b, f a = u ∧ f b = v := by
  rcases delta_edge d with h|h <;>
    obtain ⟨⟨a,b⟩,_,e⟩ := (image_iff _ _ _).mp h <;>
    exact ⟨a,b,Prod.mk.inj e⟩

private theorem connected (X Y : State V) :
    Network.joined (· ∈ (G.rename f).vs) (delta (image f X) (image f Y)) ↔
    Network.joined (· ∈ G.vs) (delta X Y) := by
  let D := delta (image f X) (image f Y)
  have trace (a b) : D (f a) (f b) ∨ D (f b) (f a) ↔ delta X Y a b ∨ delta X Y b a :=
    or_congr (diff f inj X Y a b) (diff f inj X Y b a)
  have range {u v} (h : D u v ∨ D v u) : ∃ a b, f a = u ∧ f b = v := by
    rcases h with l|l
    · exact diff_support f l
    · obtain ⟨a,b,p,q⟩ := diff_support f l; exact ⟨b,a,q,p⟩
  have path := G.travel f inj (S := fun u v => D u v ∨ D v u)
    (R := fun a b => delta X Y a b ∨ delta X Y b a) trace
  constructor
  · rintro ⟨⟨u,v,d⟩,h⟩
    obtain ⟨a,b,rfl,rfl⟩ := diff_support f d
    exact ⟨⟨a,b,(diff f inj _ _ _ _).mp d⟩,fun i j l m x y =>
      (path i l).mp (h _ _ _ _ ((trace i j).mpr x) ((trace l m).mpr y))⟩
  · rintro ⟨⟨a,b,d⟩,h⟩
    refine ⟨⟨f a,f b,(diff f inj _ _ _ _).mpr d⟩,fun i j l m x y => ?_⟩
    obtain ⟨u,v,rfl,rfl⟩ := range x
    obtain ⟨p,q,rfl,rfl⟩ := range y
    exact (path u p).mpr (h _ _ _ _ ((trace u v).mp x) ((trace p q).mp y))

private theorem diff_image (X Y : State V) (u v) :
    delta (image f X) (image f Y) u v ↔ ∃ a b, f a = u ∧ f b = v ∧ delta X Y a b := by
  constructor
  · intro h
    obtain ⟨a,b,rfl,rfl⟩ := diff_support f h
    exact ⟨a,b,rfl,rfl,(diff f inj _ _ _ _).mp h⟩
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact (diff f inj _ _ _ _).mpr h

theorem length_image {X Y : State V} {l} (h : DiffLength X Y l) :
    DiffLength (image f X) (image f Y) l := by
  obtain ⟨xs,d,m,t⟩ := h
  refine ⟨xs.map (Prod.map f f),distinct_map (pair_inj f inj) d,by rw [List.length_map,m],?_⟩
  rintro ⟨u,v⟩
  rw [List.mem_map,diff_image f inj]
  constructor
  · rintro ⟨⟨a,b⟩,r,e⟩
    exact ⟨a,b,(Prod.mk.inj e).1,(Prod.mk.inj e).2,(t _).mp r⟩
  · rintro ⟨a,b,rfl,rfl,r⟩
    exact ⟨(a,b),(t _).mpr r,rfl⟩

variable [DecidableEq V] [DecidableEq W]

theorem star_rename (v) : (G.rename f).star (f v) = (G.star v).map (Prod.map f f) := by
  simp only [star,rename,List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro p _
  rw [Function.comp_apply,decide_eq_decide,Prod.map_fst,Prod.map_snd]
  exact or_congr ⟨inj _ _,congrArg _⟩ ⟨inj _ _,congrArg _⟩

theorem two_rename (X : State V) : (G.rename f).two (image f X) ↔ G.two X := by
  rw [two,two,G.whole f inj]
  simp only [show (G.rename f).vs = G.vs.map f from rfl,
    List.forall_mem_map,G.star_rename f inj,List.countP_map,Function.comp_def,image_hit f inj]

theorem move_rename (X Y : State V) :
    (G.rename f).move (image f X) (image f Y) ↔ G.move X Y := by
  rw [move,move,G.connected f inj]
  simp only [show (G.rename f).vs = G.vs.map f from rfl,List.forall_mem_map,G.star_rename f inj,
    Network.trades,List.countP_map,Function.comp_def,image_hit f inj]

omit [DecidableEq V] [DecidableEq W] in
theorem cover_rename (ok : G.well) (X : State V) (k) :
    (G.rename f).covered (image f X) k ↔ G.covered X k := by
  classical
  constructor
  · rintro ⟨ys,b,h⟩
    let rs := G.vs.filter fun a => decide (f a ∈ ys)
    have len : rs.length ≤ ys.length := by
      have sub : rs.Sublist G.vs := List.filter_sublist
      rw [← List.length_map (f := f)]
      apply lower_card (distinct_map inj (sub.nodup ok.1))
      intro y m
      obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
      exact of_decide_eq_true (List.mem_filter.mp e).2
    refine ⟨rs,Nat.le_trans len b,fun v m => ?_⟩
    obtain ⟨u,g,t,p⟩ := h (f v) (List.mem_map_of_mem m)
    obtain ⟨a,l,rfl⟩ := List.mem_map.mp p.start
    exact ⟨a,List.mem_filter.mpr ⟨l,decide_eq_true g⟩,(G.image_path f inj X a v).mp ⟨t,p⟩⟩
  · rintro ⟨rs,b,h⟩
    refine ⟨rs.map f,by simpa using b,fun v m => ?_⟩
    obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,l,p⟩ := h a g
    exact ⟨f u,List.mem_map_of_mem l,(G.image_path f inj X u a).mpr p⟩

/-- Renaming does not restrict intermediate states to those printed
by the construction. Every supported mask on the new table pulls back. -/
theorem rename_model (ok : G.well) (k) :
    Realizes (G.allowed k) G.move ((G.rename f).allowed k) (G.rename f).move (image f) where
  legal X := and_congr (G.two_rename f inj X) (G.cover_rename f inj ok X k)
  inj X Y e := funext fun p => by rw [← image_hit f inj X p,e,image_hit f inj]
  onto _ h := G.preimage f h.1.1
  edge := G.move_rename f inj

theorem cycles_rename {X Y : State V} {l} (h : CyclePair G.two G.move X Y l) :
    CyclePair (G.rename f).two (G.rename f).move (image f X) (image f Y) l := by
  obtain ⟨M,m,a,b,left,right,parts,disjoint⟩ := h
  refine ⟨image f M,(G.two_rename f inj _).mpr m,(G.move_rename f inj _ _).mpr a,
    (G.move_rename f inj _ _).mpr b,length_image f inj left,length_image f inj right,?_,?_⟩
  · intro u v
    simp only [diff_image f inj,parts,and_or_left,exists_or]
  · intro u v a b x y
    obtain ⟨p,q,rfl,rfl,g⟩ := (diff_image f inj _ _ _ _).mp x
    obtain ⟨r,s,rfl,rfl,h⟩ := (diff_image f inj _ _ _ _).mp y
    obtain ⟨i,j,k,l⟩ := disjoint _ _ _ _ g h
    exact ⟨fun e => i (inj _ _ e),fun e => j (inj _ _ e),
      fun e => k (inj _ _ e),fun e => l (inj _ _ e)⟩

#print axioms image_mask
#print axioms well_rename
#print axioms rename_model
#print axioms cycles_rename
end Exchange.Table
