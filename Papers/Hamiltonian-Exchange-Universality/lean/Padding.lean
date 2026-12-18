import Projection

namespace Exchange.Splice
open Blocks

/-- In host order, so filtering the eleven edges returns the same list. -/
def patch (dirty : Bool) : Edges :=
  if dirty then [(0,2),(1,3),(2,3),(4,5),(4,6),(5,7),(6,7)]
  else [(0,2),(1,3),(2,6),(3,7),(4,5),(4,6),(5,7)]

theorem pattern (b : Bool) :
    (Blocks.cube.filter (patch b).contains = patch b) ∧
    (∀ v : Fin 8, deg (patch b) v + Network.extra v true true = 2) ∧
    (patch b).all (fun e => (decide (4 ≤ e.1) == decide (4 ≤ e.2)) || !b) = true := by
  cases b <;> decide

private theorem trace {α : Type} (b : Bool) (f : Nat → α)
    (mono : ∀ e ∈ patch b, f e.1 = f e.2) (v : Nat) (h : v < 8) :
    f v = if b ∧ 4 ≤ v then f 4 else f 0 := by
  have vs : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  cases b
  · simp only [patch,Bool.false_eq_true,if_false,List.forall_mem_cons] at mono
    obtain ⟨a,c,e,g,j,k,l,_⟩ := mono
    rcases vs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [a.symm,c,e.symm,g,j.symm,k,l.symm]
  · simp only [patch,if_true,List.forall_mem_cons] at mono
    obtain ⟨a,c,e,g,j,k,_,_⟩ := mono
    rcases vs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [a.symm,c,e.symm,g.symm,j.symm,k.symm]

variable {ι : Type} {s d k : Nat} (A : Splice ι s d) [DecidableEq ι]

private def keep (B : A.net.Pair s → Bool) : A.Set
  | (.inl u,.inl v) => if (u,v) = A.cut then false else B (u,v)
  | _ => false

def insert (B : A.net.Pair s → Bool) (b : Bool) (p : A.Pair) :=
  A.keep B p || (indices (d+1)).any (fun j => decide (p = A.link j)) ||
    (indices d).any fun i => (patch b).any fun e => decide (p = A.inner i e)

theorem inserted (B : A.net.Pair s → Bool) (b : Bool) (p : A.Pair) :
    A.insert B b p = true ↔
    (∃ q, B q = true ∧ q ≠ A.cut ∧ p = A.outer q) ∨
    (∃ j, p = A.link j) ∨ ∃ i e, e ∈ patch b ∧ p = A.inner i e := by
  simp only [insert,Bool.or_eq_true,List.any_eq_true,listed,true_and,decide_eq_true_eq,or_assoc]
  apply or_congr_left
  constructor
  · rcases p with ⟨a|a,c|c⟩ <;> simp only [keep,Bool.false_eq_true,false_implies]
    split
    · simp
    · exact fun h => ⟨(a,c),h,by assumption,rfl⟩
  · rintro ⟨⟨u,v⟩,h,n,rfl⟩; simp [keep,outer,n,h]

theorem inserted_link (B : A.net.Pair s → Bool) (b : Bool) (j) :
    A.insert B b (A.link j) = true :=
  (A.inserted B b _).mpr (.inr (.inl ⟨_,rfl⟩))

theorem inserted_inner (B : A.net.Pair s → Bool) (b : Bool) (i e) :
    A.insert B b (A.inner i e) = true ↔ e ∈ patch b := by
  rw [inserted]
  refine ⟨?_,fun m => .inr (.inr ⟨i,e,m,rfl⟩)⟩
  rintro (⟨_,_,_,q⟩|⟨j,q⟩|⟨j,f,m,q⟩)
  · simp [inner,outer] at q
  · exact (A.not_inner j i e q.symm).elim
  · rw [(A.inner_inj q).2]; exact m

theorem left_inverse (B : A.net.Pair s → Bool) (on : B A.cut = true) (b : Bool) :
    A.down (A.insert B b) = B := by
  funext p
  by_cases h : p = A.cut
  · simp [h,down,inserted_link,on]
  rw [down,if_neg h,Bool.eq_iff_iff,inserted]
  refine ⟨?_,fun m => .inl ⟨_,m,h,rfl⟩⟩
  rintro (⟨q,m,_,r⟩|⟨j,r⟩|⟨_,_,_,r⟩)
  · rwa [A.outer_inj r]
  · exact (h (A.old_link r.symm)).elim
  · simp [outer,inner] at r

theorem inserted_two {B : A.net.Pair s → Bool} (h : A.net.twoFactor B)
    (on : B A.cut = true) (b : Bool) : A.twoFactor (A.insert B b) := by
  constructor
  · intro p m
    rcases (A.inserted B b p).mp m with ⟨q,r,n,e⟩|l|⟨i,f,r,e⟩
    · exact .inl ⟨_,h.1 q r,n,e⟩
    · exact .inr (.inl l)
    · have sub : (patch b).Sublist Blocks.cube := (pattern b).1 ▸ List.filter_sublist
      exact .inr (.inr ⟨i,f,sub.subset r,e⟩)
  · rintro (u|⟨i,a⟩) v
    · rw [A.old_degree _ (by simp [inserted_link]),A.left_inverse _ on]
      exact h.2 _ v
    · have eq : A.panel (A.insert B b) i = patch b := by
        refine Eq.trans (List.filter_congr ?_) (pattern b).1
        intro e _
        rw [Bool.eq_iff_iff,Function.comp_apply,inserted_inner,List.contains_iff_mem]
      rw [cube_degree,eq,inserted_link,inserted_link]
      exact (pattern b).2.1 ⟨a,v⟩

abbrev Point := Active ι (A.net.Slot s)

noncomputable def write (z : A.Point) (b : Bool) := A.insert (A.net.embed s z).edges b

omit [DecidableEq ι] in
theorem selected (z : A.Point) : (A.net.embed s z).edges A.cut = true := by
  rw [Network.Factor.mem_edges,cut,Network.Factor.cord_edge]; rfl

theorem down_write (z : A.Point) (b) : A.down (A.write z b) = (A.net.embed s z).edges :=
  A.left_inverse _ (A.selected z) b

theorem written (z : A.Point) (b) : A.twoFactor (A.write z b) :=
  A.inserted_two (A.net.embed s z).degree_two (A.selected z) b

theorem difference (x y : A.Point) (b : Bool) :
    delta (A.write x b) (A.write y b) =
      apart (delta (A.net.embed s x).edges (A.net.embed s y).edges) (fun _ _ => False) := by
  rw [A.separate (A.written x b) (A.written y b) (by simp [write,inserted_link]),
    down_write,down_write]
  have eq : (fun u v => delta (A.write x b) (A.write y b) (.inr u) (.inr v)) =
      fun _ _ => False := by
    funext u v; simp [delta,write,insert,keep]
  rw [eq]

theorem exchange (hs : 1 ≤ s) (x y : A.Point) (b : Bool) :
    A.alternating (A.write x b) (A.write y b) ↔ Cart One One x y := by
  rw [A.move hs (A.written x b) (A.written y b),difference,apart_iff,A.old_move,
    A.net.exchange_iff s x y (by omega)]
  have none : ¬Piece (fun _ _ : Fin d × Nat => False) := by rintro ⟨⟨_,_,m⟩,_⟩; exact m
  simp [none]

private def root (b : Bool) : A.Node → A.Node
  | .inl _ => .inl A.cut.1
  | .inr (i,a) => if b ∧ 4 ≤ a then .inr (i,4) else .inl A.cut.1

private theorem span {α : Type} (z : A.Point) (ok : A.net.formula.bad z.1 = 0)
    (b : Bool) (f : A.Node → α) (mono : ∀ p, A.write z b p = true → f p.1 = f p.2)
    (v) (hv : A.vertex v) : f v = f (A.root b v) := by
  have panel (i : Fin d) (a : Nat) (ha : a < 8) :
      f (.inr (i,a)) = if b ∧ 4 ≤ a then f (.inr (i,4)) else f (.inr (i,0)) :=
    trace b (fun x => f (.inr (i,x))) (fun e m => mono _ ((A.inserted_inner _ b i e).mpr m)) a ha
  have across (j) : f (A.link j).2 = f (.inl A.cut.1) := by
    rw [← mono _ (A.inserted_link _ b j)]
    induction j using Fin.induction with
    | zero => rw [start]
    | succ i ih =>
      rw [leave,panel i 1 (by decide),if_neg (by omega)]
      have t := mono _ (A.inserted_link _ b i.castSucc)
      rw [enter] at t
      exact t.symm.trans ih
  have old : (A.net.embed s z).mono (fun a => f (.inl a)) := by
    intro x y h
    by_cases e : (x,y) = A.cut
    · have last := across (Fin.last d)
      rw [finish,← e] at last
      exact last.symm
    · exact mono (A.outer (x,y)) ((A.inserted _ b _).mpr
        (.inl ⟨(x,y),(Network.Factor.mem_edges _ _).mpr h,e,rfl⟩))
  rcases v with u|⟨i,a⟩
  · obtain ⟨ys,bound,all⟩ := (A.net.embed s z).colours old
    rw [Network.active_count,ok] at bound
    have hit := all A.cut.1 (A.net.host_vertices _ A.removed).1
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show ys.length = 1 by
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem hit); omega)
    exact (List.mem_singleton.mp (all u hv)).trans (List.mem_singleton.mp hit).symm
  · have first := across i.castSucc
    rw [enter] at first
    simp only [root,panel i a hv,first]
    split <;> rfl

private theorem upper (z : A.Point) (ok : A.net.formula.bad z.1 = 0) (b : Bool) :
    A.covers (A.write z b) (1 + if b then d else 0) := by
  let xs : List A.Node := if b then (indices d).map (fun i => .inr (i,4)) else []
  refine ⟨.inl A.cut.1 :: xs,by cases b <;> simp [xs,indices,Nat.add_comm],fun v hv => ?_⟩
  have mem : A.root b v ∈ .inl A.cut.1 :: xs := by
    rcases v with u|⟨i,a⟩
    · exact List.mem_cons_self ..
    · rw [root]; split
      · rename_i h; simp [xs,h.1,listed]
      · exact List.mem_cons_self ..
  have valid : A.vertex (A.root b v) := by
    have left : A.vertex (.inl A.cut.1) := (A.net.host_vertices _ A.removed).1
    rcases v with u|⟨i,a⟩
    · exact left
    · rw [root]; split
      · exact (by decide : 4 < 8)
      · exact left
  let f := Reach A.vertex (A.adjacent (A.write z b)) (A.root b v)
  have mono (p) (e : A.write z b p = true) : f p.1 = f p.2 := by
    obtain ⟨x,y⟩ := A.host_vertices p ((A.written z b).1 p e)
    apply propext
    exact ⟨fun r => Reach.trans r ⟨1,.single x (.inl e) y⟩,
      fun r => Reach.trans r ⟨1,.single y (.inr e) x⟩⟩
  refine ⟨_,mem,?_⟩
  change f v
  rw [A.span z ok b f mono v hv]
  exact ⟨0,.nil valid⟩

private theorem lower (z : A.Point) (b : Bool) (h : A.covers (A.write z b) k) :
    1 + (if b then d else 0) ≤ k := by
  let f : A.Node → Nat := Sum.elim (fun _ => 0)
    (fun p => if b ∧ 4 ≤ p.2 then p.1.val+1 else 0)
  have mono (p) (m : A.write z b p = true) : f p.1 = f p.2 := by
    rcases (A.inserted _ b p).mp m with ⟨_,_,_,rfl⟩|⟨j,rfl⟩|⟨i,e,r,rfl⟩
    · rfl
    · have l : f (A.link j).1 = 0 := by cases j using Fin.cases <;> simp [f]
      rw [l]; cases j using Fin.lastCases <;> simp [f]
    · have same := List.all_eq_true.mp (pattern b).2.2 e r
      cases b <;> simp [inner,f] at same ⊢
      simp only [same]
  obtain ⟨xs,bound,cover⟩ := h
  have hit (v) (hv : A.vertex v) : f v ∈ xs.map f := by
    obtain ⟨u,m,_,w⟩ := cover v hv
    refine List.mem_map.mpr ⟨u,m,?_⟩
    clear m hv
    induction w with
    | nil => rfl
    | @cons u v _ _ _ r _ ih =>
      rcases r with e|e
      · exact (mono (u,v) e).trans ih
      · exact (mono (v,u) e).symm.trans ih
  have sub (a) (ha : a ∈ List.range (1 + if b then d else 0)) : a ∈ xs.map f := by
    cases a with
    | zero => exact hit (.inl A.cut.1) (A.net.host_vertices _ A.removed).1
    | succ a =>
      rw [List.mem_range] at ha
      cases b
      · simp at ha
      · exact hit (.inr (⟨a,by simp at ha; omega⟩,4)) (by decide : 4 < 8)
  have l := lower_card List.nodup_range sub
  rw [List.length_range,List.length_map] at l
  exact Nat.le_trans l bound

theorem exact (z : A.Point) (ok : A.net.formula.bad z.1 = 0) (b : Bool) :
    Minimum (fun k => A.permitted k (A.write z b)) (1 + if b then d else 0) :=
  ⟨⟨A.written z b,A.upper z ok b⟩,fun _ h => A.lower z b h.2⟩

def tour (E : A.Set) := A.twoFactor E ∧
  ∀ u v, A.vertex u → A.vertex v → Reach A.vertex (A.adjacent E) u v

theorem clean (z : A.Point) (ok : A.net.formula.bad z.1 = 0) : A.tour (A.write z false) := by
  obtain ⟨xs,b,h⟩ := A.upper z ok false
  refine ⟨A.written z false,fun u v a c => ?_⟩
  obtain ⟨x,m,_,w⟩ := h u a
  obtain ⟨y,n,_,t⟩ := h v c
  obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by
    have := List.length_pos_iff.mpr (List.ne_nil_of_mem m); simp at b; omega)
  obtain rfl := List.mem_singleton.mp m
  obtain rfl := List.mem_singleton.mp n
  exact ⟨_,(w.reverse Or.symm).append t⟩

#print axioms pattern
#print axioms inserted_two
#print axioms down_write
#print axioms exchange
#print axioms exact
#print axioms clean
end Exchange.Splice
