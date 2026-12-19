import SeamTrace
import Wiring

namespace Exchange.Seam
variable {E : Type} {G : Graph E}

/-- For interpreting the count, not an input needed by the tree algorithm. -/
structure Census (G : Graph E) where
  tours : List (Mask E)
  distinct : tours.Nodup
  mem : ∀ x, x ∈ tours ↔ G.Tour [] x

namespace Census

theorem exists_of_regular (g : G.Regular) : Nonempty (Census G) := by
  classical
  have on_list (l : List E) : ∃ q : List (Mask E), ∀ x : Mask E, ∃ y ∈ q, ∀ i ∈ l, y i = x i := by
    induction l with
    | nil => exact ⟨[blank],fun _ => ⟨blank,.head _,by simp⟩⟩
    | cons e es ih =>
      obtain ⟨q,h⟩ := ih
      let set (b : Bool) (y : Mask E) (i : E) := if i = e then b else y i
      refine ⟨[true,false].flatMap fun b => q.map (set b),?_⟩
      intro x
      obtain ⟨y,m,u⟩ := h x
      refine ⟨set (x e) y,List.mem_flatMap.mpr ⟨x e,by cases x e <;> simp,List.mem_map_of_mem m⟩,?_⟩
      intro i t
      by_cases d : i = e
      · simp [set,d]
      · exact (if_neg d).trans (u _ ((List.mem_cons.mp t).resolve_left d))
  obtain ⟨q,h⟩ := on_list G.white.flatten
  have all : FiniteSites (Mask E) := by
    refine ⟨q,fun x => ?_⟩
    obtain ⟨y,m,t⟩ := h x
    exact (show y = x from funext fun i => t _ (g.1.2 _)) ▸ m
  obtain ⟨l,d,u⟩ := enumerate all
  exact ⟨⟨l.filter (fun x => decide (G.Tour [] x)),d.sublist List.filter_sublist,
    fun x => by simp [u x]⟩⟩

noncomputable section
open Classical
variable (Q : Census G) (t : Mask E)

def walks : Nat → Mask E → List (List (Mask E))
  | 0,x => if x = t then [[]] else []
  | k+1,x => Q.tours.flatMap fun y =>
      if G.move x y then (walks k y).map (y :: ·) else []

theorem membership {x} (s : G.Tour [] x) (k w) :
    w ∈ Q.walks t k x ↔ Script G x w t ∧ w.length = k := by
  induction k generalizing x w with
  | zero =>
    rw [walks]
    constructor
    · by_cases e : x = t
      · rw [if_pos e,List.mem_singleton]
        rintro rfl
        exact ⟨e ▸ Script.nil s,rfl⟩
      · simp [e]
    · rintro ⟨p,h⟩
      obtain rfl := List.length_eq_zero_iff.mp h
      cases p
      simp
  | succ k ih =>
    rw [walks,List.mem_flatMap]
    constructor
    · rintro ⟨y,h,m⟩
      by_cases d : G.move x y
      · rw [if_pos d] at m
        obtain ⟨u,h',rfl⟩ := List.mem_map.mp m
        obtain ⟨p,e⟩ := (ih ((Q.mem _).mp h) _).mp h'
        exact ⟨.cons s d p,by simp [e]⟩
      · simp [d] at m
    · rintro ⟨p,h⟩
      cases p with
      | nil => contradiction
      | @cons _ y _ u _ m q =>
        refine ⟨y,(Q.mem _).mpr q.start,?_⟩
        rw [if_pos m]
        exact List.mem_map_of_mem ((ih q.start _).mpr ⟨q,Nat.succ.inj h⟩)

theorem branches (f : Mask E → List (List (Mask E))) (h : ∀ y ∈ Q.tours, (f y).Nodup)
    (first : ∀ y w, w ∈ f y → ∃ l, w = y :: l) : (Q.tours.flatMap f).Nodup := by
  have d := Q.distinct
  generalize Q.tours = l at *
  induction l with
  | nil => simp
  | cons y ys tail =>
    obtain ⟨m,k⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons]
    obtain ⟨g,u⟩ := List.forall_mem_cons.mp h
    refine nodup_append g (tail u k) ?_
    intro w u v
    obtain ⟨z,p,q⟩ := List.mem_flatMap.mp v
    obtain ⟨_,rfl⟩ := first _ _ u
    obtain ⟨_,e⟩ := first _ _ q
    exact m ((List.cons.inj e).1.symm ▸ p)

theorem no_repetitions (k x) : (Q.walks t k x).Nodup := by
  induction k generalizing x with
  | zero => rw [walks]; split <;> simp
  | succ k ih =>
    rw [walks]
    apply Q.branches
    · intro y _
      split
      · exact nodup_map (f := (y :: ·)) (fun _ _ e => (List.cons.inj e).2) (ih y)
      · simp
    · intro y w m
      split at m
      · obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
        exact ⟨l,rfl⟩
      · contradiction

#print axioms exists_of_regular
#print axioms membership
#print axioms no_repetitions
end
end Census
end Exchange.Seam
