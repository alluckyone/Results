import Rename
import Addresses

namespace Exchange
variable {V W : Type}

namespace Table

structure Promises (G : Table V) [DecidableEq V] (k : Nat) (X Y U : State V) : Prop where
  simple : G.well
  bipartite : ∃ c : V → Bool, ∀ p ∈ G.es, c p.1 ≠ c p.2
  cubic : ∀ v ∈ G.vs, (G.star v).length = 3
  tour : G.two U ∧ ∀ u ∈ G.vs, ∀ v ∈ G.vs, Reach (· ∈ G.vs) (adj U) u v
  first : Minimum (fun m => G.allowed m X) k
  last : Minimum (fun m => G.allowed m Y) k
  cycles : CyclePair G.two G.move X Y (24*((k+1)/2)-2)
  free : ∀ m, Within G.two G.move X Y m ↔ 2 ≤ m

variable [DecidableEq V] [DecidableEq W] {G : Table V} {k : Nat} {X Y U : State V}

theorem Promises.rename (h : G.Promises k X Y U) (f : V → W) (inj : ∀ a b, f a = f b → a = b) :
    (G.rename f).Promises k (image f X) (image f Y) (image f U) := by
  have old : Realizes G.two G.move (G.rename f).two (G.rename f).move (image f) :=
    ⟨G.two_rename f inj,(G.rename_model f inj h.simple k).inj,fun _ a => G.preimage f a.1,
      G.move_rename f inj⟩
  have least {E} (t : Minimum (fun m => G.allowed m E) k) :
      Minimum (fun m => (G.rename f).allowed m (image f E)) k :=
    ⟨((G.rename_model f inj h.simple k).legal E).mpr t.1,
      fun m a => t.2 m (((G.rename_model f inj h.simple m).legal E).mp a)⟩
  refine ⟨G.well_rename f inj h.simple,?_,?_,⟨(old.legal U).mpr h.tour.1,?_⟩,
    least h.first,least h.last,G.cycles_rename f inj h.cycles,fun m => old.budget.trans (h.free m)⟩
  · classical
    obtain ⟨c,b⟩ := h.bipartite
    let col (v : W) := decide (∃ u, f u = v ∧ c u = true)
    have hit (a) : col (f a) = c a := by
      unfold col
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      exact ⟨fun ⟨u,e,t⟩ => inj _ _ e ▸ t,fun t => ⟨a,rfl,t⟩⟩
    refine ⟨col,fun p m => ?_⟩
    obtain ⟨q,r,rfl⟩ := List.mem_map.mp m
    rw [Prod.map_fst,Prod.map_snd,hit,hit]; exact b q r
  · intro v a
    obtain ⟨u,r,rfl⟩ := List.mem_map.mp a
    rw [G.star_rename f inj,List.length_map]; exact h.cubic u r
  · intro a m b n
    obtain ⟨u,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,t,rfl⟩ := List.mem_map.mp n
    exact (G.image_path f inj U u v).mpr (h.tour.2 u r v t)

#print axioms Promises.rename
end Table

/-- Ordinary finite input records. The supplied tour is not needed
by the decision algorithm. -/
structure Instance (V : Type) where
  graph : Table V
  start : Table.Mask V
  goal : Table.Mask V
  tour : Table.Mask V

namespace Instance
open Table
variable (I : Instance V)

def records := I.graph.input I.start I.goal + I.tour.length
def rename (f : V → W) : Instance W :=
  ⟨I.graph.rename f,I.start.map (Prod.map f f),I.goal.map (Prod.map f f),I.tour.map (Prod.map f f)⟩

theorem rename_records (f : V → W) : (I.rename f).records = I.records := by
  simp only [records,rename,input,Table.rename,List.length_map]

variable [DecidableEq V] [DecidableEq W] (k : Nat)

def valid := I.graph.Promises k (mark I.start) (mark I.goal) (mark I.tour)
def yes := Reach (I.graph.allowed k) I.graph.move (mark I.start) (mark I.goal)
def solve := I.graph.indexed I.start I.goal k (storage (I.graph.input I.start I.goal))

theorem rename_valid (ok : I.valid k) (f : V → W) (inj : ∀ a b, f a = f b → a = b) :
    (I.rename f).valid k := by
  simp only [valid,rename,image_mask]
  exact Promises.rename ok f inj

theorem rename_yes (ok : I.graph.well) (f : V → W) (inj : ∀ a b, f a = f b → a = b) :
    (I.rename f).yes k ↔ I.yes k := by
  simp only [yes,rename,image_mask]
  exact exists_congr fun _ => (I.graph.rename_model f inj ok k).walk

theorem membership (ok : I.graph.well) : ∃ b, I.solve k = some b ∧ (b = true ↔ I.yes k) :=
  (I.graph.bounded_search I.start I.goal k ok).2

#print axioms rename_valid
#print axioms rename_yes
#print axioms membership
end Instance
end Exchange
