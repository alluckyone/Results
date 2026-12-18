import EdgeWriter
import GraphTests

namespace Exchange
open Work

theorem Table.star_nodup {V : Type} [DecidableEq V] (G : Table V) (d : G.es.Nodup) (v : V) :
    (G.star v).Nodup := List.filter_sublist.nodup d

namespace Splice
variable {ι : Type} {s d r w : Nat} (A : Splice ι s d) [DecidableEq ι]

def endsOf {V : Type} [DecidableEq V] (es : List (V × V)) :=
  ((emit es).gather fun p => emit [p.1,p.2]).normalize

private theorem ends_length {V : Type} [DecidableEq V] (es : List (V × V)) :
    (endsOf es).out.length ≤ es.length*2 := by
  unfold endsOf normalize
  apply Nat.le_trans (normalized _).2.2.1
  rw [gather_out,List.length_flatMap]
  exact sum_bound es _ (fun _ => Nat.le_refl _)

/-- All vertices of a cubic host occur as edge endpoints. -/
def graph : Work (Table A.Node) :=
  let raw := A.rawHost
  let es := raw.normalize
  let vs := endsOf raw.out
  ⟨⟨vs.out,es.out⟩,es.time + vs.time + 1⟩

theorem graph_edges (p) : p ∈ A.graph.out.es ↔ A.host p := by
  simp only [graph,mem_normalize,raw_iff]

private theorem distinct_edges : A.graph.out.es.Nodup := by
  simp only [graph,nodup]

theorem graph_vertices (hs : 1 ≤ s) (v) : v ∈ A.graph.out.vs ↔ A.vertex v := by
  simp only [graph,endsOf,mem_normalize,gather_out,emit,List.mem_flatMap,raw_iff,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨p,h,rfl|rfl⟩
    · exact (A.host_vertices _ h).1
    · exact (A.host_vertices _ h).2
  · intro h
    have m := A.cubic hs v h
    obtain ⟨p,a⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega : 0 < (A.star v).length))
    exact ⟨p,(A.incidence v p).mp a⟩

theorem graph_well (hs : 1 ≤ s) : A.graph.out.well := by
  refine ⟨by simp only [graph,endsOf,nodup],A.distinct_edges,fun p h => ?_⟩
  have e := (A.graph_edges p).mp h
  rw [A.graph_vertices hs,A.graph_vertices hs,A.graph_edges]
  exact ⟨A.host_vertices _ e,A.simple e⟩

private theorem same_count {α : Type} {xs ys : List α} (d : xs.Nodup) (e : ys.Nodup)
    (h : ∀ p, p ∈ xs ↔ p ∈ ys) (f : α → Bool) : xs.countP f = ys.countP f := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  have eq (p) : p ∈ xs.filter f ↔ p ∈ ys.filter f := by simp only [List.mem_filter,h]
  exact Nat.le_antisymm (lower_card (List.filter_sublist.nodup d) (fun p => (eq p).mp))
    (lower_card (List.filter_sublist.nodup e) (fun p => (eq p).mpr))

theorem graph_count (v) (f : A.Set) :
    (A.graph.out.star v).countP f = (A.star v).countP f := by
  refine same_count (A.graph.out.star_nodup A.distinct_edges v) (A.distinct_star v) ?_ f
  intro p
  rw [Table.star,List.mem_filter,A.graph_edges,A.incidence,decide_eq_true_eq]

theorem graph_cubic (hs : 1 ≤ s) (v) (m : v ∈ A.graph.out.vs) :
    (A.graph.out.star v).length = 3 := by
  have l := A.graph_count v (fun _ => true)
  rw [List.countP_true] at l
  exact l.trans (A.cubic hs v ((A.graph_vertices hs v).mp m))

theorem graph_two (hs : 1 ≤ s) : A.graph.out.two = A.twoFactor := by
  funext E
  simp only [Table.two,Table.supports,graph_edges,graph_vertices _ hs,graph_count,twoFactor]

theorem graph_allowed (hs : 1 ≤ s) (k) : A.graph.out.allowed k = A.permitted k := by
  have h : (· ∈ A.graph.out.vs) = A.vertex := funext fun v => propext (A.graph_vertices hs v)
  funext E
  simp only [Table.allowed,graph_two _ hs,Table.covered,Table.fromRoots,h,graph_vertices _ hs]
  rfl

theorem graph_move (hs : 1 ≤ s) : A.graph.out.move = A.alternating := by
  have h : (· ∈ A.graph.out.vs) = A.vertex := funext fun v => propext (A.graph_vertices hs v)
  funext E F
  simp only [Table.move,alternating,h,graph_vertices _ hs,Network.trades,graph_count]

theorem graph_mark (x : Bits ι) (b) : Table.mark (A.maskList x b).out =
    A.write (x,fun _ => 0) b := by
  funext p
  rw [Bool.eq_iff_iff,Table.marked,A.mask_iff]

def graphCost (a : Nat) := uniqueCost a + uniqueCost (loopCost (a+1) 3) + 1

theorem graph_time (rows : A.net.m+1 ≤ r) (width : ∀ j, A.net.width j+1 ≤ w) :
    A.graph.time ≤ graphCost (rawCost s d r w) ∧
    A.graph.out.vs.length + A.graph.out.es.length ≤ 3*rawCost s d r w := by
  have h := A.raw_time rows width
  have vs := ((emitted A.rawHost.out).weaken (Nat.succ_le_succ h.2)).gather
    (f := fun p => emit [p.1,p.2]) (b := 3) (fun _ => emitted _)
  simp only [graph]
  refine ⟨Nat.succ_le_succ (Nat.add_le_add h.normalize.1 vs.normalize.1),?_⟩
  apply Nat.le_trans (Nat.add_le_add (ends_length A.rawHost.out) A.rawHost.normal_length)
  have := h.2
  omega

#print axioms graph_well
#print axioms graph_allowed
#print axioms graph_move
#print axioms graph_mark
#print axioms graph_time
end Splice
end Exchange
