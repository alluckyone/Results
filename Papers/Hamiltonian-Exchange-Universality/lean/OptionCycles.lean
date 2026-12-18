import Padding
import Size

namespace Exchange
open Options
variable {ι : Type} {s d : Nat}

namespace Network
variable (G : Network ι)

def scan : List G.Pos :=
  (indices (G.m+1)).flatMap fun j => (indices (G.width j+1)).map (Sigma.mk j)

theorem scan_positions (m : Nat) (w : Fin (m+1) → Nat) :
    let xs : List (Occ m w) :=
      (indices (m+1)).flatMap fun j => (indices (w j+1)).map (Sigma.mk j)
    xs.Nodup ∧ ∀ o, o ∈ xs := by
  constructor
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => distinct_map (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
      (distinct_indices _),(distinct_indices _).imp ?_⟩
    intro i j n p a q b eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact n (Sigma.mk.inj eq).1
  · rintro ⟨j,v⟩
    exact List.mem_flatMap.mpr ⟨j,listed _,List.mem_map.mpr ⟨v,listed _,rfl⟩⟩

theorem scanning : G.scan.Nodup ∧ (∀ o, o ∈ G.scan) ∧
    G.scan.map (fun o => (G.lit o).1) = G.formula.vars := by
  have e := scan_positions G.m G.width
  refine ⟨e.1,e.2,?_⟩
  simp only [scan,List.map_flatMap,List.map_map,CNF.vars,formula,List.flatMap_map,clause]
  rfl

/-- Repetitions are counted by occurrence, with two passes per literal.
No particular order of fusions at a variable is required. -/
theorem boxes_at [DecidableEq ι] (i : ι) : G.size i+1 = 2 * G.formula.vars.count i := by
  obtain ⟨nd,all,names⟩ := G.scanning
  let os := G.scan.filter fun o => (G.lit o).1 == i
  have length : G.formula.vars.count i = os.length := by
    rw [← names,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]; rfl
  let ps := os.map (·,false) ++ os.map (·,true)
  have unique : ps.Nodup := by
    have a : os.Nodup := List.filter_sublist.nodup nd
    apply List.pairwise_append.mpr
    refine ⟨distinct_map (fun _ _ e => (Prod.mk.inj e).1) a,
      distinct_map (fun _ _ e => (Prod.mk.inj e).1) a,?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp
  have mem (p : G.Pos × Bool) : p ∈ ps ↔ (G.box p).1 = i := by
    have e : (G.box p).1 = (G.lit p.1).1 := congrArg Prod.fst (G.literal p.1 p.2)
    rw [e]
    rcases p with ⟨o,(_|_)⟩ <;> simp [ps,os,all]
  let seq := (indices (G.size i+1)).map (Sigma.mk (β := fun j => Fin (G.size j+1)) i)
  have dist : seq.Nodup := distinct_map (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    (distinct_indices _)
  have same (x : Box G.size) : x ∈ seq ↔ x ∈ ps.map G.box := by
    constructor
    · intro m
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact List.mem_map.mpr ⟨G.loc ⟨i,j⟩,(mem _).mpr (by rw [G.place]),G.place _⟩
    · intro m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      have e := (mem p).mp h
      generalize G.box p = x at e ⊢
      rcases x with ⟨j,v⟩
      obtain rfl : j = i := e
      exact List.mem_map_of_mem (listed v)
  have image := distinct_map (f := G.box) (fun _ _ h => by
    simpa only [G.locate] using congrArg G.loc h) unique
  have eq := Nat.le_antisymm (lower_card dist fun x => (same x).mp)
    (lower_card image fun x => (same x).mpr)
  simp only [ps,seq,List.length_map,List.length_append,indices,List.length_ofFn] at eq
  omega

private theorem option_changed (x y : Bits ι) (b : G.Slot s → Fin 4) (i) (u) (c) :
    delta (G.embed s (x,b)).edges (G.embed s (y,b)).edges
      (G.optionEdge i u c).1 (G.optionEdge i u c).2 ↔ x i ≠ y i := by
  rw [delta,Network.Factor.mem_edges,Network.Factor.mem_edges]
  simp only [optionEdge,Factor.edge,Factor.selected,embed,beq_iff_eq]
  cases x i <;> cases y i <;> cases c <;> decide

theorem option_difference (x y : Bits ι) (b : G.Slot s → Fin 4) (p : G.Pair s) :
    delta (G.embed s (x,b)).edges (G.embed s (y,b)).edges p.1 p.2 ↔
      ∃ i u c, x i ≠ y i ∧ p = G.optionEdge i u c := by
  constructor
  · intro r
    have valid := (delta_edge r).elim ((G.embed s (x,b)).degree_two.1 p)
      ((G.embed s (y,b)).degree_two.1 p)
    rcases valid with ⟨i,u,c,rfl⟩|⟨w,j,rfl⟩|⟨z,e,_,rfl⟩
    · exact ⟨i,u,c,(G.option_changed x y b i u c).mp r,rfl⟩
    · exact (r (by simp only [Factor.mem_edges,Factor.cord_edge,embed])).elim
    · exact (r (by simp only [Factor.mem_edges,Factor.core_edge,embed])).elim
  · rintro ⟨i,u,c,h,rfl⟩
    exact (G.option_changed x y b i u c).mpr h

#print axioms scan_positions
#print axioms boxes_at
#print axioms option_difference
end Network

def DiffLength {V : Type} (E H : V × V → Bool) (l : Nat) :=
  ∃ xs : List (V × V), xs.Nodup ∧ xs.length = l ∧ ∀ p, p ∈ xs ↔ delta E H p.1 p.2

/-- The intermediate set witnesses alternation for each piece separately;
it need not meet the component ceiling. -/
def CyclePair {V : Type} (two : (V × V → Bool) → Prop)
    (move : (V × V → Bool) → (V × V → Bool) → Prop) (E H : V × V → Bool) (l : Nat) :=
  ∃ M, two M ∧ move E M ∧ move M H ∧ DiffLength E M l ∧ DiffLength M H l ∧
    (∀ u v, delta E H u v ↔ delta E M u v ∨ delta M H u v) ∧
    ∀ u v a b, delta E M u v → delta M H a b → u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b

namespace Splice
variable (A : Splice ι s d)

def band (i : ι) (p : Pin (A.net.size i) × Bool) : A.Pair :=
  A.outer (A.net.optionEdge i p.1 p.2)

private theorem band_inj (i) (x y) (h : A.band i x = A.band i y) : x = y := by
  rcases x with ⟨p,c⟩
  rcases y with ⟨q,b⟩
  have e := A.outer_inj h
  simp [Network.optionEdge,Network.input,Network.output] at e
  obtain ⟨rfl,g⟩ := e
  cases c <;> cases b <;> simp_all [distinct,Ne.symm (distinct (A.net.sign i) p)]

def lengthOf (E H : A.Set) (l : Nat) := DiffLength E H l

def tag : A.Node → Option ι
  | .inl (.inl v) => some v.1
  | _ => none

variable [DecidableEq ι]

/-- A single assignment change touches exactly the two disjoint perfect
matchings of its variable and no connector, block, or inserted edge. -/
theorem flip (x y : Bits ι) (b : A.net.Slot s → Fin 4) (i : ι)
    (change : x i ≠ y i) (rest : ∀ j, j ≠ i → x j = y j) (dirty : Bool) :
    let E := A.write (x,b) dirty
    let H := A.write (y,b) dirty
    A.lengthOf E H (12*A.net.formula.vars.count i-2) ∧
    ∀ u v, delta E H u v → A.tag u = some i ∧ A.tag v = some i := by
  intro E H
  have support (p : A.Pair) : delta E H p.1 p.2 ↔ ∃ a, A.band i a = p := by
    unfold E H
    rw [difference]
    rcases p with ⟨u|u,v|v⟩
    · change delta _ _ u v ↔ _
      rw [A.net.option_difference x y b (u,v)]
      constructor
      · rintro ⟨j,w,c,m,e⟩
        have eq : j = i := Classical.byContradiction fun n => m (rest j n)
        subst j
        exact ⟨(w,c),congrArg A.outer e.symm⟩
      · rintro ⟨⟨w,c⟩,e⟩
        exact ⟨i,w,c,change,A.outer_inj e.symm⟩
    all_goals simp [apart,band,outer]
  constructor
  · obtain ⟨xs,nd,all,l⟩ := (Network.pin_size (A.net.size i)).prod Size.bool
    refine ⟨xs.map (A.band i),distinct_map (A.band_inj i) nd,?_,?_⟩
    · rw [List.length_map,l]
      have := A.net.boxes_at i
      omega
    · intro p; simp only [List.mem_map,support,all,true_and]
  · intro u v m
    obtain ⟨a,h⟩ := (support (u,v)).mp m
    rw [← (Prod.mk.inj h).1,← (Prod.mk.inj h).2]
    exact ⟨rfl,rfl⟩

def twoCycles (E H : A.Set) (l : Nat) :=
  CyclePair A.twoFactor A.alternating E H l

theorem split {E M H : A.Set} {i j : ι} {l : Nat} (ne : i ≠ j) (m : A.twoFactor M)
    (a : A.alternating E M) (b : A.alternating M H)
    (p : A.lengthOf E M l ∧ ∀ u v, delta E M u v → A.tag u = some i ∧ A.tag v = some i)
    (q : A.lengthOf M H l ∧ ∀ u v, delta M H u v → A.tag u = some j ∧ A.tag v = some j) :
    A.twoCycles E H l := by
  have dis {u v} (x : A.tag u = some i) (y : A.tag v = some j) : u ≠ v :=
    fun e => ne (Option.some.inj (x.symm.trans ((congrArg A.tag e).trans y)))
  refine ⟨M,m,a,b,p.1,q.1,?_,?_⟩
  · intro u v
    have no (x : delta E M u v) (y : delta M H u v) :=
      dis (p.2 _ _ x).1 (q.2 _ _ y).1 rfl
    unfold delta at *
    cases e : E (u,v) <;> cases f : M (u,v) <;> cases g : H (u,v) <;> simp [e,f,g] at no ⊢
  · intro u v x y e f
    obtain ⟨r,t⟩ := p.2 u v e
    obtain ⟨w,z⟩ := q.2 x y f
    exact ⟨dis r w,dis r z,dis t w,dis t z⟩

theorem unrestricted {E H : A.Set} {l : Nat} (a : A.twoFactor E) (b : A.twoFactor H)
    (t : A.twoCycles E H l) (n : Nat) :
    Within A.twoFactor A.alternating E H n ↔ 2 ≤ n := by
  obtain ⟨M,m,r,s,_,_,parts,apart⟩ := t
  obtain ⟨u,v,x⟩ := r.1.1
  obtain ⟨a',b',y⟩ := s.1.1
  have left := (parts _ _).mpr (.inl x)
  have right := (parts _ _).mpr (.inr y)
  constructor
  · rintro ⟨k,w,le⟩
    cases k with
    | zero =>
      cases w
      exact (left Iff.rfl).elim
    | succ k =>
      cases k with
      | succ => omega
      | zero =>
        have step : A.alternating E H := by
          cases w with
          | cons _ h t => cases t; exact h
        have piece := (Network.piece_iff (P := A.vertex) (D := delta E H) (fun _ _ h =>
          A.host_vertices _ ((delta_edge h).elim (a.1 _) (b.1 _)))).mpr step.1
        let U := fun z => ∃ w, delta E M z w ∨ delta E M w z
        have out (z w) (e : delta M H z w) : ¬U z ∧ ¬U w := by
          constructor <;> rintro ⟨p,t|t⟩
          · exact (apart _ _ _ _ t e).1 rfl
          · exact (apart _ _ _ _ t e).2.2.1 rfl
          · exact (apart _ _ _ _ t e).2.1 rfl
          · exact (apart _ _ _ _ t e).2.2.2 rfl
        have mono (z w) (h : delta E H z w) : U z ↔ U w := by
          rcases (parts _ _).mp h with c|c
          · exact iff_of_true ⟨w,.inl c⟩ ⟨z,.inr c⟩
          · exact iff_of_false (out _ _ c).1 (out _ _ c).2
        exact ((out _ _ y).1 ((piece.2 U mono _ _ _ _ left right).mp ⟨v,.inl x⟩)).elim
  · exact fun h => ⟨2,.cons a r (.single m s b),h⟩

#print axioms flip
#print axioms split
#print axioms unrestricted
end Splice
end Exchange
