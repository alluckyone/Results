import GraphTests

namespace Exchange
variable {α : Type} {P : α → Prop} {R : α → α → Prop} {x y : α} {n : Nat}

private theorem distinct_walk (w : Walk P R x y n)
    (min : ∀ j, Walk P R x y j → n ≤ j) :
    ∃ xs : List α, xs.Nodup ∧ xs.length = n+1 ∧
      ∀ a ∈ xs, P a ∧ ∃ j, Walk P R a y j ∧ j ≤ n := by
  induction w with
  | @nil x h =>
    refine ⟨[x],by simp,rfl,fun a m => ?_⟩
    obtain rfl := List.mem_singleton.mp m
    exact ⟨h,0,.nil h,Nat.le_refl _⟩
  | @cons x z y n h r t ih =>
    obtain ⟨xs,d,l,sub⟩ := ih (fun j u => Nat.le_of_succ_le_succ (min _ (.cons h r u)))
    have fresh : x ∉ xs := by
      intro m
      obtain ⟨j,p,b⟩ := (sub _ m).2
      have := min _ p; omega
    refine ⟨x::xs,List.nodup_cons.mpr ⟨fresh,d⟩,by simp [l],?_⟩
    rw [List.forall_mem_cons]
    refine ⟨⟨h,_,.cons h r t,Nat.le_refl _⟩,fun a m => ?_⟩
    obtain ⟨v,j,p,b⟩ := sub a m
    exact ⟨v,j,p,by omega⟩

theorem finite_bound (xs : List α) (all : ∀ u, P u → u ∈ xs) (h : Reach P R x y) :
    Within P R x y xs.length := by
  obtain ⟨n,w⟩ := h
  obtain ⟨j,p,b⟩ := has_min (P := Walk P R x y) w
  obtain ⟨ys,d,l,s⟩ := distinct_walk p b
  have := lower_card d (fun a e => all _ (s a e).1)
  exact ⟨j,p,by omega⟩

theorem midpoint : Within P R x y (n+n) ↔
    ∃ z, Within P R x z n ∧ Within P R z y n := by
  constructor
  · rintro ⟨k,w,h⟩
    have split (i) (le : i ≤ k) : ∃ z, Walk P R x z i ∧ Walk P R z y (k-i) := by
      clear h
      induction w generalizing i with
      | nil a =>
        obtain rfl : i = 0 := by omega
        exact ⟨_,.nil a,.nil a⟩
      | cons a r t ih =>
        cases i with
        | zero => exact ⟨_,.nil a,.cons a r t⟩
        | succ i =>
          obtain ⟨z,p,q⟩ := ih i (by omega)
          exact ⟨z,.cons a r p,by simpa using q⟩
    obtain ⟨z,p,q⟩ := split (min k n) (Nat.min_le_left _ _)
    exact ⟨z,⟨_,p,by omega⟩,_,q,by omega⟩
  · rintro ⟨_,⟨_,p,a⟩,_,q,b⟩
    exact ⟨_,p.append q,Nat.add_le_add a b⟩

theorem one_step : Within P R x y 1 ↔ P x ∧ P y ∧ (x = y ∨ R x y) := by
  constructor
  · rintro ⟨k,w,h⟩
    refine ⟨w.start,w.finish,?_⟩
    cases w with
    | nil => exact .inl rfl
    | cons _ r t =>
      cases t
      · exact .inr r
      · omega
  · rintro ⟨a,b,rfl|e⟩
    · exact ⟨_,.nil a,by decide⟩
    · exact ⟨_,.single a e b,Nat.le_refl _⟩

#print axioms finite_bound
#print axioms midpoint
#print axioms one_step

namespace Table
variable {V : Type} [DecidableEq V] (G : Table V) (k : Nat)

/-- Used only for the cardinality proof. The interpreter never builds this list. -/
private def masks : List α → List (List α)
  | [] => [[]]
  | a::xs => let ys := masks xs; ys ++ ys.map (a :: ·)

private theorem size (xs : List α) : (masks xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [masks,ih,Nat.pow_succ,Nat.mul_two]

private theorem every {xs ys : List α} (h : xs.Sublist ys) : xs ∈ masks ys := by
  induction h with
  | slnil => simp [masks]
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons₂ _ _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

def query (x y : Mask V) (d : Nat) :=
  Within (G.allowed k) G.move (mark x) (mark y) (2^d)

theorem bound (x y : Mask V) :
    Reach (G.allowed k) G.move (mark x) (mark y) ↔ G.query k x y G.es.length := by
  refine ⟨fun h => ?_,fun ⟨n,p,_⟩ => ⟨n,p⟩⟩
  let xs := (masks G.es).map mark
  have full (X) (a : G.allowed k X) : X ∈ xs :=
    List.mem_map.mpr ⟨_,every List.filter_sublist,G.encode a.1.1⟩
  simpa only [query,xs,List.length_map,size] using finite_bound xs full h

theorem halve (x y : Mask V) (d : Nat) :
    G.query k x y (d+1) ↔
      ∃ z, z.Sublist G.es ∧ G.query k x z d ∧ G.query k z y d := by
  simp only [query,Nat.pow_succ,Nat.mul_two,midpoint]
  constructor
  · rintro ⟨Z,a,b⟩
    obtain ⟨j,p,r⟩ := a
    exact ⟨G.es.filter Z,List.filter_sublist,by rw [G.encode p.finish.1.1]; exact ⟨j,p,r⟩,
      by rwa [G.encode p.finish.1.1]⟩
  · rintro ⟨z,_,a,b⟩; exact ⟨_,a,b⟩

#print axioms bound
#print axioms halve
end Table
end Exchange
