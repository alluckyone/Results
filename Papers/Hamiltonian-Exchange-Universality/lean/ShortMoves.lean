import HostLayout

namespace Exchange.FixedCeiling
open scoped Splice
variable {n q k : Nat} {H : WordCNF.Digraph q} {t : WordCNF.Word n q}

namespace Layout
variable (A : Host n q k)

/-- No restriction on how either factor traverses any block. All
edges that could change owner are selected in both factors. -/
theorem fixed_owner {X Y : A.Set} (a : A.permitted k X) (b : A.permitted k Y)
    (p : A.Pair) (change : delta X Y p.1 p.2) : owner A p.1 = owner A p.2 := by
  have host : A.host p := (delta_edge change).elim (a.1.1 p) (b.1.1 p)
  rcases host with ⟨p,r,ne,rfl⟩|⟨j,rfl⟩|⟨i,r,_,rfl⟩
  · rcases r with ⟨i,w,c,rfl⟩|⟨w,j,rfl⟩|⟨z,f,_,rfl⟩
    · rfl
    · have cord {E} (ok : A.permitted k E) : E (A.outer (A.net.connector w j)) = true := by
        have live := A.compulsory_cord (Nat.le_refl k) ok w j
        rwa [Splice.down,if_neg ne] at live
      exact False.elim (change (iff_of_true (cord a) (cord b)))
    · rfl
  · exact False.elim (change (iff_of_true (A.compulsory (Nat.le_refl k) a j)
      (A.compulsory (Nat.le_refl k) b j)))
  · rfl

theorem short (hk : 1 ≤ k) (e : A.net.formula = WordCNF.repeated k H t) :
    A.graph.out.ShortMoves k (3 * width q k) := by
  apply A.graph.out.short_of_stripes (grade A) (A.graph_well hk) (stripe_size A hk e)
    (fun v m => Nat.le_of_eq (A.graph_cubic hk v m))
  rw [A.graph_allowed hk]
  intro X Y a b u v h
  exact congrArg WordCNF.column (fixed_owner A a b (u,v) h)

#print axioms fixed_owner
#print axioms short
end Layout

theorem Source.short_moves (z : Source H) (hk : 1 ≤ k) :
    (z.reduce hk).out.graph.ShortMoves k (3 * Layout.width q k) := by
  let a := setup hk H z.target.get z.last
  let G := a.val.out
  exact G.graph.out.short_rename (G.graph_well hk) (label G) (label_inj G)
    (Layout.short G hk a.property.1)

#print axioms Source.short_moves
end Exchange.FixedCeiling
