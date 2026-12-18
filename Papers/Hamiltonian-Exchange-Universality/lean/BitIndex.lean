import BitFormula

namespace Exchange.FixedCeiling.BitMachine
open WordCNF
open scoped Splice

variable {m : Nat} {w : Fin (m+1) → Nat}

def position (o : Occ m w) := pack (symbol o.1) (symbol o.2)
def visit (p : Occ m w × Bool) := pack (position p.1) (truth p.2)

theorem visit_inj : Faithful (visit (w := w)) := by
  rintro ⟨⟨j,a⟩,b⟩ ⟨⟨l,c⟩,d⟩ h
  obtain ⟨e,f⟩ := pack_inj h
  obtain ⟨g,t⟩ := pack_inj e
  obtain rfl : j = l := Fin.ext (numbers.mp g)
  obtain rfl : a = c := Fin.ext (numbers.mp t)
  have : b = d := by cases b <;> cases d <;> simp_all [truth]
  rw [this]

variable {q : Nat} {I : Type} {n : I → Nat} {e : I → BitMachine.Word}
  {G : ∀ i, Network (Var (n i) q)}

/-- The only unbounded data needed for routing and option selection
are in the signed formula. The order invariant is proved at setup. -/
structure Ready (e : I → BitMachine.Word) (G : ∀ i, Network (Var (n i) q)) : Prop where
  sheet : Time e (fun i => matrixBits (G i).formula)
  order : ∀ i, (G i).Ordered

namespace Ready
variable (h : Ready e G) {j : ∀ i, (G i).Row} {o : ∀ i, (G i).Pos}
  {p : ∀ i, (G i).Pos × Bool} {x : ∀ i, Var (n i) q} {b : ∀ i, Box (G i).size}
include h

theorem pull {J : Type} (f : J → I) : Ready (fun j => e (f j)) (fun j => G (f j)) :=
  ⟨h.sheet.pull f,fun j => h.order (f j)⟩

theorem lift {A : I → Type} (c : ∀ i, A i → BitMachine.Word) :
    Ready (args e c) (fun r => G r.1) := ⟨h.sheet.lift c,fun r => h.order r.1⟩

theorem height : Time e (fun i => num ((G i).m+1)) := h.sheet.countIndices

theorem clause (a : Time e (fun i => num (j i).val)) :
    Time e (fun i => rows literal ((G i).clause (j i))) :=
  h.sheet.atIndex a

theorem width (a : Time e (fun i => num (j i).val)) :
    Time e (fun i => num ((G i).width (j i)+1)) := (h.clause a).countIndices

theorem lit (a : Time e (fun i => position (o i))) :
    Time e (fun i => literal ((G i).lit (o i))) :=
  (h.clause (j := fun i => (o i).1) a.fst).atIndex (j := fun i => (o i).2) a.snd

theorem passes : Time e (fun i => rows visit (Network.passes (G i).m (G i).width).out) := by
  let c := fun i => symbol (n := (G i).m+1)
  let J := (i : I) × (G i).Row
  let r := fun j : J => symbol (n := (G j.1).width j.2+1)
  let ps := fun i => (indices ((G i).m+1)).flatMap fun j =>
    (indices ((G i).width j+1)).map (fun a => (⟨j,a⟩ : (G i).Pos))
  let u := fun i => position (w := (G i).width)
  let v := fun i => visit (w := (G i).width)
  have scan : Time e (fun i => rows (u i) (ps i)) := by
    refine Time.gather c u _ _ h.height.indices ?_
    have length := (h.lift c).width (j := fun z : J => z.2) (Time.arg e c)
    refine Time.mapping r (fun z : J => u z.1) _ _ length.indices ?_
    exact ((Time.arg e c).lift r).pair (Time.arg _ r)
  have part (b : Bool) := Time.mapping u v ps (fun _ o => (o,b)) scan
    ((Time.arg e u).pair (.const _ (truth b)))
  apply ((part false).append (part true)).eq
  intro i
  simp only [Network.passes,Work.join,Work.paint,Work.gather_out,Work.emit,ps,v]

theorem bucket (a : Time e (fun i => ident (x i))) :
    Time e (fun i => rows visit ((G i).bucket (x i))) := by
  let J := (i : I) × (G i).Pos × Bool
  let c := fun i => visit (w := (G i).width)
  have u := (h.lift c).lit (o := fun r : J => r.2.1) (Time.arg e c).fst
  exact h.passes.filter (fun i p => decide (((G i).lit p.1).1 = x i))
    (Time.is (I := J) (c := fun r => ident (m := n r.1) (q := q))
      (x := fun r => ((G r.1).lit r.2.1).1) (y := fun r => x r.1)
      (fun _ => ident_inj) u.fst (a.lift c))

private theorem locations (a : Time e (fun i => ident (x i))) :
    Time e (fun i => rows visit ((indices ((G i).size (x i)+1)).map
      fun j => (G i).loc ⟨x i,j⟩)) :=
  (h.bucket a).eq (fun i => by rw [h.order i])

theorem size (a : Time e (fun i => ident (x i))) :
    Time e (fun i => num ((G i).size (x i))) := (h.locations a).countIndices.pred

theorem loc (a : Time e (fun i => ident (b i).1)) (t : Time e (fun i => num (b i).2.val)) :
    Time e (fun i => visit ((G i).loc (b i))) :=
  (h.locations (x := fun i => (b i).1) a).atIndex (j := fun i => (b i).2) t

theorem sign (a : Time e (fun i => ident (b i).1)) (t : Time e (fun i => num (b i).2.val)) :
    Time e (fun i => truth ((G i).sign (b i).1 (b i).2)) := by
  have u := h.lit (o := fun i => ((G i).loc (b i)).1) (h.loc (b := b) a t).fst
  apply u.snd.eq
  intro i
  have f := (G i).literal ((G i).loc (b i)).1 ((G i).loc (b i)).2
  rw [Prod.eta,(G i).place] at f
  exact congrArg (fun z => truth z.2) f.symm

theorem name (a : Time e (fun i => visit (p i))) :
    Time e (fun i => ident ((G i).box (p i)).1) := by
  apply (h.lit (o := fun i => (p i).1) a.fst).fst.eq
  intro i
  rw [← (G i).literal _ (p i).2,Prod.eta]
  rfl

omit h in
private theorem inverse {n : Nat} (F : Network (Var n q)) (ord : F.Ordered) (p : F.Pos × Bool) :
    (F.bucket (F.box p).1).findIdx (fun a => decide (a = p)) = (F.box p).2.val := by
  rw [← ord]
  have b : (F.box p).2.val < ((indices (F.size (F.box p).1+1)).map
      (fun j => F.loc ⟨(F.box p).1,j⟩)).length := by simp [indices]
  rw [List.findIdx_eq b]
  constructor
  · simp only [indices,List.getElem_map,List.getElem_ofFn,decide_eq_true_eq]
    exact F.locate p
  · intro j lt
    simp only [indices,List.getElem_map,List.getElem_ofFn,decide_eq_false_iff_not]
    intro eq
    have u := congrArg F.box eq
    rw [F.place] at u
    have t := congrArg (fun b : Box F.size => b.2.val) u
    exact Nat.ne_of_lt lt t

theorem rank (a : Time e (fun i => visit (p i))) :
    Time e (fun i => num ((G i).box (p i)).2.val) := by
  let J := (i : I) × (G i).Pos × Bool
  let c := fun i => visit (w := (G i).width)
  have b := h.bucket (h.name a)
  have t := b.find (fun i x => decide (x = p i))
    (Time.is (I := J) (c := fun r => c r.1) (x := fun r => r.2) (y := fun r => p r.1)
      (fun _ => visit_inj) (Time.arg e c) (a.lift c))
  exact t.eq (fun i => congrArg num (inverse _ (h.order i) (p i)))

#print axioms passes
#print axioms loc
#print axioms sign
#print axioms rank
end Ready
end Exchange.FixedCeiling.BitMachine
