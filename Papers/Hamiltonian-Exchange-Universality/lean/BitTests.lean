import BitLists
import BitPacket

namespace Exchange.FixedCeiling.BitMachine
open Table

theorem codec_inj {α : Type} (a : Codec α) : Faithful a.bits := by
  intro x y eq
  have h := a.hit x []
  rw [eq,a.hit] at h
  exact (Prod.mk.inj (Option.some.inj h.symm)).1

theorem vertex_inj : Faithful vertex := codec_inj Codec.vertex

theorem edge_inj : Faithful edge := by
  intro p q h
  have a := pack_inj h
  exact Prod.ext (vertex_inj a.1) (vertex_inj a.2)

abbrev Mask := Table.Mask Label
abbrev E := Label × Label
abbrev Graph := Table Label

def regular (G : Graph) : Bool :=
  decide G.vs.Nodup && decide G.es.Nodup && G.es.all fun p =>
    mark G.vs p.1 && mark G.vs p.2 && !decide (p.1 = p.2) && !mark G.es p.swap

theorem regular_iff (G : Graph) : regular G = true ↔ G.well := by
  simp [regular,well,mark,List.all_eq_true,and_assoc]

namespace Time
variable {I : Type} {e : I → Word} {G : I → Graph} {v w : I → Label} {a : I → E}
  {x y : I → Mask} {c r : I → List Label}

theorem nodes (h : Time e (fun i => table (G i))) :
    Time e (fun i => rows vertex (G i).vs) := h.fst
theorem edges (h : Time e (fun i => table (G i))) :
    Time e (fun i => rows edge (G i).es) := h.snd

theorem eqv (h : Time e (fun i => vertex (v i))) (g : Time e (fun i => vertex (w i))) :
    Time e (fun i => truth (decide (v i = w i))) :=
  (h.equal g).eq (fun i => by
    have a : vertex (v i) = vertex (w i) ↔ v i = w i := ⟨vertex_inj,congrArg _⟩
    simp [a])

theorem onV (h : Time e (fun i => rows vertex (c i))) (g : Time e (fun i => vertex (v i))) :
    Time e (fun i => truth (mark (c i) (v i))) :=
  member (A := fun _ => Label) (c := fun _ => vertex) (fun _ => vertex_inj) h g

theorem onE (h : Time e (fun i => rows edge (x i))) (g : Time e (fun i => edge (a i))) :
    Time e (fun i => truth (mark (x i) (a i))) :=
  member (A := fun _ => E) (c := fun _ => edge) (fun _ => edge_inj) h g

theorem subV (h : Time e (fun i => rows vertex (r i))) (g : Time e (fun i => rows vertex (c i))) :
    Time e (fun i => truth (subset (r i) (c i))) :=
  h.all (fun i => mark (c i)) ((g.lift (fun _ => vertex)).onV (arg ..))

theorem subE (h : Time e (fun i => rows edge (x i))) (g : Time e (fun i => rows edge (y i))) :
    Time e (fun i => truth (subset (x i) (y i))) :=
  h.all (fun i => mark (y i)) ((g.lift (fun _ => edge)).onE (arg ..))

theorem regular (h : Time e (fun i => table (G i))) :
    Time e (fun i => truth (BitMachine.regular (G i))) := by
  have a := h.nodes.nodup (fun _ => vertex_inj)
  have b := h.edges.nodup (fun _ => edge_inj)
  have p := arg e (A := fun _ => E) (fun _ => edge)
  have vs := h.nodes.lift (fun _ => edge)
  have es := h.edges.lift (fun _ => edge)
  have sw : Time (args e (A := fun _ => E) (fun _ => edge)) (fun r => edge r.2.swap) :=
    p.snd.pair p.fst
  have rev := es.onE sw
  exact (a.and b).and (h.edges.all _ ((((vs.onV p.fst).and (vs.onV p.snd)).and
    (p.fst.eqv p.snd).not).and rev.not))

theorem star (h : Time e (fun i => table (G i))) (u : Time e (fun i => vertex (v i))) :
    Time e (fun i => rows edge ((G i).star (v i))) := by
  have a := u.lift (fun _ => edge)
  have p := arg e (A := fun _ => E) (fun _ => edge)
  refine h.edges.filter (fun i p => decide (v i = p.1 ∨ v i = p.2)) ?_
  exact ((a.eqv p.fst).or (a.eqv p.snd)).eq (fun _ => by simp)

theorem degree (h : Time e (fun i => table (G i))) (m : Time e (fun i => rows edge (x i))) :
    Time e (fun i => truth ((G i).degree (x i))) := by
  refine (m.subE h.edges).and (h.nodes.all (fun i v =>
    ((G i).star v).countP (mark (x i)) == 2) ?_)
  have t := (h.lift (fun _ => vertex)).star (arg ..)
  have r := (m.lift (fun _ => vertex)).lift (fun _ => edge)
  have n := t.count (fun j => mark (x j.1)) (r.onE (arg ..))
  exact (n.num_eq (.const _ (num 2))).eq (fun _ => by
    apply congrArg truth; rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq])

theorem delta (p : Time e (fun i => edge (a i)))
    (l : Time e (fun i => rows edge (x i))) (r : Time e (fun i => rows edge (y i))) :
    Time e (fun i => truth (changed (x i) (y i) (a i))) :=
  gate (· != ·) (l.onE p) (r.onE p)

theorem balanced (h : Time e (fun i => table (G i))) (u : Time e (fun i => vertex (v i)))
    (l : Time e (fun i => rows edge (x i))) (r : Time e (fun i => rows edge (y i))) :
    Time e (fun i => truth ((G i).balanced (x i) (y i) (v i))) := by
  have s := h.star u
  have a := (l.lift (fun _ => edge)).onE (arg ..)
  have b := (r.lift (fun _ => edge)).onE (arg ..)
  have lost := s.count (fun i p => mark (x i) p && !mark (y i) p) (a.and b.not)
  have gained := s.count (fun i p => mark (y i) p && !mark (x i) p) (b.and a.not)
  have cmp := (lost.num_eq gained).and (lost.le (.const _ (num 1)))
  apply cmp.eq
  intro i
  apply congrArg truth
  rw [Bool.eq_iff_iff]
  simp [Table.balanced]

theorem move (h : Time e (fun i => table (G i)))
    (l : Time e (fun i => rows edge (x i))) (r : Time e (fun i => rows edge (y i))) :
    Time e (fun i => truth ((G i).localMove (x i) (y i))) :=
  (h.edges.any (fun i => changed (x i) (y i))
    (delta (arg ..) (l.lift (fun _ => edge)) (r.lift (fun _ => edge)))).and
    (h.nodes.all (fun i => (G i).balanced (x i) (y i))
      ((h.lift (fun _ => vertex)).balanced (arg ..) (l.lift _) (r.lift _)))

theorem closed {X : I → E → Bool} (h : Time e (fun i => table (G i)))
    (t : Time e (fun i => rows vertex (c i)))
    (p : Time (args (A := fun _ => E) e (fun _ => edge)) (fun j => truth (X j.1 j.2))) :
    Time e (fun i => truth ((G i).closed (X i) (c i))) := by
  have a := t.lift (fun _ => edge)
  have b := arg e (A := fun _ => E) (fun _ => edge)
  exact h.edges.all (fun i z => !X i z || (mark (c i) z.1 == mark (c i) z.2))
    (p.not.or (gate (· == ·) (a.onV b.fst) (a.onV b.snd)))

theorem wall (h : Time e (fun i => table (G i))) (l : Time e (fun i => rows edge (x i)))
    (u : Time e (fun i => rows vertex (r i))) (t : Time e (fun i => rows vertex (c i))) :
    Time e (fun i => truth ((G i).wall (x i) (r i) (c i))) :=
  ((h.closed (X := fun i => mark (x i)) t ((l.lift _).onE (arg ..))).and (u.subV t)).not.or
    (h.nodes.subV t)

theorem uncut (h : Time e (fun i => table (G i)))
    (l : Time e (fun i => rows edge (x i))) (r : Time e (fun i => rows edge (y i)))
    (t : Time e (fun i => rows vertex (c i))) :
    Time e (fun i => truth ((G i).uncut (x i) (y i) (c i))) := by
  have a := arg e (A := fun _ => E) (fun _ => edge)
  have test := a.delta (l.lift _) (r.lift _)
  have cl := h.closed (X := fun i => changed (x i) (y i)) t test
  have b := arg (args (A := fun _ => E) e (fun _ => edge)) (A := fun _ => E) (fun _ => edge)
  have d := b.delta ((l.lift _).lift _) ((r.lift _).lift _)
  have cut := (t.lift (fun _ => edge)).lift (fun _ => edge)
  have cond := gate (· == ·) (cut.onV (a.fst.lift _)) (cut.onV b.fst)
  have inside := (h.edges.lift (fun _ => edge)).all (fun j v => !changed (x j.1) (y j.1) v ||
    (mark (c j.1) j.2.1 == mark (c j.1) v.1)) (d.not.or cond)
  exact cl.not.or (h.edges.all _ (test.not.or inside))

#print axioms regular
#print axioms degree
#print axioms move
#print axioms wall
#print axioms uncut
end Time
end Exchange.FixedCeiling.BitMachine
