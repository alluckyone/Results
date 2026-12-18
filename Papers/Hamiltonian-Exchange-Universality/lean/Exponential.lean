import EdgeSets
import Size
import LadderCNF
import Detours

namespace Exchange.Ladder
open Network Selector

private theorem var_size (n) : Size (VarsAt n) (4*(n+1)+2) := by
  have a (h) : Size (Vars h) (4*h) := by
    induction h with
    | zero => exact ⟨[],List.nodup_nil,(fun i => nomatch i),rfl⟩
    | succ h ih =>
      rw [show 4*(h+1) = 4*h+2+2 by omega]
      exact (ih.sum Size.bool).sum Size.bool
  exact (a _).sum Size.bool

variable {n : Nat} (G : Network (VarsAt n))
abbrev Paths := G.Slot 1 → Fin 4

def lift (z : State n × Paths G) : G.Factor 1 := G.embed 1 (assignment n z.1,z.2)

variable (e : G.formula = cnf n)
include e

theorem orders : G.graphOrder 1 (592*(n+1)-112) ∧ G.graphOrder 0 (296*(n+1)-56) := by
  have size := G.graph_order (var_size n)
  rw [e,occurrences] at size
  constructor
  · have large : G.graphOrder 1 (8*(6*(13*n+11)-(4*(n+1)+2))) := size 1
    rwa [show 592*(n+1)-112 = 8*(6*(13*n+11)-(4*(n+1)+2)) by omega]
  · have small : G.graphOrder 0 (4*(6*(13*n+11)-(4*(n+1)+2))) := size 0
    rwa [show 296*(n+1)-56 = 4*(6*(13*n+11)-(4*(n+1)+2)) by omega]

/-- The rank isomorphism on the whole Boolean solution path times
the block coordinates, now with *all* tour factors on the other side. -/
theorem tour_graph :
    Realizes (fun z => (path (n+1)).ok z.1) (Cart (path (n+1)).edge One)
      (G.allowed 1 1) Factor.move (lift G) := by
  have A := G.cubic (s := 1) (k := 1) (by decide) (by decide)
  constructor
  · intro z
    rw [lift,A.legal,e,model]
    exact (Nat.le_zero).trans (evaluate n z.1)
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    have u := A.inj (assignment n x,a) (assignment n y,b) h
    exact Prod.ext ((injective n x y).mp (Prod.mk.inj u).1) (Prod.mk.inj u).2
  · intro F h
    obtain ⟨⟨a,b⟩,rfl⟩ := A.onto F h
    obtain ⟨x,rfl⟩ := onto n a
    exact ⟨(x,b),rfl⟩
  · intro u v
    rw [lift,lift,A.edge,moves]
    simp only [Cart,change_bit,injective]

theorem subcubic_path (b : G.Slot 0 → Fin 4) :
    Realizes (path (n+1)).ok (path (n+1)).edge (G.permitted 1) G.alternating
      ((Factor.edges ∘ G.fixed 0 b) ∘ assignment n) := by
  refine Realizes.trans ?_ (G.subcubic_sets (k := 1) (by decide) b)
  constructor
  · intro x; rw [e,model]; exact Nat.le_zero.trans (evaluate n x)
  · exact fun x y => (injective n x y).mp
  · exact fun a _ => onto n a
  · intro x y; rw [moves]; exact change_bit n x y

def endFactor (b : Paths G) (s : Switch) := lift G ((zeros (n+1),s),b)

theorem long (b : Paths G) (m : Nat) :
    Within (G.allowed 1 1) Factor.move (endFactor G b off) (endFactor G b on) m ↔
      8*2^(n+1)-6 ≤ m := by
  rw [endFactor,endFactor,(tour_graph G e).budget,model,moves]
  exact distance One b n m

def visits (b : Paths G) (i j : Nat) (F : G.Factor 1) :=
  Walk (G.allowed 1 1) Factor.move (endFactor G b off) F i ∧
  Walk (G.allowed 1 1) Factor.move F (endFactor G b on) j

/-- Every geodesic has the same physical factor at each time. -/
theorem unique (b : Paths G) (i j : Nat) (total : i+j = 8*2^(n+1)-6)
    (F H : G.Factor 1) (u : visits G b i j F) (v : visits G b i j H) : F = H := by
  have A := tour_graph G e
  have identify (Z : G.Factor 1) (a : visits G b i j Z) :
      ∃ x, (path (n+1)).ok x ∧ (path (n+1)).rank x = i ∧ lift G (x,b) = Z := by
    obtain ⟨⟨x,c⟩,rfl⟩ := A.onto Z a.1.finish
    unfold visits endFactor at a
    rw [A.walk,A.walk,← (endpoints _).1,← (endpoints _).2] at a
    have key := (path (n+1)).rigid a.1 a.2 (by rw [length]; exact total)
    exact ⟨x,a.1.finish,key.1,congrArg (lift G) (Prod.ext rfl key.2.symm)⟩
  obtain ⟨x,hx,rx,rfl⟩ := identify _ u
  obtain ⟨y,hy,ry,rfl⟩ := identify _ v
  rw [(path (n+1)).inj x y hx hy (rx.trans ry.symm)]

def atTime (b : Paths G) (i j : Nat) (E : G.Pair 1 → Bool) :=
  Walk (G.permitted 1) G.alternating (endFactor G b off).edges E i ∧
  Walk (G.permitted 1) G.alternating E (endFactor G b on).edges j

theorem unique_sets (b : Paths G) (i j : Nat) (total : i+j = 8*2^(n+1)-6)
    (E H : G.Pair 1 → Bool) (u : atTime G b i j E) (v : atTime G b i j H) : E = H := by
  have A := G.edge_sets 1 1
  obtain ⟨F,rfl⟩ := A.onto _ u.1.finish
  obtain ⟨T,rfl⟩ := A.onto _ v.1.finish
  exact congrArg Factor.edges (unique G e b i j total F T
    ⟨A.walk.mp u.1,A.walk.mp u.2⟩ ⟨A.walk.mp v.1,A.walk.mp v.2⟩)

theorem ends (b : Paths G) :
    (endFactor G b off).count = 1 ∧ (endFactor G b on).count = 1 ∧
    (endFactor G b forbidden).count = 3 := by
  have a := (path (n+1)).first.1
  have c := (path (n+1)).last.1
  rw [(endpoints _).1,model,← evaluate] at a
  rw [(endpoints _).2,model,← evaluate] at c
  simp [endFactor,lift,active_count,e,a,c,intermediate]

/-- Also covers the unrestricted case. The lower bound makes no
assumption about the form of possible intermediate factors. -/
theorem short (b : Paths G) (A : G.Factor 1 → Prop) (allow : ∀ F, F.count ≤ 3 → A F) (m : Nat) :
    Within A Factor.move (endFactor G b off) (endFactor G b on) m ↔ 2 ≤ m := by
  have step (p q : Switch) :
      (endFactor G b p).move (endFactor G b q) ↔ Cart (bit (n+1)) Flip
        (zeros (n+1),p) (zeros (n+1),q) :=
    (G.fixed_move 1 b _ _).trans (change_bit _ _ _)
  constructor
  · rintro ⟨l,w,h⟩
    cases l with
    | zero =>
      have eq := (G.faithful 1 (assignment n (zeros (n+1),off),b)
        (assignment n (zeros (n+1),on),b)).mp w.zero
      have same := (injective _ _ _).mp eq.1
      simp [on,off] at same
    | succ l =>
      cases l with
      | zero =>
        have a := (step off on).mp w.one
        simp [Cart,Flip,off,on] at a
      | succ => omega
  · intro h
    obtain ⟨a,c,d⟩ := ends G e b
    exact ⟨2,.cons (y := endFactor G b forbidden) (allow _ (by omega))
      ((step _ _).mpr (.inr ⟨rfl,by simp [Flip,Cart,off,forbidden]⟩))
      (.single (allow _ (by omega))
        ((step _ _).mpr (.inr ⟨rfl,by simp [Flip,Cart,forbidden,on]⟩)) (allow _ (by omega))),h⟩

omit e G in
theorem family (h : Nat) :
    ∃ G : Network (VarsAt h), G.formula = cnf h ∧ G.graphOrder 1 (592*(h+1)-112) ∧
      ∀ (b : Paths G) (m : Nat),
        let F := (endFactor G b off).edges
        let T := (endFactor G b on).edges
        (Within (G.permitted 1) G.alternating F T m ↔ 8*2^(h+1)-6 ≤ m) ∧
        (Within (G.permitted 3) G.alternating F T m ↔ 2 ≤ m) ∧
        (Within G.twoFactor G.alternating F T m ↔ 2 ≤ m) := by
  obtain ⟨G,a⟩ := construct h
  exact ⟨G,a,(orders G a).1,fun b m => ⟨(G.edge_sets 1 1).budget.trans (long G a b m),
    (G.edge_sets 1 3).budget.trans (short G a b _ (fun _ => id) m),
    (G.all_sets 1).budget.trans (short G a b _ (fun _ _ => trivial) m)⟩⟩

#print axioms orders
#print axioms tour_graph
#print axioms subcubic_path
#print axioms unique
#print axioms unique_sets
#print axioms ends
#print axioms family
end Exchange.Ladder
