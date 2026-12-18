import Compile
import Instances
import Labels
import Tables

namespace Exchange.FixedCeiling
open WordCNF Selector Work
open scoped Splice
variable {n q k : Nat} (A : Host n q k)

def printTables (s : Word n q) : Work (Instance A.Node) :=
  let g := A.graph
  let x := encode (Words.initial s,off)
  let y := encode (Words.initial s,on)
  let a := A.maskList x true
  let b := A.maskList y true
  let u := A.maskList x false
  ⟨⟨g.out,a.out,b.out,u.out⟩,g.time+a.time+b.time+u.time+1⟩

variable {H : Digraph q} {s t : Word n q} (hk : 1 ≤ k)
  (e : A.net.formula = WordCNF.repeated k H t)

include hk e in
theorem print_valid (hs : legal H s) : (printTables A s).out.valid k := by
  let b : Paths A := fun _ => 0
  obtain ⟨tour,x,y⟩ := ends A hk e b hs
  have pair := cycles A hk e b s
  simp only [Instance.valid,printTables,A.graph_mark]
  refine ⟨A.graph_well hk,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨c,h⟩ := A.bipartite
    exact ⟨c,fun p m => h _ _ ((A.graph_edges p).mp m)⟩
  · exact A.graph_cubic hk
  · have h : (· ∈ A.graph.out.vs) = A.vertex := funext fun v => propext (A.graph_vertices hk v)
    simp only [A.graph_two hk,A.graph_vertices hk,h]
    exact ⟨tour.1,fun u a v b => tour.2 u v a b⟩
  · simp only [A.graph_allowed hk]; exact x
  · simp only [A.graph_allowed hk]; exact y
  · rw [A.graph_two hk,A.graph_move hk]; exact pair
  · rw [A.graph_two hk,A.graph_move hk]
    exact A.unrestricted x.1.1 y.1.1 pair

include hk e in
theorem print_yes (s : Word n q) : (printTables A s).out.yes k ↔ Reach (legal H) One s t := by
  simp only [Instance.yes,printTables,A.graph_mark,A.graph_allowed hk,A.graph_move hk]
  exact reach A hk e (fun _ => 0) s

def volume (q k l : Nat) := Splice.rawCost k (k-1) (clauseCost q k l) (q+3)
def fieldLimit (q k l : Nat) := l+q + 2*(clauseCost q k l * (q+3)) + k+8
def printCost (a : Nat) := Splice.graphCost a + 3*uniqueCost a + 1
def timeLimit (q k l : Nat) :=
  setupCost q k l + printCost (volume q k l) + 6*volume q k l + 5

include e in
private theorem dimensions :
    A.net.m+1 ≤ clauseCost q k (n+1) ∧ (∀ j, A.net.width j+1 ≤ q+3) ∧
      A.net.formula.vars.length ≤ clauseCost q k (n+1) * (q+3) := by
  have cost := clauses_time H t k
  have eq := e.trans (clauses_out H t k).symm
  have len : A.net.formula.length ≤ clauseCost q k (n+1) := by rw [eq]; exact cost.1.2
  have w : ∀ c ∈ A.net.formula, c.length ≤ q+3 := by rw [eq]; exact cost.2
  let D : Network.Sheet (Var n q) := ⟨A.net.m,A.net.width,A.net.lit⟩
  have b := D.bounds len w
  exact ⟨b.1,b.2,Nat.le_trans (CNF.literal_bound w) (Nat.mul_le_mul_right _ len)⟩

include e in
theorem print_time (s : Word n q) :
    (printTables A s).time ≤ printCost (volume q k (n+1)) ∧
    (printTables A s).out.records ≤ 6*volume q k (n+1) := by
  obtain ⟨rows,width,_⟩ := dimensions A e
  have g := A.graph_time rows width
  have a := A.mask_time rows width (encode (Words.initial s,off)) true
  have b := A.mask_time rows width (encode (Words.initial s,on)) true
  have u := A.mask_time rows width (encode (Words.initial s,off)) false
  simp only [printTables,Instance.records,Table.input,printCost,volume]
  omega

/-- One scan over each of the five lists erases the typed IDs.
Only the lists, not the network or its lookup tables, are returned. -/
def writeLabels (p : Work (Host n q k)) (s : Word n q) : Work (Instance Label) :=
  let a := printTables p.out s
  ⟨a.out.rename (label p.out),p.time + a.time + a.out.records + 5⟩

def compileGraph (hk : 1 ≤ k) (H : Digraph q) (s t : Word n q) (ht : legal H t) :=
  writeLabels (setup hk H t ht).val s

private theorem write_bounds (p : Work (Host n q k)) (s : Word n q)
    (hk : 1 ≤ k) (e : p.out.net.formula = WordCNF.repeated k H t)
    (h : p.time ≤ setupCost q k (n+1)) :
    (writeLabels p s).time ≤ timeLimit q k (n+1) ∧
    (writeLabels p s).out.records ≤ 6*volume q k (n+1) ∧
    ∀ v ∈ (writeLabels p s).out.graph.vs, v.weight ≤ fieldLimit q k (n+1) := by
  have a := print_time p.out e s
  simp only [writeLabels,Instance.rename_records,timeLimit]
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h a.1) a.2) 5,a.2,?_⟩
  simp only [Instance.rename,Table.rename,printTables,List.forall_mem_map,p.out.graph_vertices hk]
  intro u g
  have w := label_weight p.out u g
  have := (dimensions p.out e).2.2
  unfold fieldLimit
  omega

/-- Executable many-one map to a single, input-independent label type.
The work limit charges setup, all four edge streams, the vertex list,
normalization, and final relabeling. -/
theorem construction (hk : 1 ≤ k) (hs : legal H s) (ht : legal H t) :
    let p := compileGraph hk H s t ht
    p.time ≤ timeLimit q k (n+1) ∧ p.out.records ≤ 6*volume q k (n+1) ∧
    (∀ v ∈ p.out.graph.vs, v.weight ≤ fieldLimit q k (n+1)) ∧
    p.out.valid k ∧ (p.out.yes k ↔ Reach (legal H) One s t) := by
  let a := setup hk H t ht
  let G := a.val.out
  obtain ⟨bound,records,coords⟩ := write_bounds a.val s hk a.property.1 a.property.2.1
  have ok := print_valid G hk a.property.1 hs
  have code := label_inj G
  exact ⟨bound,records,coords,(printTables G s).out.rename_valid k ok _ code,
    ((printTables G s).out.rename_yes k ok.simple _ code).trans (print_yes G hk a.property.1 s)⟩

theorem decision (hk : 1 ≤ k) (hs : legal H s) (ht : legal H t) :
    ∃ b, (compileGraph hk H s t ht).out.solve k = some b ∧ (b = true ↔ Reach (legal H) One s t) := by
  obtain ⟨_,_,_,ok,eq⟩ := construction hk hs ht
  obtain ⟨b,r,h⟩ := (compileGraph hk H s t ht).out.membership k ok.simple
  exact ⟨b,r,h.trans eq⟩

#print axioms print_valid
#print axioms print_yes
#print axioms print_time
#print axioms construction
#print axioms decision
end Exchange.FixedCeiling
