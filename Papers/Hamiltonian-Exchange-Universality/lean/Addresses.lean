import Membership

namespace Exchange.Table
variable {V A E : Type}

/-- Pending jobs store addresses. Only the local scan tests dereference
them. No injectivity is required: an endpoint can repeat an edge. -/
structure View (G : Table V) (A E : Type) where
  vertices : List A
  edges : List E
  vertex : A → V
  edge : E → V × V
  vs : vertices.map vertex = G.vs
  es : edges.map edge = G.es

namespace View
variable {G : Table V} (r : View G A E)

def readTest : Test A E → Test V
  | .roots x rs => .roots (x.map r.edge) (rs.map r.vertex)
  | .cycle x y => .cycle (x.map r.edge) (y.map r.edge)

def read : Job A E → Job V
  | .search i x y => .search i (x.map r.edge) (y.map r.edge)
  | .mids i x y z t => .mids i (x.map r.edge) (y.map r.edge) (z.map r.edge) (t.map r.edge)
  | .roots x z t => .roots (x.map r.edge) (z.map r.vertex) (t.map r.vertex)
  | .cuts w z t => .cuts (r.readTest w) (z.map r.vertex) (t.map r.vertex)
  | .edge x y => .edge (x.map r.edge) (y.map r.edge)

def op : Op A E → Op V
  | .ret b => .ret b
  | .call a => .call (r.read a)
  | .fork b x y => .fork b (r.read x) (r.read y)
  | .three x y z => .three (r.read x) (r.read y) (r.read z)

private theorem job_load (j) : (r.read j).load = j.load := by
  have t (w) : (r.readTest w).load = w.load := by cases w <;> simp [readTest,Test.load]
  cases j <;> simp [read,Job.load,t]

private theorem op_load (u) : (r.op u).load = u.load := by
  cases u <;> simp only [op,Op.load,job_load]

variable [DecidableEq V] (k : Nat)

def step := dispatch k r.vertices r.edges
  (fun x => G.degree (x.map r.edge))
  (fun x y => same (x.map r.edge) (y.map r.edge))
  (fun x y => G.localMove (x.map r.edge) (y.map r.edge))
  (fun t c => G.test (r.readTest t) (c.map r.vertex))

theorem step_eq (j) : r.op (r.step k j) = G.next k (r.read j) := by
  rcases j with ⟨(_|i),x,y⟩|⟨i,x,y,z,(_|⟨e,t⟩)⟩|⟨x,z,(_|⟨u,t⟩)⟩|⟨w,z,(_|⟨u,t⟩)⟩|⟨x,y⟩ <;>
    simp only [step,next,dispatch,read,List.map_cons,List.map_nil,List.length_map,apply_ite r.op] <;>
    simp only [op,read,readTest,List.map_append,List.map_cons,List.map_nil,r.vs,r.es]

/-- Exact simulation at *every* budget, including failure. -/
theorem simulate (fuel cells : Nat) (j : Job A E) :
    G.execute (r.step k) fuel cells j = G.run k fuel cells (r.read j) := by
  unfold run
  induction fuel generalizing cells j with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute,← r.step_eq,frame,r.job_load,r.op_load]
    split
    · cases r.step k j <;> simp only [op,Op.eval,ih]
    · rfl

end View

theorem from_indices (xs : List V) : (indices xs.length).map xs.get = xs := by
  refine List.ext_getElem (by simp [indices]) ?_
  intro i _ _
  simp only [indices,List.getElem_map,List.getElem_ofFn,List.get_eq_getElem]

variable (G : Table V) (x y : Mask V)

/-- Separate tags for the host, start and goal tables also allow
malformed masks: we never silently drop out-of-host edges. -/
def addresses : View G (Fin G.vs.length) (Fin G.es.length ⊕ Fin x.length ⊕ Fin y.length) where
  vertices := indices G.vs.length
  edges := (indices G.es.length).map .inl
  vertex := G.vs.get
  edge := Sum.elim G.es.get (Sum.elim x.get y.get)
  vs := from_indices _
  es := by rw [List.map_map]; exact from_indices _

variable [DecidableEq V] (k : Nat)

def indexed (cells : Nat) :=
  let n := G.input x y
  if 2*n ≤ cells then
    let a := (indices x.length).map (fun i => Sum.inr (Sum.inl i))
    let b := (indices y.length).map (fun i => Sum.inr (Sum.inr i))
    G.execute ((G.addresses x y).step k) (height n n) (cells-2*n)
      (.search G.es.length a b)
  else none

theorem indexed_eq :
    G.indexed x y k (storage (G.input x y)) = G.decideReach k x y := by
  simp only [indexed,storage,Nat.le_add_right,if_true,Nat.add_sub_cancel_left,View.simulate,
    View.read,List.map_map,decideReach]
  have a : (indices x.length).map ((G.addresses x y).edge ∘ (fun i => .inr (.inl i))) = x :=
    from_indices x
  have b : (indices y.length).map ((G.addresses x y).edge ∘ (fun i => .inr (.inr i))) = y :=
    from_indices y
  rw [a,b]

theorem bounded_search (ok : G.well) :
    let n := G.input x y
    storage n ≤ 96*(n+1)^3 ∧ ∃ b, G.indexed x y k (storage n) = some b ∧
      (b = true ↔ Reach (G.allowed k) G.move (mark x) (mark y)) := by
  refine ⟨polynomial _,?_⟩
  rw [G.indexed_eq]
  exact G.membership k ok x y

#print axioms View.simulate
#print axioms indexed_eq
#print axioms bounded_search
end Exchange.Table
