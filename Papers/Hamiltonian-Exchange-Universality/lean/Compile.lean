import Lookup
import ClauseWriter

namespace Exchange
open Work WordCNF

namespace Network
variable {ι : Type}

/-- The two-dimensional input to the indexer. `matrix` implements both
fields by array reads, not by traversing the formula on each access. -/
structure Sheet (ι : Type) where
  m : Nat
  width : Fin (m+1) → Nat
  read : Occ m width → ι × Bool

def Sheet.rows (D : Sheet ι) : CNF ι :=
  (indices (D.m+1)).map fun j => (indices (D.width j+1)).map fun i => D.read ⟨j,i⟩

private theorem read_all {α : Type} (xs : Array α) (h : 0 < xs.size) :
    (indices (xs.size-1+1)).map (fun i => xs[i.val]'(by omega)) = xs.toList := by
  refine List.ext_getElem (by simp [indices,Nat.sub_add_cancel h]) ?_
  intro i _ _
  simp only [List.getElem_map,indices,List.getElem_ofFn,Array.getElem_toList]

def matrix (φ : CNF ι) (ne : φ ≠ []) (rows : ∀ c ∈ φ, c ≠ []) :
    {p : Work (Sheet ι) // p.out.rows = φ ∧ p.time = 2*φ.length + φ.vars.length + 1} := by
  let a := (φ.map List.toArray).toArray
  have h : 0 < a.size := by simpa [a] using List.length_pos_iff.mpr ne
  let row (j : Fin (a.size-1+1)) := a[j.val]'(by omega)
  have e : (indices (a.size-1+1)).map (fun i => (row i).toList) = φ := by
    change (indices _).map (Array.toList ∘ row) = φ
    rw [← List.map_map (f := row),show (indices _).map row = a.toList from read_all a h]
    simp [a,List.map_map,Function.comp_def]
  have valid (j) : 0 < (row j).size := by
    have m : (row j).toList ∈ φ := e ▸ List.mem_map_of_mem (f := fun i => (row i).toList) (listed j)
    simpa only [Array.length_toList] using List.length_pos_iff.mpr (rows _ m)
  let width j := (row j).size-1
  let read (o : Occ (a.size-1) width) :=
    (row o.1)[o.2.val]'(by have := valid o.1; have := o.2.isLt; unfold width at *; omega)
  refine ⟨⟨⟨a.size-1,width,read⟩,2*φ.length + φ.vars.length + 1⟩,?_,rfl⟩
  apply Eq.trans _ e
  exact List.map_congr_left (fun j _ => read_all _ (valid j))

theorem Sheet.bounds (D : Sheet ι) {r d : Nat} (len : D.rows.length ≤ r)
    (w : ∀ c ∈ D.rows, c.length ≤ d) :
    D.m+1 ≤ r ∧ ∀ j, D.width j+1 ≤ d := by
  refine ⟨by simpa [rows,indices] using len,fun j => ?_⟩
  simpa [indices] using w _ (List.mem_map_of_mem (listed j))

private theorem occurs (D : Sheet ι) (used : ∀ i, i ∈ D.rows.vars) (i : ι) :
    ∃ p : Occ D.m D.width × Bool, (D.read p.1).1 = i := by
  obtain ⟨a,ha,b⟩ := List.mem_flatMap.mp (used i)
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,ht,e⟩ := List.mem_map.mp b
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨(⟨j,k⟩,false),e⟩

def indexCost (l q r d : Nat) :=
  let a := passCost r d
  a + varCost l q (2*a+1) + posCost r d (a+2) + 1

/-- The bit implementation can recover the very same indices by
scanning the formula. Formula equality alone would not fix box order. -/
def bucket [DecidableEq ι] (G : Network ι) (i : ι) :=
  (passes G.m G.width).out.filter fun p => decide ((G.lit p.1).1 = i)

def Ordered [DecidableEq ι] (G : Network ι) :=
  ∀ i, (indices (G.size i+1)).map (fun j => G.loc ⟨i,j⟩) = G.bucket i

open scoped Splice
variable {n q : Nat}

/-- Materialize a bucket per variable and an inverse index per
occurrence/pass. Only these two preprocessing loops scan buckets.
Subsequent size, sign, box and location queries take a fixed number of
array accesses. -/
def arrange (D : Sheet (Var n q)) (used : ∀ i, i ∈ D.rows.vars) {r d : Nat}
    (rows : D.m+1 ≤ r) (width : ∀ j, D.width j+1 ≤ d) :
    {p : Work (Network (Var n q)) // p.out.formula = D.rows ∧
      p.time ≤ indexCost (n+1) q r d ∧ p.out.Ordered} := by
  let P := Occ D.m D.width × Bool
  let xs := passes D.m D.width
  have full := passes_all D.m D.width
  let name (p : P) := D.read p.1
  let bucket (i : Var n q) : Work (Array P) :=
    ⟨(xs.out.filter fun p => decide ((name p).1 = i)).toArray,2*xs.out.length+1⟩
  let bank := byVar bucket
  have entry (i : Var n q) (p : P) : p ∈ bank.out i ↔ (name p).1 = i := by
    simp [bank,bucket,xs,full.2]
  have mem (p) := (entry (name p).1 p).mpr rfl
  have pos (i) : 0 < (bank.out i).size := by
    obtain ⟨p,rfl⟩ := occurs D used i
    exact Array.size_pos_of_mem (mem p)
  let size i := (bank.out i).size-1
  have len (i) : size i+1 = (bank.out i).size := Nat.sub_add_cancel (pos i)
  let loc (b : Box size) := (bank.out b.1)[b.2.val]'(by rw [← len]; exact b.2.isLt)
  have first (b : Box size) : (name (loc b)).1 = b.1 :=
    (entry _ _).mp (Array.getElem_mem _)
  have inj (a b : Box size) (e : loc a = loc b) : a = b := by
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    have : i = j := (first ⟨i,u⟩).symm.trans (e ▸ first ⟨j,v⟩)
    subst j
    have distinct : (bank.out i).toList.Nodup := by
      simp only [bank,var_hit,bucket,List.toList_toArray]
      exact List.filter_sublist.nodup full.1
    have l : size i+1 = (bank.out i).toList.length := by rw [Array.length_toList,len]
    have same := get_distinct distinct (Fin.cast l u) (Fin.cast l v) e
    have val := congrArg Fin.val same
    obtain rfl : u = v := Fin.ext val
    rfl
  let find (p : P) : Work (Box size) :=
    let i := (name p).1
    let a := rank (bank.out i) p (mem p)
    ⟨⟨i,Fin.cast (len i).symm a.out⟩,a.time+1⟩
  let boxes := byPos find
  have left (p) : loc (boxes.out p) = p := by
    rw [show boxes.out p = (find p).out from pos_hit find p]
    exact rank_hit _ _ (mem p)
  let sign (i) (j : Fin (size i+1)) := (name (loc ⟨i,j⟩)).2
  have lab (p) : signed sign (boxes.out p) = name p := by
    apply Prod.ext
    · exact (first _).symm.trans (by rw [left])
    · change (name (loc (boxes.out p))).2 = _
      rw [left]
  let G : Network (Var n q) := ⟨D.m,D.width,size,sign,boxes.out,loc,left,
    fun b => inj _ _ (left _),fun o => (lab (o,false)).trans (lab (o,true)).symm⟩
  refine ⟨⟨G,xs.time+bank.time+boxes.time+1⟩,?_,?_,?_⟩
  · apply List.map_congr_left
    intro j _
    exact List.map_congr_left (fun i _ => lab (⟨j,i⟩,false))
  · have cost : xs.Bounded (passCost r d) := passes_time rows width
    have group (i) : (bucket i).time ≤ 2*passCost r d+1 :=
      Nat.succ_le_succ (Nat.mul_le_mul_left 2 cost.2)
    have scan (p : P) : (find p).time ≤ passCost r d+2 := by
      change (bank.out (name p).1).size + 1 + 1 ≤ _
      simp only [bank,var_hit,bucket,List.size_toArray]
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_trans (List.length_filter_le ..) cost.2))
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add cost.1 (var_time group))
      (pos_time scan rows width))
  · intro i
    have eq : G.bucket i = (bank.out i).toList := by
      change (xs.out.filter (fun p => decide ((signed sign (boxes.out (p.1,false))).1 = i))) = _
      simp only [lab,bank,var_hit,bucket,List.toList_toArray]
      rfl
    rw [eq]
    refine List.ext_getElem ?_ ?_
    · simp only [indices,List.length_map,List.length_ofFn,Array.length_toList]
      exact len i
    intro j _ _
    rw [List.getElem_map]
    simp only [indices,List.getElem_ofFn,Array.getElem_toList]
    rfl

#print axioms matrix
#print axioms arrange
end Network

namespace FixedCeiling
open Network
variable {n q k : Nat}

def setupCost (q k l : Nat) :=
  let r := clauseCost q k l
  r + (2*r + r*(q+3) + 1) + indexCost l q r (q+3) + 1

def setup (hk : 1 ≤ k) (H : Digraph q) (t : Word n q) (ht : legal H t) :
    {p : Work (Host n q k) // p.out.net.formula = WordCNF.repeated k H t ∧
      p.time ≤ setupCost q k (n+1) ∧ p.out.net.Ordered ∧
      p.out.wire = p.out.net.point ⟨0,0⟩ false false} := by
  let φ := clauses H t k
  have h := valid hk H t ht
  rw [← clauses_out] at h
  let tab := matrix φ.out h.1 h.2.1
  have cost := clauses_time H t k
  have b := tab.val.out.bounds (tab.property.1.symm ▸ cost.1.2)
    (d := q+3) (by rw [tab.property.1]; exact cost.2)
  let idx := arrange tab.val.out (by rw [tab.property.1]; exact h.2.2) b.1 b.2
  let G := idx.val.out
  let A : Host n q k := ⟨G,G.point ⟨0,0⟩ false false⟩
  refine ⟨⟨A,φ.time + tab.val.time + idx.val.time + 1⟩,
    idx.property.1.trans (tab.property.1.trans (clauses_out H t k)),?_,idx.property.2.2,rfl⟩
  have mat : tab.val.time ≤ 2*clauseCost q k (n+1) + clauseCost q k (n+1)*(q+3) + 1 := by
    rw [tab.property.2]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ cost.1.2)
      (Nat.le_trans (CNF.literal_bound cost.2) (Nat.mul_le_mul_right _ cost.1.2)))
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add cost.1.1 mat) idx.property.2.1)

#print axioms setup
end FixedCeiling
end Exchange
