import Wiring

namespace Exchange.Network
variable {ι α : Type}

theorem get_distinct {xs : List α} (h : xs.Nodup) (i j : Fin xs.length)
    (e : xs.get i = xs.get j) : i = j := by
  have p := List.pairwise_iff_getElem.mp h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim (p _ _ i.isLt j.isLt lt e)
  · exact eq
  · exact False.elim (p _ _ j.isLt i.isLt gt e.symm)

/-- Group a finite collection of distinct locations by variable. The
locations, not the literal values, must be enumerated without repeats. -/
private theorem group (fin : FiniteSites α) (name : α → ι × Bool)
    (occurs : ∀ i, ∃ a, (name a).1 = i) :
    ∃ (size : ι → Nat) (sign : ∀ i, Options.Signs (size i)) (box : α → Box size)
      (loc : Box size → α), (∀ p, loc (box p) = p) ∧ (∀ b, box (loc b) = b) ∧
      ∀ p, signed sign (box p) = name p := by
  classical
  obtain ⟨xs,d,h⟩ := enumerate fin
  let rows (i : ι) := xs.filter fun a => decide ((name a).1 = i)
  have mem (a : α) : a ∈ rows (name a).1 := List.mem_filter.mpr ⟨h a,by simp⟩
  have pos (i : ι) : 0 < (rows i).length := by
    obtain ⟨a,rfl⟩ := occurs i
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem (mem a))
  let size (i : ι) := (rows i).length - 1
  have len (i : ι) : size i + 1 = (rows i).length := Nat.sub_add_cancel (pos i)
  let loc (b : Box size) := (rows b.1).get (Fin.cast (len b.1) b.2)
  have first (b : Box size) : (name (loc b)).1 = b.1 :=
    of_decide_eq_true (List.mem_filter.mp (show loc b ∈ rows b.1 from List.get_mem ..)).2
  have inj (b c : Box size) (eq : loc b = loc c) : b = c := by
    obtain ⟨i,u⟩ := b
    obtain ⟨j,v⟩ := c
    have : i = j := (first ⟨i,u⟩).symm.trans (eq ▸ first ⟨j,v⟩)
    subst j
    have same := get_distinct (xs := rows i) (List.filter_sublist.nodup d)
      (Fin.cast (len i) u) (Fin.cast (len i) v) eq
    have val := congrArg Fin.val same
    obtain rfl : u = v := Fin.ext val
    rfl
  have onto (a : α) : ∃ b, loc b = a := by
    obtain ⟨j,e⟩ := List.get_of_mem (mem a)
    exact ⟨⟨(name a).1,Fin.cast (len _).symm j⟩,e⟩
  let box (a : α) := (onto a).choose
  have left (a : α) : loc (box a) = a := (onto a).choose_spec
  refine ⟨size,fun i j => (name (loc ⟨i,j⟩)).2,box,loc,left,
    fun b => inj _ _ (left _),fun a => Prod.ext ?_ ?_⟩
  · exact (first (box a)).symm.trans (by rw [left])
  · change (name (loc (box a))).2 = _
    rw [left]

private theorem expand (xs : List α) (h : xs ≠ []) :
    ∃ (n : Nat) (f : Fin (n+1) → α), (indices (n+1)).map f = xs := by
  let n := xs.length-1
  have e : n+1 = xs.length := Nat.sub_add_cancel (List.length_pos_iff.mpr h)
  refine ⟨n,fun i => xs.get (Fin.cast e i),List.ext_getElem (by simp [indices,e]) ?_⟩
  intro i _ _
  rw [List.getElem_map]
  simp only [indices,List.getElem_ofFn,List.get_eq_getElem,Fin.coe_cast]

/-- Every nonempty signed CNF on its occurring variables admits the
physical indexing, including repeated clauses and repeated literals. -/
theorem build (φ : CNF ι) (ne : φ ≠ []) (rows : ∀ c ∈ φ, c ≠ [])
    (used : ∀ i, i ∈ CNF.vars φ) : ∃ G : Network ι, G.formula = φ := by
  obtain ⟨m,c,rfl⟩ := expand φ ne
  have row (j : Fin (m+1)) := expand (c j) (rows _ (List.mem_map_of_mem (listed j)))
  let width (j : Fin (m+1)) := (row j).choose
  let lit (o : Occ m width) := (row o.1).choose_spec.choose o.2
  have clause_eq (j : Fin (m+1)) :
      (indices (width j+1)).map (fun i => lit ⟨j,i⟩) = c j := (row j).choose_spec.choose_spec
  have all : FiniteSites (Occ m width × Bool) := by
    obtain ⟨xs,h⟩ := finite_sigma (f := fun j => Fin (width j+1)) (finite_sites _) (fun _ => finite_sites _)
    exact ⟨xs.map (·,false) ++ xs.map (·,true),by rintro ⟨o,(_|_)⟩ <;> simp [h]⟩
  have occurs (i : ι) : ∃ p : Occ m width × Bool, (lit p.1).1 = i := by
    obtain ⟨a,ha,b⟩ := List.mem_flatMap.mp (used i)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,e⟩ := List.mem_map.mp b
    rw [← clause_eq] at ht
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨(⟨j,k⟩,false),e⟩
  obtain ⟨size,sign,box,loc,l,r,lab⟩ := group all (fun p => lit p.1) occurs
  let G : Network ι := ⟨m,width,size,sign,box,loc,l,r,
    fun o => (lab (o,false)).trans (lab (o,true)).symm⟩
  refine ⟨G,congrArg (List.map · (indices (m+1))) ?_⟩
  funext j
  change (indices (width j+1)).map (fun i => signed sign (box (⟨j,i⟩,false))) = c j
  simp only [lab]
  exact clause_eq j

#print axioms get_distinct
#print axioms build

end Exchange.Network
