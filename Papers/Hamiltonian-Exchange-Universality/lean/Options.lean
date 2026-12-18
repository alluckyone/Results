import Product

namespace Exchange.Options

/- One variable, with n+1 ordered boxes and n fusions. Input and
output copies of each Pin are distinct. A box can have either sign. -/
inductive Pin (n : Nat) where
  | box (i : Fin (n+1)) (side : Bool)
  | joint (j : Fin n)

abbrev Port (n : Nat) := Pin n ⊕ Pin n
abbrev Signs (n : Nat) := Fin (n+1) → Bool

variable {n : Nat}

/-- Cut colour 0 in the earlier box and colour 1 in the later box. -/
def cut (c : Bool) (j : Fin n) : Fin (n+1) := if c then j.succ else j.castSucc

def link (c : Bool) (i : Fin (n+1)) : Option (Fin n) :=
  if c then
    if h : 0 < i.val then some ⟨i.val-1,by omega⟩ else none
  else if h : i.val < n then some ⟨i.val,h⟩ else none

theorem link_cut (c : Bool) (j : Fin n) : link c (cut c j) = some j := by
  cases c <;> simp [link,cut]

theorem cut_link {c : Bool} {i : Fin (n+1)} {j : Fin n} (h : link c i = some j) :
    cut c j = i := by
  cases c <;> simp [link,Fin.ext_iff] at h <;> simp [cut,Fin.ext_iff] <;> omega

/-- The new colour matching swaps the cut input with the new joint
input, then uses the original box permutation, extended by the identity. -/
def swap (c : Bool) : Pin n → Pin n
  | .box i false => .box i false
  | .box i true => match link c i with
    | none => .box i true
    | some j => .joint j
  | .joint j => .box (cut c j) true

def boxMap (sign : Signs n) (c : Bool) : Pin n → Pin n
  | .box i side => .box i (side ^^ (sign i == c))
  | .joint j => .joint j

def mate (sign : Signs n) (c : Bool) (u : Pin n) := boxMap sign c (swap c u)

theorem swap_twice (c : Bool) (u : Pin n) : swap c (swap c u) = u := by
  rcases u with ⟨i,(_|_)⟩|j
  · rfl
  · cases e : link c i with
    | none => simp [swap,e]
    | some j => simp [swap,e,cut_link e]
  · simp [swap,link_cut]

theorem box_twice (sign : Signs n) (c : Bool) (u : Pin n) :
    boxMap sign c (boxMap sign c u) = u := by
  cases u <;> simp [boxMap]

theorem matching (sign : Signs n) (c : Bool) :
    ∃ inv : Pin n → Pin n, (∀ u, inv (mate sign c u) = u) ∧ (∀ v, mate sign c (inv v) = v) := by
  exact ⟨fun v => swap c (boxMap sign c v),fun u => by simp [mate,box_twice,swap_twice],
    fun v => by simp [mate,swap_twice,box_twice]⟩

theorem distinct (sign : Signs n) (u : Pin n) : mate sign false u ≠ mate sign true u := by
  rcases u with ⟨i,(_|_)⟩|j
  · cases e : sign i <;> simp [mate,swap,boxMap,e]
  · cases a : link false i <;> cases b : link true i
    · cases e : sign i <;> simp [mate,swap,boxMap,a,b,e]
    · simp [mate,swap,boxMap,a,b]
    · simp [mate,swap,boxMap,a,b]
    · simp only [mate,swap,a,b,boxMap,ne_eq,Pin.joint.injEq]
      intro e
      have eq := (cut_link a).trans (cut_link b).symm
      simp [e,cut,Fin.ext_iff] at eq
  · simp [mate,swap,boxMap,cut,Fin.ext_iff]

variable {α : Type} {sign : Signs n} {f : Port n → α}

private theorem consecutive (g : Fin (n+1) → α)
    (step : ∀ j : Fin n, g j.castSucc = g j.succ) (i : Fin (n+1)) : g i = g 0 := by
  suffices ∀ k (h : k < n+1), g ⟨k,h⟩ = g 0 from this i i.isLt
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro h; exact (step ⟨k,by omega⟩).symm.trans (ih (by omega))

/-- In the option graph alone, without using the joint wires, the
outputs of each box agree with its main input. The joint inputs then
link the main inputs; the joint outputs link the side inputs. -/
theorem connected (h : ∀ c u, f (.inl u) = f (.inr (mate sign c u))) (v : Port n) :
    f v = f (.inl (.box 0 false)) := by
  let main (i : Fin (n+1)) := f (.inl (.box i false))
  let side (i : Fin (n+1)) := f (.inl (.box i true))
  have out (i : Fin (n+1)) (s : Bool) : f (.inr (.box i s)) = main i := by
    cases s
    · simpa [mate,boxMap,swap,main] using (h (!(sign i)) (.box i false)).symm
    · simpa [mate,boxMap,swap,main] using (h (sign i) (.box i false)).symm
  have back (j : Fin n) (c : Bool) : f (.inl (.joint j)) = main (cut c j) :=
    (h c (.joint j)).trans (out _ _)
  have front (j : Fin n) (c : Bool) : side (cut c j) = f (.inr (.joint j)) := by
    simpa [side,mate,swap,link_cut,boxMap] using h c (.box (cut c j) true)
  have m := consecutive main (fun j => (back j false).symm.trans (back j true))
  have s := consecutive side (fun j => (front j false).trans (front j true).symm)
  have base : side 0 = main 0 := by
    have a := h true (.box 0 true)
    simp [mate,swap,link,boxMap] at a
    exact a.trans (out _ _)
  rcases v with (⟨i,(_|_)⟩|j)|(⟨i,b⟩|j)
  · exact m i
  · exact (s i).trans base
  · exact (back j false).trans (m _)
  · exact (out i b).trans (m i)
  · exact (front j false).symm.trans ((s _).trans base)

/-- Each port asks for one of its two colours. Agreement on whether
each edge is selected forces a single common bit, and conversely. -/
theorem consistent (sign : Signs n) (choice : Port n → Bool) :
    (∀ c u, choice (.inl u) = c ↔ choice (.inr (mate sign c u)) = c) ↔
      ∃ b, ∀ v, choice v = b := by
  constructor
  · intro h
    refine ⟨_,connected (f := choice) (sign := sign) ?_⟩
    intro c u
    have eq : ∀ a b d : Bool, (a = d ↔ b = d) → a = b := by decide
    exact eq _ _ _ (h c u)
  · rintro ⟨b,e⟩ c u; rw [e,e]

/-- With the joint wire selected, edge-constant labels reduce to the
original matching, with a unique extension to both new ports. -/
theorem contract (sign : Signs n) (c : Bool) (f : Port n → α) :
    ((∀ u, f (.inl u) = f (.inr (mate sign c u))) ∧
      ∀ j, f (.inr (.joint j)) = f (.inl (.joint j))) ↔
    ((∀ i s, f (.inl (.box i s)) = f (.inr (boxMap sign c (.box i s)))) ∧
      ∀ j, f (.inr (.joint j)) = f (.inl (.box (cut c j) true)) ∧
        f (.inl (.joint j)) = f (.inl (.box (cut c j) true))) := by
  have cutEdge (j : Fin n) : mate sign c (.box (cut c j) true) = .joint j := by
    simp [mate,swap,link_cut,boxMap]
  constructor
  · rintro ⟨opts,wires⟩
    have enter (j : Fin n) := opts (.box (cut c j) true)
    simp only [cutEdge] at enter
    constructor
    · rintro i (_|_)
      · exact opts _
      · cases e : link c i with
        | none => simpa [mate,swap,e] using opts (.box i true)
        | some j =>
          rw [← cut_link e]
          exact (enter j).trans ((wires j).trans (opts (.joint j)))
    · exact fun j => ⟨(enter j).symm,((enter j).trans (wires j)).symm⟩
  · rintro ⟨old,joints⟩
    refine ⟨?_,fun j => (joints j).1.trans (joints j).2.symm⟩
    rintro (⟨i,(_|_)⟩|j)
    · exact old _ _
    · cases e : link c i with
      | none => simpa [mate,swap,e] using old i true
      | some j => rw [← cut_link e,cutEdge]; exact (joints j).1.symm
    · exact (joints j).2.trans (old _ _)

variable {ι : Type} {size : ι → Nat} (signs : ∀ i, Signs (size i))
abbrev Vertex (size : ι → Nat) := (i : ι) × Port (size i)

def selected (x : ι → Bool) (u v : Vertex size) :=
  ∃ i p, u = ⟨i,.inl p⟩ ∧ v = ⟨i,.inr (mate (signs i) (x i) p)⟩

def difference (x y : ι → Bool) (u v : Vertex size) :=
  ¬(selected signs x u v ↔ selected signs y u v)

private theorem contains (x : ι → Bool) (i : ι) (p q : Pin (size i)) :
    selected signs x ⟨i,.inl p⟩ ⟨i,.inr q⟩ ↔ q = mate (signs i) (x i) p := by
  constructor
  · rintro ⟨j,u,e,d⟩
    cases e
    simpa using d
  · exact fun h => ⟨i,p,rfl,by rw [h]⟩

private theorem changed (x y : ι → Bool) (i : ι) (h : x i ≠ y i) (c : Bool) (p : Pin (size i)) :
    difference signs x y ⟨i,.inl p⟩ ⟨i,.inr (mate (signs i) c p)⟩ := by
  rw [difference,contains,contains]
  cases a : x i <;> cases b : y i <;> cases c <;>
    simp_all [distinct,Ne.symm (distinct (signs i) p)]

private theorem support (x y : ι → Bool) {u v : Vertex size} (h : difference signs x y u v) :
    ∃ i p c, u = ⟨i,.inl p⟩ ∧ v = ⟨i,.inr (mate (signs i) c p)⟩ ∧ x i ≠ y i := by
  by_cases hx : selected signs x u v
  · obtain ⟨i,p,rfl,rfl⟩ := hx
    refine ⟨i,p,x i,rfl,rfl,fun e => h ?_⟩
    rw [contains,contains,e]
  · have hy : selected signs y u v := Classical.byContradiction fun a => h (iff_of_false hx a)
    obtain ⟨i,p,rfl,rfl⟩ := hy
    refine ⟨i,p,y i,rfl,rfl,fun e => h ?_⟩
    rw [contains,contains,e]

theorem unchanged (x y : ι → Bool) :
    (∀ u v, ¬difference signs x y u v) ↔ x = y := by
  constructor
  · intro h
    funext i
    exact Classical.byContradiction fun d => h _ _ (changed signs x y i d false (.box 0 false))
  · rintro rfl; simp [difference]

/-- Connected nonempty symmetric difference on the actual signed,
fused option edges is equivalent to changing exactly one variable. -/
theorem exchange (x y : ι → Bool) : Piece (difference signs x y) ↔ One x y := by
  have used (i : ι) : x i ≠ y i ↔ ∃ u v, part (difference signs x y) Sigma.fst i u v := by
    constructor
    · exact fun h => ⟨_,_,changed signs x y i h false (.box 0 false),rfl⟩
    · rintro ⟨u,v,d,e⟩
      obtain ⟨j,p,c,rfl,_,a⟩ := support signs x y d
      exact e ▸ a
  apply one_piece _ Sigma.fst _ _ _ used
  · intro i d
    refine ⟨(used i).mp d,?_⟩
    intro U h a b c e p q
    have k (z : Port (size i)) : U ⟨i,z⟩ = U ⟨i,.inl (.box 0 false)⟩ :=
      connected (sign := signs i) (f := fun w => U ⟨i,w⟩)
        (fun r t => propext (h _ _ ⟨changed signs x y i d r t,rfl⟩)) z
    rcases a with ⟨j,u⟩
    rcases c with ⟨l,v⟩
    obtain rfl : j = i := p.2
    obtain rfl : l = j := q.2
    rw [k u,k v]
  · intro u v h
    obtain ⟨i,p,c,rfl,rfl,_⟩ := support signs x y h
    rfl

#print axioms matching
#print axioms distinct
#print axioms connected
#print axioms consistent
#print axioms contract
#print axioms exchange

end Exchange.Options
