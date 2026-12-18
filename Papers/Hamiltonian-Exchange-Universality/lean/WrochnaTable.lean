import WrochnaMachine
import WrochnaWords

namespace Exchange.Rewriting.Deck
open FixedCeiling WordCNF

/- The generic proofs allow arbitrary predicates. For the actual
machine we also give finite rule lists and an executable Boolean arc
test, rather than relying on classical decidability of predicates. -/
abbrev Row (α : Type) := α × α × α × α
variable {α : Type}

def listed (xs : List (Row α)) : Rules α := fun a b c d => (a,b,c,d) ∈ xs

open Split.Token in
def split (xs : List (Row α)) : List (Row (Split.Token α)) :=
  xs.flatMap fun (a,b,c,d) =>
    [(plain a,plain b,left a b c d,plain b),
     (left a b c d,plain b,left a b c d,right a b c d),
     (left a b c d,right a b c d,plain c,right a b c d),
     (plain c,right a b c d,plain c,plain d)]

theorem split_rules (xs : List (Row α)) : listed (split xs) = Split.rules (listed xs) := by
  funext a b c d; apply propext
  constructor
  · intro e
    obtain ⟨⟨w,x,y,z⟩,h,m⟩ := List.mem_flatMap.mp e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with e|e|e|e <;> cases e
    · exact .first h
    · exact .second h
    · exact .third h
    · exact .fourth h
  · intro e
    cases e with
    | first h | second h | third h | fourth h => exact List.mem_flatMap.mpr ⟨_,h,by simp⟩

local instance (s : Gates.Site α) (b : Bool) : Decidable (∃ a, s = some (a,b)) :=
  decidable_of_iff (s.map Prod.snd = some b) (by rcases s with _|⟨a,i⟩ <;> simp)

private def test [DecidableEq α] (xs : List (Row α)) (u v : Gates.Letter α) :
    Decidable (Gates.arc (listed xs) u v) := by
  rcases u with a|g <;> rcases v with b|h
  · exact .isFalse id
  · cases h <;> simp only [Gates.arc,Gates.before,listed] <;> infer_instance
  · cases g <;> simp only [Gates.arc,Gates.after,listed] <;> infer_instance
  · exact .isFalse id

def graph [Book α] [DecidableEq α] (xs : List (Row α)) : Digraph (width α) :=
  fun i j => @decide _ (test (split xs) (Book.read i) (Book.read j))

theorem graph_eq [Book α] [DecidableEq α] (xs : List (Row α)) :
    graph xs = H (listed xs) := by
  funext i j
  letI := test (split xs) (Book.read i) (Book.read j)
  rw [Bool.eq_iff_iff,H,Book.edge,graph,decide_eq_true_eq,split_rules]

open Tape Machine

private def update (a : Option α) : Edit α → Option (Option α) × Option (Option α)
  | .stay => (some a,some a)
  | .pop => (some a,if a.isSome then none else some none)
  | .push b => (none,some (some b))

private theorem patch (a : Option α) (x : Edit α) :
    Patch x (update a x).1 (update a x).2 := by
  cases x with
  | stay => exact .stay _
  | pop => cases a with
    | none => exact .empty
    | some b => exact .pop b
  | push b => exact .push b

private theorem cover {u v : Option (Option α)} {x : Edit α} (h : Patch x u v) :
    ∃ a, update a x = (u,v) := by
  cases h with
  | stay a => exact ⟨a,rfl⟩
  | empty => exact ⟨none,rfl⟩
  | pop a => exact ⟨some a,rfl⟩
  | push a => exact ⟨none,rfl⟩

variable (M : Machine 0)

private def entries (i : Fin M.states) (a b z : Option (Sym M)) : List (Row (Letter M)) :=
  [(cell a,head (.fetch i),cell a,head (.seen i a)),
   (head (.seen i a),cell b,head (dispatch M i a b),cell b),
   (cell a,head (.finish true),none,head (.finish true)),
   (head (.finish true),cell a,head (.finish true),none)] ++
    match M.code i a b with
    | .halt _ => []
    | .step j x y _ =>
      [(lane (update z x).1,head (.first i a b),lane (update z x).2,head (.second i a b)),
       (head (.second i a b),lane (update z y).1,head (.fetch j),lane (update z y).2)]

def catalog : List (Row (Letter M)) :=
  Book.all.map (fun a => (none,a,a,none)) ++
    Book.all.flatMap (fun (i,a,b,z) => entries M i a b z)

private theorem occurs (i : Fin M.states) (a b z : Option (Sym M)) {r : Row (Letter M)}
    (h : r ∈ entries M i a b z) : r ∈ catalog M :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨(i,a,b,z),Book.mem _,h⟩))

theorem catalog_rules : listed (catalog M) = Tape.rules M := by
  funext a b c d; apply propext
  constructor
  · intro e
    rcases List.mem_append.mp e with slide|h
    · obtain ⟨z,_,e⟩ := List.mem_map.mp slide
      cases e
      exact .slide _
    obtain ⟨⟨i,l,r,z⟩,_,m⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp m with p|p
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at p
      rcases p with e|e|e|e <;> cases e
      · exact .seeL _ _
      · exact .seeR _ _ _
      · exact .clearL _
      · exact .clearR _
    · split at p
      · contradiction
      · rename_i j x y w f
        simp only [List.mem_cons,List.not_mem_nil,or_false] at p
        rcases p with e|e <;> cases e
        · exact .actL f (patch z x)
        · exact .actR f (patch z y)
  · intro h
    cases h with
    | slide => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨b,Book.mem _,rfl⟩))
    | seeL i a => exact occurs M i a none none (by simp [entries])
    | seeR i a b => exact occurs M i a b none (by simp [entries])
    | clearL a | clearR a => exact occurs M M.initial a none none (by simp [entries])
    | @actL i a b _ _ _ _ _ _ e p | @actR i a b _ _ _ _ _ _ e p =>
      obtain ⟨z,f⟩ := cover p
      exact occurs M i a b z (by simp [entries,e,f])

def machineGraph : Digraph (width (Letter M)) := graph (catalog M)

theorem machineGraph_eq : machineGraph M = H (Tape.rules M) := by
  rw [machineGraph,graph_eq,catalog_rules]

#print axioms graph_eq
#print axioms catalog_rules
#print axioms machineGraph_eq
end Exchange.Rewriting.Deck
