import Completion
import Circuits

namespace Exchange

abbrev Clause (ι : Type) := List (ι × Bool)
abbrev CNF (ι : Type) := List (Clause ι)

namespace CNF
variable {ι : Type} {x y z : Bits ι} {p : Readout ι} {φ : CNF ι}

/-- `(i,b)` is true when bit `i` has value `b`. Both clauses and
occurrences are lists so duplicates retain their full cost. -/
def fails (x : Bits ι) (c : Clause ι) := c.all fun l => x l.1 != l.2

def bad (φ : CNF ι) (x : Bits ι) := φ.countP (fails x)

def closed (p : Readout ι) (c : Clause ι) := c.all fun l => p l.1 == some (!l.2)

def forced (φ : CNF ι) (p : Readout ι) := φ.countP (closed p)

def vars (φ : CNF ι) := φ.flatMap fun c => c.map Prod.fst

def unread (p : Readout ι) (vs : List ι) := vs.countP fun i => (p i).isNone

def boxes (φ : CNF ι) (x : Bits ι) := φ.map fun c => c.map fun l => x l.1 == l.2

theorem labels (φ : CNF ι) (x : Bits ι) :
    Circuits.colourings false (boxes φ x) + Circuits.colourings true (boxes φ x) =
      2 ^ (1 + 2 * bad φ x) := by
  rw [Circuits.count,← List.countP_eq_length_filter,boxes,List.countP_map]
  have e : (fun c : Clause ι => !(c.map fun l => x l.1 == l.2).contains true) = fails x := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp [fails,List.all_eq_true]
    constructor <;> intro h i <;> specialize h i <;> cases e : x i <;> simp_all
  rw [bad,show ((fun c : List Bool => !c.contains true) ∘
      (fun c : Clause ι => c.map fun l => x l.1 == l.2)) = fails x from e]

theorem circuit_count {φ : CNF ι} {x : Bits ι} {c : Nat}
    (h : 2^c = Circuits.colourings false (boxes φ x) + Circuits.colourings true (boxes φ x)) :
    c = 1 + 2 * bad φ x := by
  rw [labels] at h
  by_cases d : c < 1+2*bad φ x
  · have := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) d; omega
  by_cases e : 1+2*bad φ x < c
  · have := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) e; omega
  omega

private theorem closed_bad (h : Extends p x) (c : Clause ι) (f : closed p c = true) :
    fails x c = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have eq : p l.1 = some (!l.2) := beq_iff_eq.mp (List.all_eq_true.mp f l hl)
  simp [h _ _ eq]

private theorem bad_closed (h : Extends p x) (c : Clause ι)
    (f : fails x c = true) (u : unread p (c.map Prod.fst) = 0) : closed p c = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,b⟩ hi
  have ne := List.countP_eq_zero.mp u i (List.mem_map_of_mem hi)
  have d := List.all_eq_true.mp f _ hi
  cases e : p i with
  | none => simp [e] at ne
  | some a =>
    have eq := h _ _ e
    cases a <;> cases b <;> simp_all

theorem completion_cost (φ : CNF ι) (h : Extends p x) :
    forced φ p ≤ bad φ x ∧ bad φ x ≤ forced φ p + unread p (vars φ) := by
  unfold forced bad unread vars
  induction φ with
  | nil => simp
  | cons c φ ih =>
    have lo := closed_bad h c
    have hi := bad_closed h c
    simp only [List.countP_cons,List.flatMap_cons,List.countP_append]
    cases a : fails x c <;> cases b : closed p c <;>
      simp only [Bool.false_eq_true,↓reduceIte]
    · omega
    · exact False.elim (Bool.noConfusion (a.symm.trans (lo b)))
    · have pos : unread p (c.map Prod.fst) ≠ 0 :=
        fun e => Bool.noConfusion (b.symm.trans (hi a e))
      unfold unread at pos
      omega
    · omega

private theorem remove_site [DecidableEq ι] (vs : List ι) (f : ι → Bool) (i : ι) :
    vs.countP f ≤ vs.count i + vs.countP (fun j => f j && j != i) := by
  induction vs with
  | nil => simp
  | cons j vs ih =>
    by_cases e : j = i <;> cases a : f j <;>
      simp only [List.countP_cons,List.count_cons,a,beq_iff_eq,bne_iff_ne] <;>
      simp [e] at * <;> omega

/-- The covering list may contain repeats: use the outputs of the
inactive wires, one entry per wire, rather than counting both ends. -/
theorem cover [DecidableEq ι] (vs outputs : List ι) (B : Nat)
    (bound : ∀ i, vs.count i ≤ B) (f : ι → Bool) (hit : ∀ i, f i = true → i ∈ outputs) :
    vs.countP f ≤ B * outputs.length := by
  induction outputs generalizing f with
  | nil =>
    have eq : vs.countP f = 0 := List.countP_eq_zero.mpr fun i _ e => by
      have := hit i e; contradiction
    simp [eq]
  | cons i is ih =>
    have tail := ih (fun j => f j && j != i) (by
      intro j h
      simp only [Bool.and_eq_true,bne_iff_ne] at h
      exact (List.mem_cons.mp (hit j h.1)).resolve_left h.2)
    rw [List.length_cons,Nat.mul_succ]
    have := remove_site vs f i
    have := bound i
    omega

def agree (x y : Bits ι) : Readout ι := fun i => if x i = y i then some (x i) else none

theorem correction (φ : CNF ι) (h : Mix x y z) :
    bad φ z ≤ bad φ x + (vars φ).countP (fun i => x i != y i) := by
  have hx : Extends (agree x y) x := by
    intro i b e; unfold agree at e; split at e <;> simp_all
  have hz : Extends (agree x y) z := by
    intro i b e
    have := h i
    unfold agree at e
    split at e <;> simp_all
  have eq : unread (agree x y) (vars φ) = (vars φ).countP (fun i => x i != y i) := by
    apply List.countP_congr; intro i _
    by_cases e : x i = y i <;> simp [agree,e]
  have a := (completion_cost φ hx).1
  have b := (completion_cost φ hz).2
  omega

#print axioms circuit_count
#print axioms completion_cost
#print axioms cover
#print axioms correction

end CNF
end Exchange
