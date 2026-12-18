import Detours
import Weighted
import Indexing
import Physical

namespace Exchange
namespace CNF
variable {ι : Type}

/-- Keep copies of a clause consecutive, including duplicate clauses. -/
def copies (r : Nat) (φ : CNF ι) : CNF ι := φ.flatMap (List.replicate r)

theorem copies_bad (r : Nat) (φ : CNF ι) (x : Bits ι) :
    (copies r φ).bad x = r * φ.bad x := by
  induction φ with
  | nil => simp [copies,bad]
  | cons c cs ih =>
    change bad (List.replicate r c ++ copies r cs) x = _
    rw [bad,List.countP_append,List.countP_replicate,← bad,ih,bad,bad,List.countP_cons]
    split <;> simp [Nat.mul_add,Nat.add_comm]

theorem copies_mem (r : Nat) (hr : 0 < r) (φ : CNF ι) (c : Clause ι) :
    c ∈ copies r φ ↔ c ∈ φ := by
  simp [copies,List.mem_replicate,Nat.ne_of_gt hr]

theorem copies_count [DecidableEq ι] (r : Nat) (φ : CNF ι) (i : ι) :
    (copies r φ).vars.count i = r * φ.vars.count i := by
  have rep (c : Clause ι) (n : Nat) :
      (vars (List.replicate n c)).count i = n * (c.map Prod.fst).count i := by
    induction n with
    | zero => simp [vars]
    | succ n ih =>
      rw [List.replicate_succ,vars,List.flatMap_cons,List.count_append,← vars,ih,Nat.succ_mul,
        Nat.add_comm]
  induction φ with
  | nil => simp [copies,vars]
  | cons c cs ih =>
    change (vars (List.replicate r c ++ copies r cs)).count i = _
    simp only [vars,List.flatMap_append,List.count_append,List.flatMap_cons,Nat.mul_add]
    exact congr (congrArg Nat.add (rep c r)) ih

#print axioms copies_bad
#print axioms copies_count
end CNF

namespace WordCNF
open Selector Words
variable {n q : Nat}

abbrev Word (n q : Nat) := Fin (n+1) → Fin q
abbrev Digraph (q : Nat) := Fin q → Fin q → Bool
abbrev Core (n q : Nat) := (Fin (n+1) × Fin q) ⊕ Fin (n+1)
abbrev Var (n q : Nat) := Core n q ⊕ Bool
abbrev State (n q : Nat) := Base (n+1) (Fin q) × Switch

def next (i j : Fin (n+1)) := i.val+1 = j.val
def legal (H : Digraph q) (s : Word n q) := Legal next (fun a b => H a b = true) s
def good (H : Digraph q) (t : Word n q) := Guarded (legal H) t

def base (z : Base (n+1) (Fin q)) : Exchange.Bits (Core n q) := Sum.elim z.1 z.2
def encode (z : State n q) := Weighted.encode (base z.1,z.2)
def decode (x : Exchange.Bits (Var n q)) : State n q :=
  ((fun p => x (.inl (.inl p)),fun i => x (.inl (.inr i))),x (.inr false),x (.inr true))

theorem inverse (x : Exchange.Bits (Var n q)) : encode (decode x) = x := by
  funext i; rcases i with (p|j)|(_|_) <;> rfl

theorem injective (x y : State n q) (h : encode x = encode y) : x = y := congrArg decode h

theorem moves (x y : State n q) : One (encode x) (encode y) ↔ Moves x y := by
  have eq : base x.1 = base y.1 ↔ x.1 = y.1 :=
    ⟨fun e => Prod.ext (funext fun p => congrFun e (.inl p))
      (funext fun j => congrFun e (.inr j)),congrArg _⟩
  have same (i : Core n q) : pack x.1 i = pack y.1 i ↔ base x.1 i = base y.1 i := by
    cases i <;> simp [pack,base]
  have one : One (base x.1) (base y.1) ↔ One (pack x.1) (pack y.1) := by simp only [One,Ne,same]
  rw [encode,encode,Weighted.moves]
  simp only [Cart,one,coordinates,eq,Moves]

def row (H : Digraph q) (i j : Fin (n+1)) : CNF (Core n q) :=
  [(.inr j,false),(.inr i,true)] ::
    (indices q).flatMap fun a => ((indices q).filter fun b => !H a b).map fun b =>
      [(.inl (i,a),false),(.inl (j,b),false)]

def site (H : Digraph q) (t : Word n q) (i : Fin (n+1)) : CNF (Core n q) :=
  ((indices q).map fun a => (.inl (i,a),true)) ::
    (((indices q).filter (· != t i)).map fun a => [(.inr i,false),(.inl (i,a),false)]) ++
    if h : i.val < n then row H i ⟨i.val+1,by omega⟩ else []

def body (H : Digraph q) (t : Word n q) : CNF (Core n q) :=
  (indices (n+1)).flatMap (site H t)

def gates (n q : Nat) : CNF (Var n q) :=
  [Weighted.block10 _,[(.inr false,true),(.inr true,false),(.inl (.inr (Fin.last n)),true)]]

def formula (H : Digraph q) (t : Word n q) : CNF (Var n q) :=
  (body H t).map Weighted.original ++ gates n q

private def sat {ι : Type} (x : Exchange.Bits ι) (φ : CNF ι) :=
  ∀ c ∈ φ, CNF.fails x c = false

private theorem row_test (H : Digraph q) (i j : Fin (n+1)) (z : Base (n+1) (Fin q)) :
    sat (base z) (row H i j) ↔
      (z.2 j = true → z.2 i = true) ∧
      ∀ a b, z.1 (i,a) = true → z.1 (j,b) = true → H a b = true := by
  simp only [sat,row,List.forall_mem_cons,List.forall_mem_flatMap,List.forall_mem_map,
    List.forall_mem_filter,listed,forall_const,CNF.fails,List.all_cons,List.all_nil,base,
    Sum.elim_inr,Sum.elim_inl,Bool.and_true]
  constructor
  · rintro ⟨e,h⟩
    constructor
    · intro b; simpa [b] using e
    · intro a b p r
      cases t : H a b
      · have := h a b (by simp [t]); simp [p,r] at this
      · rfl
  · rintro ⟨e,h⟩
    constructor
    · cases b : z.2 j <;> simp [b] at e ⊢; exact e
    · intro a b t
      cases p : z.1 (i,a) <;> cases r : z.1 (j,b) <;> try rfl
      simp [h a b p r] at t

private theorem site_test (H : Digraph q) (t : Word n q) (i : Fin (n+1))
    (z : Base (n+1) (Fin q)) :
    sat (base z) (site H t i) ↔
      ((∃ a, z.1 (i,a) = true) ∧ (z.2 i = true → ∀ a, z.1 (i,a) = true → a = t i)) ∧
      ∀ j, next i j → sat (base z) (row H i j) := by
  have tail : sat (base z) (if h : i.val < n then row H i ⟨i.val+1,by omega⟩ else []) ↔
      ∀ j, next i j → sat (base z) (row H i j) := by
    split
    · exact ⟨fun h j e => by rwa [← show (⟨i.val+1,by omega⟩ : Fin (n+1)) = j from Fin.ext e],
        fun h => h _ rfl⟩
    · exact ⟨fun _ j e => by unfold next at e; omega,fun _ => by simp [sat]⟩
  rw [← tail]
  simp only [sat,site,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,
    List.forall_mem_filter,listed,forall_const]
  apply and_congr_left'
  apply and_congr
  · simp only [CNF.fails,List.all_eq_false,List.mem_map]
    constructor
    · rintro ⟨_,⟨a,_,rfl⟩,h⟩; exact ⟨a,by simpa [base] using h⟩
    · rintro ⟨a,h⟩; exact ⟨_,⟨a,listed a,rfl⟩,by simp [base,h]⟩
  · simp only [CNF.fails,List.all_cons,List.all_nil,base,Sum.elim_inl,Sum.elim_inr,
      Bool.and_true,bne_iff_ne]
    constructor
    · intro h g a p
      exact Classical.byContradiction fun ne => by have := h a ne; simp [g,p] at this
    · intro h a ne
      cases g : z.2 i <;> cases p : z.1 (i,a) <;> try rfl
      exact (ne (h g a p)).elim

private theorem body_test (H : Digraph q) (t : Word n q) (z : Base (n+1) (Fin q)) :
    sat (base z) (body H t) ↔ Flagged (legal H) t z := by
  have step : ∀ i j : Fin (n+1), next i j → i ≠ j := by
    intro i j h e; unfold next at h; subst j; omega
  unfold Flagged legal
  rw [site_clauses _ _ step]
  have split : sat (base z) (body H t) ↔ ∀ i, sat (base z) (site H t i) := by
    simp only [sat,body,List.forall_mem_flatMap,listed,forall_const]
  rw [split]
  simp only [site_test,row_test]
  exact ⟨fun h => ⟨⟨fun i => (h i).1.1,fun i j e => ((h i).2 j e).2⟩,
    fun i j e => ((h i).2 j e).1,fun i => (h i).1.2⟩,
    fun h i => ⟨⟨h.1.1 i,h.2.2 i⟩,fun j e => ⟨h.2.1 i j e,h.1.2 i j e⟩⟩⟩

theorem evaluate (H : Digraph q) (t : Word n q) (z : State n q) :
    (formula H t).bad (encode z) = 0 ↔ good H t z := by
  have old (c : Clause (Core n q)) :
      CNF.fails (encode z) (Weighted.original c) = CNF.fails (base z.1) c := by
    simp only [CNF.fails,Weighted.original,List.all_map]; rfl
  have test : sat (encode z) (gates n q) ↔ Allowed (z.1.2 (Fin.last n) = true) z.2 := by
    simp only [sat,gates,Weighted.block10,List.forall_mem_cons,List.not_mem_nil,
      false_implies,forall_const,and_true,CNF.fails,List.all_cons,List.all_nil]
    rcases z with ⟨⟨b,g⟩,u,v⟩
    cases u <;> cases v <;> cases h : g (Fin.last n) <;>
      simp [encode,Weighted.encode,Weighted.sel,base,h,Allowed]
  rw [good,Guarded,last_flag (Fin.last n) rfl,← test,← body_test]
  simp only [formula,CNF.bad,List.countP_eq_zero,Bool.not_eq_true,List.forall_mem_append,
    List.forall_mem_map,old,sat]

theorem model (H : Digraph q) (t : Word n q) :
    Realizes (good H t) Moves (fun a => (formula H t).bad a = 0) One encode where
  legal := evaluate H t
  inj := injective
  onto x _ := ⟨decode x,inverse x⟩
  edge := moves

-- Use the same equality for the nested sum as in the generic occurrence count.
attribute [local instance 2000] instBEqOfDecidableEq

theorem selectors (H : Digraph q) (t : Word n q) (b : Bool) :
    (formula H t).vars.count (.inr b) = 2 := by
  have zero : (CNF.vars ((body H t).map Weighted.original)).count (.inr b) = 0 := by
    apply List.count_eq_zero.mpr
    simp [CNF.vars,Weighted.original]
  rw [formula,CNF.vars,List.flatMap_append,List.count_append,← CNF.vars,zero]
  cases b <;> rfl

theorem used (H : Digraph q) (t : Word n q) (i : Var n q) : i ∈ (formula H t).vars := by
  have core (j : Fin (n+1)) (c : Clause (Core n q)) (m : c ∈ site H t j)
      (u : Core n q) (b : Bool) (e : (u,b) ∈ c) : Sum.inl u ∈ (formula H t).vars := by
    have h : c ∈ body H t := List.mem_flatMap.mpr ⟨j,listed _,m⟩
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_left _ (List.mem_map_of_mem h),
      List.mem_map.mpr ⟨_,List.mem_map_of_mem e,rfl⟩⟩
  rcases i with (⟨i,a⟩|i)|b
  · exact core i _ (List.mem_append_left _ (List.mem_cons_self ..)) _ true
      (List.mem_map_of_mem (listed a))
  · by_cases h : i.val < n
    · exact core i [(.inr ⟨i.val+1,by omega⟩,false),(.inr i,true)]
        (List.mem_append_right _ (by rw [dif_pos h]; exact List.mem_cons_self ..)) _ true (by simp)
    · obtain rfl : i = Fin.last n := Fin.ext (by simp; omega)
      apply List.mem_flatMap.mpr
      exact ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),by simp⟩
  · exact List.count_pos_iff.mp (by rw [selectors]; decide)

def repeated (k : Nat) (H : Digraph q) (t : Word n q) : CNF (Var n q) :=
  (formula H t).copies ((k+1)/2)

theorem budget {k : Nat} (hk : 1 ≤ k) (H : Digraph q) (t : Word n q)
    (x : Exchange.Bits (Var n q)) :
    (repeated k H t).bad x ≤ (k-1)/2 ↔ (formula H t).bad x = 0 := by
  rw [repeated,CNF.copies_bad,← threshold hk,← Nat.mul_assoc]
  exact ⟨fun h => Exchange.repeated (p := 0) h,fun h => by simp [h,hk]⟩

theorem valid {k : Nat} (hk : 1 ≤ k) (H : Digraph q) (t : Word n q) (ht : legal H t) :
    repeated k H t ≠ [] ∧ (∀ c ∈ repeated k H t, c ≠ []) ∧
    ∀ i, i ∈ (repeated k H t).vars := by
  have all (i) : i ∈ (repeated k H t).vars := by
    rw [← List.count_pos_iff,repeated,CNF.copies_count]
    exact Nat.mul_pos (by omega) (List.count_pos_iff.mpr (used H t i))
  refine ⟨fun e => ?_,?_,all⟩
  · have h := all (.inr false); rw [e] at h; contradiction
  · have ok := (evaluate _ _ _).mpr (endpoint t ht off (.inl rfl))
    intro c m e
    subst c
    exact List.countP_eq_zero.mp ok [] ((CNF.copies_mem _ (by omega) _ _).mp m) rfl

theorem construct {k : Nat} (hk : 1 ≤ k) (H : Digraph q) (t : Word n q) (ht : legal H t) :
    ∃ G : Network (Var n q), G.formula = repeated k H t := by
  obtain ⟨a,b,c⟩ := valid hk H t ht
  exact Network.build _ a b c

#print axioms moves
#print axioms evaluate
#print axioms model
#print axioms selectors
#print axioms budget
#print axioms construct
end WordCNF
end Exchange
