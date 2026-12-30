import Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TwoHubAudit

def state (s : Fin 6) (p : Fin 4) : Nat :=
  let xs : List Nat := match s.val with
    | 0 => [1,2,3,0]
    | 1 => [1,3,0,2]
    | 2 => [2,0,3,1]
    | 3 => [2,3,1,0]
    | 4 => [3,0,1,2]
    | _ => [3,2,0,1]
  xs.getD p.val 0

def adj (s t : Fin 6) : Prop :=
  ((List.finRange 4).filter (fun p => decide (state s p = state t p))).length = 1
instance (s t : Fin 6) : Decidable (adj s t) := by unfold adj; infer_instance

def localOK (s t : Fin 6) : Prop := s = t ∨ adj s t
instance (s t : Fin 6) : Decidable (localOK s t) := by unfold localOK; infer_instance

def diff (s t : Fin 6) : Nat := if s = t then 0 else 1
def pc (s t : Fin 6) (p : Fin 4) : Nat := if state s p = state t p then 0 else 1
def hubCost (s t : Fin 6) : Nat := diff s t + pc s t 3 + 4*(pc s t 1 + pc s t 2)
def middleCost (s t : Fin 6) : Nat := diff s t + pc s t 2
def rank10 (x : Nat) : Nat := if x = 0 then 1 else x

def valid (a b c : Fin 6) : Prop :=
  state a 0 = state b 0 ∧ rank10 (state b 1) = state c 0
instance (a b c : Fin 6) : Decidable (valid a b c) := by unfold valid; infer_instance

def legal9 (a b c d e f : Fin 6) : Prop :=
  localOK a d ∧ localOK b e ∧ localOK c f ∧
  0 < diff a d + diff b e + diff c f ∧
  pc a d 0 + pc b e 1 + 1 = diff a d + diff b e + diff c f ∧
  hubCost a d + middleCost b e + hubCost c f ≤ 9
instance (a b c d e f : Fin 6) : Decidable (legal9 a b c d e f) := by
  unfold legal9; infer_instance

def inA (a b c : Fin 6) : Prop :=
  (a.val,b.val,c.val) ∈
    ([(0,0,2),(0,0,3),(0,1,4),(1,0,2),(1,0,3),(1,1,4),
      (2,3,4),(3,3,4),(5,4,0),(5,4,1),(5,5,2),(5,5,3)] :
      List (Nat × Nat × Nat))
instance (a b c : Fin 6) : Decidable (inA a b c) := by unfold inA; infer_instance


def triples : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0,0,2),(0,0,3),(0,1,4),(1,0,2),(1,0,3),(1,1,4),
   (2,3,4),(3,3,4),(5,4,0),(5,4,1),(5,5,2),(5,5,3),
   (0,1,5),(1,1,5),(2,2,0),(2,2,1),(2,3,5),(3,2,0),
   (3,2,1),(3,3,5),(4,4,0),(4,4,1),(4,5,2),(4,5,3)]

theorem valid_mem : ∀ a b c : Fin 6, valid a b c ↔ (a,b,c) ∈ triples := by decide

theorem list_closed :
    ∀ x ∈ triples, ∀ y ∈ triples,
    legal9 x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 →
      (inA x.1 x.2.1 x.2.2 ↔ inA y.1 y.2.1 y.2.2) := by decide

theorem rank_partition_closed :
    ∀ a b c d e f : Fin 6, valid a b c → valid d e f →
      legal9 a b c d e f → (inA a b c ↔ inA d e f) := by
  intro a b c d e f hv hw hl
  exact list_closed (a,b,c) ((valid_mem a b c).mp hv)
    (d,e,f) ((valid_mem d e f).mp hw) hl

theorem endpoints :
    valid 0 1 4 ∧ valid 0 1 5 ∧ inA 0 1 4 ∧ ¬inA 0 1 5 ∧
      hubCost 4 5 = 10 := by decide

end TwoHubAudit

#print axioms TwoHubAudit.valid_mem
#print axioms TwoHubAudit.list_closed
#print axioms TwoHubAudit.rank_partition_closed
#print axioms TwoHubAudit.endpoints
