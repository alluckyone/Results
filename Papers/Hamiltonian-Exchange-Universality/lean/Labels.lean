import FixedCeiling

namespace Exchange
namespace FixedCeiling
open WordCNF
variable {n q k : Nat} (A : Host n q k)

/- No formula, array, proof or input-dependent type occurs in the
output alphabet. A vertex needs at most five natural coordinates. -/
inductive Key where
  | letter (site symbol : Nat)
  | flag (site : Nat)
  | switch (side : Bool)
  deriving DecidableEq

inductive PinID where
  | box (rank : Nat) (side : Bool)
  | joint (rank : Nat)
  deriving DecidableEq

inductive Label where
  | port (address : Key × PinID) (output : Bool)
  | cable (address : Key × PinID) (stage vertex : Nat)
  | pad (cube vertex : Nat)
  deriving DecidableEq

def key : Var n q → Key
  | .inl (.inl (i,a)) => .letter i a
  | .inl (.inr i) => .flag i
  | .inr b => .switch b

def pin {m : Nat} : Options.Pin m → PinID
  | .box i b => .box i b
  | .joint i => .joint i

private def address (u : A.net.Socket) := (key u.1,pin u.2)

def label : A.Node → Label
  | .inl (.inl ⟨i,.inl u⟩) => .port (address A ⟨i,u⟩) false
  | .inl (.inl ⟨i,.inr u⟩) => .port (address A ⟨i,u⟩) true
  | .inl (.inr ((u,j),a)) => .cable (address A u) j a
  | .inr (i,a) => .pad i a

theorem key_inj (x y : Var n q) : key x = key y → x = y := by
  rcases x with (⟨i,a⟩|i)|b <;> rcases y with (⟨j,c⟩|j)|d <;> simp [key,Fin.ext_iff]

private theorem pin_inj {m : Nat} (x y : Options.Pin m) : pin x = pin y → x = y := by
  cases x <;> cases y <;> simp [pin,Fin.ext_iff]

private theorem address_inj (x y) : address A x = address A y ↔ x = y := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  refine ⟨fun e => ?_,congrArg _⟩
  obtain rfl := key_inj i j (Prod.mk.inj e).1
  obtain rfl := pin_inj u v (Prod.mk.inj e).2
  rfl

theorem label_inj (x y) : label A x = label A y → x = y := by
  rcases x with (⟨i,u|u⟩|⟨⟨u,j⟩,a⟩)|⟨j,a⟩ <;>
    rcases y with (⟨l,v|v⟩|⟨⟨v,m⟩,b⟩)|⟨m,b⟩ <;>
    simp only [label,Label.port.injEq,Label.cable.injEq,Label.pad.injEq,address_inj,
      and_true,and_false,false_implies,Bool.false_eq_true,Bool.true_eq_false] <;>
    intro h <;> try contradiction
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨rfl,e,rfl⟩ := h; rw [Fin.ext e]
  · obtain ⟨e,rfl⟩ := h; rw [Fin.ext e]

def Key.weight : Key → Nat
  | .letter i a => i+a
  | .flag i => i
  | .switch _ => 0

def PinID.weight : PinID → Nat
  | .box i _ | .joint i => i

/-- Sum of the numeric fields; in particular bounds every coordinate. -/
def Label.weight : Label → Nat
  | .port (i,u) _ => i.weight + u.weight
  | .cable (i,u) j a => i.weight + u.weight + j + a
  | .pad i a => i+a

attribute [local instance 2000] instBEqOfDecidableEq

private theorem address_weight (u : A.net.Socket) :
    (address A u).1.weight + (address A u).2.weight ≤
      n+1+q + 2*A.net.formula.vars.length := by
  obtain ⟨i,p⟩ := u
  have h : A.net.size i + 1 ≤ 2*A.net.formula.vars.length := by
    rw [A.net.boxes_at]; exact Nat.mul_le_mul_left _ List.count_le_length
  apply Nat.add_le_add
  · change (key i).weight ≤ _
    rcases i with (⟨j,a⟩|j)|b <;> simp only [key,Key.weight] <;> omega
  · change (pin p).weight ≤ _
    cases p <;> simp only [pin,PinID.weight] <;> omega

theorem label_weight (v) (h : A.vertex v) :
    (label A v).weight ≤ n+1+q + 2*A.net.formula.vars.length + k + 8 := by
  rcases v with (⟨i,u|u⟩|⟨⟨u,j⟩,a⟩)|⟨j,a⟩
  · have := address_weight A ⟨i,u⟩
    simp only [label,Label.weight]; omega
  · have := address_weight A ⟨i,u⟩
    simp only [label,Label.weight]; omega
  · have := address_weight A u
    change a < Blocks.order k at h
    have : a ≤ 6 := by unfold Blocks.order at h; split at h <;> omega
    simp only [label,Label.weight]; omega
  · change a < 8 at h
    simp only [label,Label.weight]; omega

#print axioms label_inj
#print axioms label_weight
end FixedCeiling
end Exchange
