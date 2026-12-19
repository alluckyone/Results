import Violations
import Product

namespace Exchange
open CNF

variable {ι F V : Type} {p q : Readout ι}

/-- A changed, fully read variable isolates a nonempty part of the
difference. No assumption about changes on unread variables is needed. -/
theorem isolated (D : V → V → Prop) (piece : Piece D) (zone : V → Option ι)
    (cut : ∀ i, Conflict p q i →
      (∃ u v, D u v ∧ zone u = some i) ∧
      ∀ u v, D u v → (zone u = some i ↔ zone v = some i)) : Compatible p q := by
  intro i j a b
  obtain ⟨⟨u,v,h,e⟩,mono⟩ := cut i a
  obtain ⟨w,z,g,f⟩ := (cut j b).1
  have c := (piece.2 (fun x => zone x = some i) mono u v w z h g).mp e
  exact Option.some.inj (c.symm.trans f)

def Feasible {A : Type} (cost : A → Nat) (step : A → A → Prop) (x y : A) (k : Nat) :=
  Reach (fun a => cost a ≤ k) step x y

def Minimum (P : Nat → Prop) (m : Nat) := P m ∧ ∀ k, P k → m ≤ k

theorem has_min {P : Nat → Prop} {n : Nat} (h : P n) : ∃ k, Minimum P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m,l,p⟩ := e
      exact ih m l p
    · exact ⟨n,h,fun k p => Nat.le_of_not_gt (fun l => e ⟨k,l,p⟩)⟩

variable [DecidableEq ι] {φ : CNF ι} {s B : Nat}

/-- Local inputs to Lemma 11. Each unread variable must occur among
the output ends of the inactive wires, listed with multiplicity. -/
structure Model (φ : CNF ι) (s : Nat) (F : Type) where
  count : F → Nat
  step : F → F → Prop
  read : F → Readout ι
  lift : Bits ι → F
  outs : F → List ι
  blank : ∀ f i, read f i = none → i ∈ outs f
  paid : ∀ f, 1 + s*(outs f).length + 2*forced φ (read f) ≤ count f
  compatible : ∀ a b, step a b → Compatible (read a) (read b)
  reads : ∀ x, Extends (read (lift x)) x
  active : ∀ x, count (lift x) = 1+2*bad φ x
  move : ∀ {x y}, One x y → step (lift x) (lift y)

namespace Model

variable (G : Model φ s F) {x y : Bits ι} {k ρ π : Nat}

theorem charges (bound : ∀ i, (vars φ).count i ≤ B) (f : F) (e : Extends (G.read f) x) :
    bad φ x ≤ forced φ (G.read f) + B*(G.outs f).length := by
  refine Nat.le_trans (completion_cost φ e).2 (Nat.add_le_add_left ?_ _)
  apply cover _ _ _ bound
  intro i h
  exact G.blank f i (by simpa using h)

private theorem scaled {a q b c : Nat} (cost : b ≤ a+B*q)
    (paid : 1+s*q+2*a ≤ c) : min (2*B) s * b ≤ B*(c-1) := by
  calc
    _ ≤ min (2*B) s * (a+B*q) := Nat.mul_le_mul_left _ cost
    _ = min (2*B) s*a + min (2*B) s*B*q := by rw [Nat.mul_add,Nat.mul_assoc _ B q]
    _ ≤ 2*B*a + s*B*q := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)))
    _ = B*(s*q+2*a) := by
      rw [Nat.mul_add,Nat.mul_comm 2 B,Nat.mul_comm s B,Nat.mul_assoc,Nat.mul_assoc,Nat.add_comm]
    _ ≤ B*(c-1) := Nat.mul_le_mul_left _ (by omega)

theorem project (fin : FiniteSites ι) (bound : ∀ i, (vars φ).count i ≤ B)
    (pos : 0 < B) (depth : 0 < s)
    (p : Feasible G.count G.step (G.lift x) (G.lift y) k) :
    Feasible (bad φ) One x y (B*(k-1)/min (2*B) s) := by
  obtain ⟨n,w⟩ := p
  refine transport fin G.read ?_ G.compatible w (G.reads x) (G.reads y)
  intro f h z e
  apply (Nat.le_div_iff_mul_le (by omega : 0 < min (2*B) s)).mpr
  rw [Nat.mul_comm]
  exact scaled (G.charges bound _ e) (Nat.le_trans (G.paid f) h)

omit [DecidableEq ι] in
theorem realize (p : Feasible (bad φ) One x y k) :
    Feasible G.count G.step (G.lift x) (G.lift y) (1+2*k) := by
  obtain ⟨n,w⟩ := p
  exact ⟨n,w.lift G.lift (fun a h => by rw [G.active]; omega) G.move⟩

/-- Cross-multiplied form of the rational bound. -/
theorem sandwich (fin : FiniteSites ι) (bound : ∀ i, (vars φ).count i ≤ B)
    (pos : 0 < B) (depth : 0 < s) (lo : Minimum (Feasible (bad φ) One x y) ρ)
    (hi : Minimum (Feasible G.count G.step (G.lift x) (G.lift y)) π) :
    B + min (2*B) s * ρ ≤ B*π ∧ π ≤ 1+2*ρ := by
  refine ⟨?_,hi.2 _ (G.realize lo.1)⟩
  have l := (Nat.le_div_iff_mul_le (by omega : 0 < min (2*B) s)).mp
    (lo.2 _ (G.project fin bound pos depth hi.1))
  obtain ⟨_,w⟩ := hi.1
  have h := w.start
  change G.count (G.lift x) ≤ π at h
  rw [G.active] at h
  rw [Nat.mul_comm ρ, Nat.mul_sub, Nat.mul_one] at l
  have b := Nat.mul_le_mul_left B (show 1 ≤ π by omega)
  rw [Nat.mul_one] at b
  omega

theorem exact_peak (fin : FiniteSites ι) (bound : ∀ i, (vars φ).count i ≤ B)
    (pos : 0 < B) (depth : 2*B ≤ s) (lo : Minimum (Feasible (bad φ) One x y) ρ) :
    Minimum (Feasible G.count G.step (G.lift x) (G.lift y)) (1+2*ρ) := by
  obtain ⟨m,p⟩ := has_min (G.realize lo.1)
  obtain ⟨a,b⟩ := G.sandwich fin bound pos (by omega) lo p
  rw [Nat.min_eq_left depth,Nat.mul_comm 2 B,Nat.mul_assoc] at a
  have l : 1+2*ρ ≤ m := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add,Nat.mul_one]; exact a) pos
  rwa [Nat.le_antisymm l b]

#print axioms Exchange.isolated
#print axioms charges
#print axioms project
#print axioms sandwich
#print axioms exact_peak

end Model
end Exchange
