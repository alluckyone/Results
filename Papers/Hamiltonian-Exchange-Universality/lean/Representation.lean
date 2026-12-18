import Options
import Blocks
import Violations

namespace Exchange
namespace Blocks

/- A certificate for `Piece`, not just the result of computing the
number of components. A six-cycle needs at most two intervening edges. -/
private def touch (a b : Edge) :=
  a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

private def via (es : Edges) (a b : Edge) : Nat → Bool
  | 0 => touch a b
  | k+1 => es.any fun e => touch a e && via es e b k

private theorem propagate {es : Edges} {U : Nat → Prop}
    (mono : ∀ u v, (u,v) ∈ es → (U u ↔ U v)) {a b : Edge} (ha : a ∈ es) (hb : b ∈ es)
    {n : Nat} (h : via es a b n = true) : U a.1 ↔ U b.1 := by
  have meet (x y : Edge) (hx : x ∈ es) (hy : y ∈ es) (t : touch x y) : U x.1 ↔ U y.1 := by
    have p := mono x.1 x.2 hx
    have q := mono y.1 y.2 hy
    simp [touch] at t
    rcases t with ((e|e)|e)|e
    · rw [e]
    · rw [e,q]
    · rw [p,e]
    · rw [p,e,q]
  induction n generalizing a with
  | zero => exact meet a b ha hb h
  | succ n ih =>
    obtain ⟨e,he,c⟩ := List.any_eq_true.mp h
    obtain ⟨m,g⟩ := Bool.and_eq_true _ _ |>.mp c
    exact (meet a e ha he m).trans (ih he g)

def path (i : Fin 4) := (table true true).get ⟨i.val,by rw [active.1]; exact i.isLt⟩
def changes (i j : Fin 4) := diff (path i) (path j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate :
    (∀ i, changes i i = []) ∧ ∀ i j, i ≠ j → changes i j ≠ [] ∧
      (changes i j).all (fun a => (changes i j).all fun b => via (changes i j) a b 2) = true := by
  decide

private theorem one_block {i j : Fin 4} (h : i ≠ j) :
    Piece (fun u v => (u,v) ∈ changes i j) := by
  obtain ⟨ne,join⟩ := certificate.2 i j h
  refine ⟨?_,fun U m a b c d p q => propagate (n := 2) (a := (a,b)) (b := (c,d)) m p q ?_⟩
  · let e := (changes i j).head ne
    exact ⟨e.1,e.2,List.head_mem ne⟩
  · exact List.all_eq_true.mp (List.all_eq_true.mp join _ p) _ q

variable {κ : Type}

def cables (x y : κ → Fin 4) (u v : κ × Nat) :=
  u.1 = v.1 ∧ (u.2,v.2) ∈ changes (x u.1) (y u.1)

private theorem used (x y : κ → Fin 4) (i : κ) :
    x i ≠ y i ↔ ∃ u v, part (cables x y) Prod.fst i u v := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := (one_block h).1
    exact ⟨(i,a),(i,b),⟨rfl,e⟩,rfl⟩
  · rintro ⟨⟨j,a⟩,⟨k,b⟩,⟨_,e⟩,rfl⟩ h
    simp only [h,certificate.1,List.not_mem_nil] at e

theorem unchanged (x y : κ → Fin 4) : (∀ u v, ¬cables x y u v) ↔ x = y := by
  constructor
  · intro h
    funext i
    apply Classical.byContradiction
    intro e
    obtain ⟨u,v,b,_⟩ := (used x y i).mp e
    exact h _ _ b
  · rintro rfl; simp [cables,certificate.1]

theorem exchange (x y : κ → Fin 4) : Piece (cables x y) ↔ One x y := by
  apply one_piece _ Prod.fst _ _ (fun _ _ h => h.1) (used x y)
  intro i d
  refine ⟨(used x y i).mp d,?_⟩
  intro U h
  have same := (one_block d).2 (fun v => U (i,v))
    (fun a b e => h (i,a) (i,b) ⟨⟨rfl,e⟩,rfl⟩)
  rintro ⟨j,a⟩ ⟨k,b⟩ ⟨l,c⟩ ⟨m,e⟩ ⟨⟨u,p⟩,s⟩ ⟨⟨v,q⟩,t⟩
  simp only at u s v t
  subst k m j l
  exact same a b c e p q

end Blocks

variable {V W ι κ : Type}

def apart (D : V → V → Prop) (E : W → W → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl u, .inl v => D u v
  | .inr u, .inr v => E u v
  | _, _ => False

theorem apart_iff (D : V → V → Prop) (E : W → W → Prop) :
    Piece (apart D E) ↔
      (Piece D ∧ ∀ u v, ¬E u v) ∨ ((∀ u v, ¬D u v) ∧ Piece E) := by
  constructor
  · rintro ⟨nonempty,h⟩
    have cut := h (Sum.elim (fun _ => True) (fun _ => False)) (by
      rintro (a|a) (b|b) <;> simp [apart])
    rcases nonempty with ⟨a|a,b|b,g⟩ <;> simp only [apart] at g <;> try contradiction
    · refine .inl ⟨⟨⟨a,b,g⟩,?_⟩,fun c d e => ?_⟩
      · intro U m i j k l
        exact h (Sum.elim U (fun _ => False)) (by
          rintro (u|u) (v|v) <;> simp [apart] <;> exact m _ _) (.inl i) (.inl j) (.inl k) (.inl l)
      · exact (cut (.inl a) (.inl b) (.inr c) (.inr d) g e).mp trivial
    · refine .inr ⟨fun c d e => ?_,⟨⟨a,b,g⟩,?_⟩⟩
      · exact (cut (.inr a) (.inr b) (.inl c) (.inl d) g e).mpr trivial
      · intro U m i j k l
        exact h (Sum.elim (fun _ => False) U) (by
          rintro (u|u) (v|v) <;> simp [apart] <;> exact m _ _) (.inr i) (.inr j) (.inr k) (.inr l)
  · rintro (⟨⟨⟨a,b,e⟩,p⟩,none⟩|⟨none,⟨⟨a,b,e⟩,p⟩⟩)
    · refine ⟨⟨.inl a,.inl b,e⟩,?_⟩
      intro U h
      have q := p (fun x => U (.inl x)) (fun x y => h (.inl x) (.inl y))
      rintro (i|i) (j|j) (k|k) (l|l) <;> simp [apart,none]
      exact q _ _ _ _
    · refine ⟨⟨.inr a,.inr b,e⟩,?_⟩
      intro U h
      have q := p (fun x => U (.inr x)) (fun x y => h (.inr x) (.inr y))
      rintro (i|i) (j|j) (k|k) (l|l) <;> simp [apart,none]
      exact q _ _ _ _

abbrev Active (ι κ : Type) := Bits ι × (κ → Fin 4)
variable {size : ι → Nat} (signs : ∀ i, Options.Signs (size i))

/-- In the active sector the common connectors cancel. The remaining
edges really are the fused options and the differences of table paths. -/
def exchange (x y : Active ι κ) :=
  Piece (apart (Options.difference signs x.1 y.1) (Blocks.cables x.2 y.2))

theorem cartesian : (exchange signs : Active ι κ → _ → _) = Cart One One := by
  funext x y
  apply propext
  rw [exchange,apart_iff,Options.exchange,Options.unchanged,Blocks.exchange,Blocks.unchanged]
  rfl

/-- The remaining count hypothesis identifies the binary edge-constant
labellings with those of the spliced clause network. No adjacency or
distance hypothesis is used. The empty block index gives the subcubic case. -/
theorem representation (φ : CNF ι) (count : Active ι κ → Nat)
    (contract : ∀ z, 2^count z =
      Circuits.colourings false (φ.boxes z.1) + Circuits.colourings true (φ.boxes z.1))
    (k : Nat) (hk : 1 ≤ k) (x y : Bits ι) (b : κ → Fin 4) (m : Nat) :
    Within (fun z => count z ≤ k) (exchange signs) (x,b) (y,b) m ↔
      Within (fun a => φ.bad a ≤ (k-1)/2) One x y m := by
  rw [cartesian]
  apply isometry
  · intro z h
    rw [CNF.circuit_count (contract z)] at h
    exact (threshold hk).mp h
  · intro a h
    rw [CNF.circuit_count (contract (a,b))]
    exact (threshold hk).mpr h

#print axioms Blocks.exchange
#print axioms apart_iff
#print axioms cartesian
#print axioms representation

end Exchange
