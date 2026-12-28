import Std.Tactic

namespace Toeplitz166

-- A shortened arc is already beyond every cutoff in the missing-cover table.
def GuardStable (x y : Nat) : Prop :=
  x = y ∨ (11 < x ∧ 11 < y)

theorem stable_refl (x : Nat) : GuardStable x x := Or.inl rfl

theorem stable_ge {x y k : Nat} (h : GuardStable x y) (hk : k ≤ 11) :
    (k ≤ x ↔ k ≤ y) := by
  unfold GuardStable at h
  omega

theorem stable_add {x x' y y' : Nat}
    (hx : GuardStable x x') (hy : GuardStable y y') :
    GuardStable (x + y) (x' + y') := by
  unfold GuardStable at *
  omega

def clipArc (x : Nat) : Nat :=
  if x < 30 then x else 24 + (x - 24) % 6

theorem clipArc_stable (x : Nat) : GuardStable x (clipArc x) := by
  unfold clipArc GuardStable
  split <;> omega

theorem clipArc_mod (x : Nat) : clipArc x % 6 = x % 6 := by
  unfold clipArc
  split <;> omega

def clipEven (x : Nat) : Nat :=
  if x < 10 then x else 8 + (x - 8) % 2

theorem clipEven_mod (x : Nat) : clipEven x % 2 = x % 2 := by
  unfold clipEven
  split <;> omega

def first (e x : Nat) : Prop :=
  if e % 6 = 2 then
    (3 ≤ x ∧ x % 6 = 3) ∨ (8 ≤ x ∧ x % 6 = 2)
  else
    (3 ≤ x ∧ x % 6 = 3) ∨ (4 ≤ x ∧ x % 6 = 4)

-- Write the upper endpoints as complementary lengths, avoiding subtraction
-- at the lower endpoint in Nat.
def second (e z : Nat) : Prop :=
  if e % 6 = 2 then
    (6 ≤ z ∧ 8 ≤ e - z ∧ z % 6 = 0) ∨
    (11 ≤ z ∧ 3 ≤ e - z ∧ z % 6 = 5)
  else
    (6 ≤ z ∧ 4 ≤ e - z ∧ z % 6 = 0) ∨
    (7 ≤ z ∧ 3 ≤ e - z ∧ z % 6 = 1)

-- Literal upper endpoints from the written table, independently matched to
-- the complementary-length form used in the proof.
def secondLiteral (e z : Nat) : Prop :=
  if e % 6 = 2 then
    (6 ≤ z ∧ z ≤ e - 8 ∧ z % 6 = 0) ∨
    (11 ≤ z ∧ z ≤ e - 3 ∧ z % 6 = 5)
  else
    (6 ≤ z ∧ z ≤ e - 4 ∧ z % 6 = 0) ∨
    (7 ≤ z ∧ z ≤ e - 3 ∧ z % 6 = 1)

theorem second_matches_literal (e z : Nat) :
    (second e z ↔ secondLiteral e z) := by
  unfold second secondLiteral
  split <;> omega

theorem first_stable {e e' x x' : Nat}
    (he : e % 6 = e' % 6) (hx : x % 6 = x' % 6)
    (hs : GuardStable x x') :
    (first e x ↔ first e' x') := by
  unfold first GuardStable at *
  rw [he, hx]
  split <;> omega

theorem second_stable {e e' z z' : Nat}
    (he : e % 6 = e' % 6) (hz : z % 6 = z' % 6)
    (hs : GuardStable z z') (hc : GuardStable (e - z) (e' - z')) :
    (second e z ↔ second e' z') := by
  unfold second GuardStable at *
  rw [he, hz]
  split <;> omega

-- The case-split coordinate from the signed reduction. The Boolean second
-- branch represents w = e + z; otherwise the coordinate is w itself.
def coordinate (e u tau : Nat) (negative : Bool) : Bool × Nat :=
  if tau = 0 then
    (false, if u % 2 = 0 then 0 else e)
  else if negative then
    (u % 2 = 0, e - tau)
  else
    (u % 2 = 1, tau)

def missingAt (e u tau : Nat) (negative : Bool) : Prop :=
  let p := coordinate e u tau negative
  if p.1 then second e p.2 else first e p.2

-- The twin has the same marked-point residues and zero-status. Each guard
-- compares a sum of marked arcs to a threshold <= 11.
theorem missingAt_stable {e e' u u' tau tau' : Nat} (negative : Bool)
    (he : e % 6 = e' % 6) (hu : u % 2 = u' % 2)
    (ht : tau % 6 = tau' % 6) (hz : tau = 0 ↔ tau' = 0)
    (hTau : tau ≤ e) (hTau' : tau' ≤ e')
    (se : GuardStable e e')
    (st : GuardStable tau tau')
    (sc : GuardStable (e - tau) (e' - tau')) :
    (missingAt e u tau negative ↔ missingAt e' u' tau' negative) := by
  have hc : (e - tau) % 6 = (e' - tau') % 6 := by omega
  have hback : GuardStable (e - (e - tau)) (e' - (e' - tau')) := by
    have h1 : e - (e - tau) = tau := by omega
    have h2 : e' - (e' - tau') = tau' := by omega
    simpa [h1,h2] using st
  unfold missingAt coordinate
  by_cases h0 : tau = 0
  · have h0' := hz.mp h0
    simp only [h0, h0', if_true, Bool.false_eq_true, Prod.fst, Prod.snd, if_false]
    rw [hu]
    split
    · exact first_stable he rfl (stable_refl 0)
    · exact first_stable he he se
  · have h0' : tau' ≠ 0 := fun h => h0 (hz.mpr h)
    cases negative
    · simp only [h0, h0', if_false, Bool.false_eq_true, Prod.fst, Prod.snd]
      rw [hu]
      split
      · exact second_stable he ht st sc
      · exact first_stable he ht st
    · simp only [h0, h0', if_false, if_true, Prod.fst, Prod.snd]
      rw [hu]
      split
      · exact second_stable he hc sc hback
      · exact first_stable he hc sc

-- Exact modulo-2e reduction of the stated coordinate t = u*e+tau.
theorem residue_formula {e u tau : Nat} (ht : tau < e) :
    (u * e + tau) % (2 * e) = (u % 2) * e + tau := by
  have hu := Nat.mod_add_div u 2
  have hprod : u * e + tau = (u % 2) * e + tau + (2 * e) * (u / 2) := by
    calc
      u * e + tau = (u % 2 + 2 * (u / 2)) * e + tau := by rw [hu]
      _ = (u % 2) * e + tau + (2 * e) * (u / 2) := by
        rw [Nat.add_mul, Nat.mul_assoc 2 (u / 2) e,
          Nat.mul_comm (u / 2) e, ← Nat.mul_assoc 2 e (u / 2)]
        omega
  rw [hprod, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h01 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · simp [h0]; omega
  · simp [h1]; omega

def signedResidue (e u tau : Nat) (negative : Bool) : Nat :=
  let x := (u * e + tau) % (2 * e)
  if negative then (if x = 0 then 0 else 2 * e - x) else x

def missingTable (e w : Nat) : Prop :=
  if w ≤ e then first e w else second e (w-e)

theorem table_matches_coordinates {e u tau : Nat} (negative : Bool)
    (ht : tau < e) :
    (missingTable e (signedResidue e u tau negative) ↔ missingAt e u tau negative) := by
  have hres := residue_formula (u := u) ht
  have h01 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  unfold missingTable signedResidue missingAt coordinate
  rw [hres]
  rcases h01 with h | h <;> rw [h] <;> cases negative <;> by_cases hz : tau = 0
  all_goals simp [hz]
  · intro hbad; omega
  · have hle : ¬ 2 * e - tau ≤ e := by omega
    have hv : 2 * e - tau - e = e - tau := by omega
    simp [hle,hv]
  · have hle : ¬ e + tau ≤ e := by omega
    have hv : e + tau - e = tau := by omega
    simp [hle,hv]
  · have he0 : e ≠ 0 := by omega
    have hv : 2 * e - e = e := by omega
    simp [he0,hv]
  · have hle : 2 * e - (e + tau) ≤ e := by omega
    have hv : 2 * e - (e + tau) = e - tau := by omega
    simp [hle,hv]

-- This statement is the exact table in signed-residue form, with the
-- hypotheses provided by the prior paper twin construction.
theorem missingTable_stable {e e' u u' tau tau' : Nat} (negative : Bool)
    (he : e % 6 = e' % 6) (hu : u % 2 = u' % 2)
    (ht : tau % 6 = tau' % 6) (hz : tau = 0 ↔ tau' = 0)
    (hTau : tau < e) (hTau' : tau' < e')
    (se : GuardStable e e')
    (st : GuardStable tau tau')
    (sc : GuardStable (e - tau) (e' - tau')) :
    (missingTable e (signedResidue e u tau negative) ↔
      missingTable e' (signedResidue e' u' tau' negative)) := by
  rw [table_matches_coordinates negative hTau, table_matches_coordinates negative hTau']
  exact missingAt_stable negative he hu ht hz (Nat.le_of_lt hTau) (Nat.le_of_lt hTau') se st sc


-- Arbitrary partitions of the marked arcs before and after tau. This avoids
-- treating the finite twin audit as proof of threshold preservation.
theorem clipSum_stable (xs : List Nat) :
    GuardStable xs.sum (xs.map clipArc).sum := by
  induction xs with
  | nil => exact stable_refl 0
  | cons x xs ih =>
    simpa using stable_add (clipArc_stable x) ih

theorem clipSum_mod (xs : List Nat) :
    (xs.map clipArc).sum % 6 = xs.sum % 6 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := clipArc_mod x
    omega

theorem clipSum_zero (xs : List Nat) :
    (xs.map clipArc).sum = 0 ↔ xs.sum = 0 := by
  have hs := clipSum_stable xs
  unfold GuardStable at hs
  omega

theorem clipped_missing_from_arcs (left right : List Nat) (u : Nat)
    (negative : Bool) (hr : 0 < right.sum) :
    let e := left.sum + right.sum
    let tau := left.sum
    let e' := (left.map clipArc).sum + (right.map clipArc).sum
    let tau' := (left.map clipArc).sum
    missingTable e (signedResidue e u tau negative) ↔
      missingTable e' (signedResidue e' (clipEven u) tau' negative) := by
  dsimp
  have hlmod := clipSum_mod left
  have hrmod := clipSum_mod right
  have hrpos : 0 < (right.map clipArc).sum := by
    have h := clipSum_zero right
    omega
  apply missingTable_stable negative
  · omega
  · exact (clipEven_mod u).symm
  · exact hlmod.symm
  · exact (clipSum_zero left).symm
  · omega
  · omega
  · exact stable_add (clipSum_stable left) (clipSum_stable right)
  · exact clipSum_stable left
  · have h1 : left.sum + right.sum - left.sum = right.sum := by omega
    have h2 : (left.map clipArc).sum + (right.map clipArc).sum -
        (left.map clipArc).sum = (right.map clipArc).sum := by omega
    rw [h1,h2]
    exact clipSum_stable right

end Toeplitz166

#print axioms Toeplitz166.clipArc_stable
#print axioms Toeplitz166.clipArc_mod
#print axioms Toeplitz166.clipEven_mod
#print axioms Toeplitz166.first_stable
#print axioms Toeplitz166.second_stable
#print axioms Toeplitz166.missingAt_stable

#print axioms Toeplitz166.residue_formula
#print axioms Toeplitz166.table_matches_coordinates
#print axioms Toeplitz166.missingTable_stable

#print axioms Toeplitz166.clipSum_stable
#print axioms Toeplitz166.clipSum_mod
#print axioms Toeplitz166.clipSum_zero
#print axioms Toeplitz166.clipped_missing_from_arcs

#print axioms Toeplitz166.second_matches_literal
