import UpperBandGuards
namespace Toeplitz166

def gapCutoff (negative : Bool) : Nat := if negative then 3 else 4

-- t=u*e+tau; i=floor(u/2)+1 is the only potential cluster.
-- For r=+3, A is even and N=A/2-1.
-- For r=-3, A is odd and N=(A+1)/2-1.
theorem gap_index_cutoff (A u V : Nat) (negative : Bool)
    (hA : A = u + V + 1)
    (hp : A % 2 = if negative then 1 else 0) :
    (u / 2 + 1 ≤ (A + (if negative then 1 else 0)) / 2 - 2
      ↔ gapCutoff negative ≤ V) := by
  cases negative <;> simp_all [gapCutoff] <;> omega

def gapDistance (e u tau : Nat) : Nat :=
  if u % 2 = 1 then tau else e - tau

def gapComplement (e u tau : Nat) : Nat :=
  if u % 2 = 1 then e - tau else tau

def gapAt (e u V tau : Nat) (negative : Bool) : Prop :=
  gapCutoff negative ≤ V ∧
    ((5 ≤ gapComplement e u tau ∧
        gapDistance e u tau % 6 = (9 - e % 6) % 6) ∨
     ((u % 2 = 0) = (negative = true) ∧
        gapDistance e u tau = (e - 3) % 6))

def clusterY (e u tau : Nat) : Int :=
  if u % 2 = 1 then (tau : Int) else (tau : Int) - e

theorem cluster_y_decomposition (e u tau : Nat) :
    ((u * e + tau : Nat) : Int) =
      ((2 * (u / 2 + 1) - 1 : Nat) : Int) * (e : Int) + clusterY e u tau := by
  have h : u = 2 * (u / 2) + u % 2 := by omega
  have hprod : u * e = (2 * (u / 2)) * e + (u % 2) * e := by
    rw [← Nat.add_mul, ← h]
  have hidx : 2 * (u / 2 + 1) - 1 = 2 * (u / 2) + 1 := by omega
  have h01 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rw [hidx, hprod]
  simp only [Int.ofNat_add, Int.ofNat_mul]
  rw [Int.add_mul]
  rcases h01 with h0 | h1
  · simp [clusterY, h0] <;> omega
  · simp [clusterY, h1] <;> omega

theorem gap_distance_abs (e u tau : Nat) (ht : tau ≤ e) :
    (clusterY e u tau).natAbs = gapDistance e u tau := by
  unfold clusterY gapDistance
  split <;> omega

theorem gap_complement_abs (e u tau : Nat) (ht : tau ≤ e) :
    e - (clusterY e u tau).natAbs = gapComplement e u tau := by
  rw [gap_distance_abs e u tau ht]
  unfold gapDistance gapComplement
  split <;> omega

-- The statement uses the literal cluster index, absolute value and signed
-- extra point from the paper, not a second definition of the clipped rule.
theorem gap_formula_matches (A e u V tau : Nat) (negative : Bool)
    (hA : A = u + V + 1)
    (hp : A % 2 = if negative then 1 else 0)
    (he : 7 ≤ e) (ht : tau < e) (hm : e % 6 = 2 ∨ e % 6 = 4) :
    ((u / 2 + 1 ≤ (A + (if negative then 1 else 0)) / 2 - 2) ∧
      (((clusterY e u tau).natAbs ≤ e - 5 ∧
        ((clusterY e u tau).natAbs : Int) % 6 = (3 - (e : Int)) % 6) ∨
       clusterY e u tau = (if negative then -1 else 1) * (((e - 3) % 6 : Nat) : Int))) ↔
      gapAt e u V tau negative := by
  rw [gap_index_cutoff A u V negative hA hp]
  unfold gapAt
  have hx : (e - 3) % 6 ≠ 0 := by omega
  have hd := gap_distance_abs e u tau (by omega)
  have hc := gap_complement_abs e u tau (by omega)
  unfold gapDistance gapComplement clusterY at *
  cases negative <;> by_cases hu : u % 2 = 1 <;> simp_all <;> omega

theorem stable_eq_small {x y z : Nat} (h : GuardStable x y)
    (hz : z ≤ 11) : (x = z ↔ y = z) := by
  unfold GuardStable at h
  omega

theorem clipEven_cutoff (V : Nat) (negative : Bool) :
    (gapCutoff negative ≤ V ↔ gapCutoff negative ≤ clipEven V) := by
  unfold clipEven gapCutoff
  cases negative <;> simp <;> split <;> omega

theorem gap_stable {e e' u u' V V' tau tau' : Nat} (negative : Bool)
    (he : e % 6 = e' % 6) (hu : u % 2 = u' % 2)
    (he7 : 7 ≤ e) (he7' : 7 ≤ e')
    (ht : tau % 6 = tau' % 6)
    (hle : tau ≤ e) (hle' : tau' ≤ e')
    (st : GuardStable tau tau')
    (sc : GuardStable (e - tau) (e' - tau'))
    (hv : gapCutoff negative ≤ V ↔ gapCutoff negative ≤ V') :
    (gapAt e u V tau negative ↔ gapAt e' u' V' tau' negative) := by
  have hcmod : (e - tau) % 6 = (e' - tau') % 6 := by omega
  have hex : (e - 3) % 6 = (e' - 3) % 6 := by omega
  have hx : (e' - 3) % 6 ≤ 11 := by omega
  unfold gapAt gapDistance gapComplement
  rw [hu, he, hex, hv]
  split
  · simp only [if_pos, if_neg] at *
    rw [ht, stable_ge sc (by decide : 5 ≤ 11), stable_eq_small st hx]
  · simp only [if_pos, if_neg] at *
    rw [hcmod, stable_ge st (by decide : 5 ≤ 11), stable_eq_small sc hx]

theorem clipped_gap_from_arcs (left right : List Nat) (u V : Nat)
    (negative : Bool) (h : 7 ≤ left.sum + right.sum)
    (h' : 7 ≤ (left.map clipArc).sum + (right.map clipArc).sum) :
    gapAt (left.sum + right.sum) u V left.sum negative ↔
      gapAt ((left.map clipArc).sum + (right.map clipArc).sum)
        (clipEven u) (clipEven V) (left.map clipArc).sum negative := by
  have hlmod := clipSum_mod left
  have hrmod := clipSum_mod right
  apply gap_stable negative
  · omega
  · exact (clipEven_mod u).symm
  · exact h
  · exact h'
  · exact hlmod.symm
  · omega
  · omega
  · exact clipSum_stable left
  · have h1 : left.sum + right.sum - left.sum = right.sum := by omega
    have h2 : (left.map clipArc).sum + (right.map clipArc).sum -
        (left.map clipArc).sum = (right.map clipArc).sum := by omega
    rw [h1,h2]
    exact clipSum_stable right
  · exact clipEven_cutoff V negative

end Toeplitz166

#print axioms Toeplitz166.gap_index_cutoff
#print axioms Toeplitz166.cluster_y_decomposition
#print axioms Toeplitz166.gap_distance_abs
#print axioms Toeplitz166.gap_complement_abs
#print axioms Toeplitz166.gap_formula_matches
#print axioms Toeplitz166.stable_eq_small
#print axioms Toeplitz166.clipEven_cutoff
#print axioms Toeplitz166.gap_stable
#print axioms Toeplitz166.clipped_gap_from_arcs
