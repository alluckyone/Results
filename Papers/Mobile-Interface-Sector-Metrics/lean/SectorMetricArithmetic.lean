import Lean

namespace SectorMetricAudit
-- Arithmetic reductions used in the written graph proof.
theorem three_block_bound (a b c : Nat)
    (ha : 11 <= a) (hb : 12 <= b) (hc : 11 <= c) :
    138 <= 4 * (a+b+c) + 2 := by omega

theorem opposite_hub_three_block_bound (a b c : Nat)
    (ha : 11 <= a) (hb : 15 <= b) (hc : 11 <= c) :
    150 <= 4 * (a+b+c) + 2 := by omega

theorem alternating_chain_bound (n k : Nat)
    (hn : 2 <= n) (hk : 22 + 15*(n-2) <= k) :
    60*n-30 <= 4*k+2 := by omega

theorem saving_component (v m c : Nat)
    (hm : m <= v) (hc : v <= c+1) (hs : c < m) :
    m = v ∧ c+1 = v := by omega

end SectorMetricAudit

#print axioms SectorMetricAudit.three_block_bound
#print axioms SectorMetricAudit.opposite_hub_three_block_bound
#print axioms SectorMetricAudit.alternating_chain_bound
#print axioms SectorMetricAudit.saving_component
