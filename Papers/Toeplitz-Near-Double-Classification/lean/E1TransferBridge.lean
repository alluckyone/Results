import E1Classification
import E1Transfer

open E1Classification E1Transfer

/-- The executable verdict rule has exactly the paper's two predicates.
The two predicates are disjoint, and result zero means neither. -/
theorem verdict_rule_bridge (q j t u : Nat) :
    (expected q j t u = 2 ↔ tableHam q j t u) ∧
    (expected q j t u = 1 ↔ tableGap q j t u) := by
  by_cases hq1 : q=1
  · subst q
    by_cases hj0 : j=0 <;> by_cases ht0 : t=0 <;> simp [expected,tableHam,tableGap,hj0,ht0]
  · by_cases hq2 : q=2
    · subst q
      by_cases hj0 : j=0
      · subst j
        by_cases h : t=0 ∨ t=2 ∨ u=0
        · have hh : (decide (t=0) || decide (t=2) || decide (u=0)) = true := by simp; omega
          simp [expected, tableHam, tableGap,h,hh]; omega
        · have hh : (decide (t=0) || decide (t=2) || decide (u=0)) = false := by simp; omega
          by_cases hp : t%2=1 <;> simp [expected,tableHam,tableGap,h,hh,hp] <;> omega
      · by_cases hj1 : j=1
        · subst j
          by_cases h : t%2=1 ∨ u=1
          · have hh : (decide (t%2=1) || decide (u=1)) = true := by simp; omega
            simp [expected,tableHam,tableGap,h,hh]; omega
          · have hh : (decide (t%2=1) || decide (u=1)) = false := by simp; omega
            by_cases hp : u%2=1 <;> simp [expected,tableHam,tableGap,h,hh,hp] <;> omega
        · by_cases ht : t%2=0 <;> by_cases hu : u%2=0 <;> simp [expected,tableHam,tableGap,hj0,hj1,ht,hu]
    · by_cases hq3 : q=3
      · subst q
        by_cases hj1 : j=1
        · by_cases ht : t%2=1 <;> by_cases hu : u%2=1 <;> simp [expected,tableHam,tableGap,hj1,ht,hu]
        · by_cases ht : t%2=0 <;> by_cases hu : u%2=0 <;> simp [expected,tableHam,tableGap,hj1,ht,hu]
      · by_cases ht : t%2=0 <;> by_cases hu : u%2=0 <;> simp [expected,tableHam,tableGap,hq1,hq2,hq3,ht,hu]

#print axioms verdict_rule_bridge
