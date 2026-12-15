import ToeplitzMidpoint
namespace ToeplitzSquareGeometry
open ToeplitzMidpoint

/-- A cut constraint depends on the two prefix labels at the inverse edge image. -/
def Affected (n a b u x y : Int) : Prop :=
  FiniteEdge n a b x y ∧ (u=x ∨ u=y-(a+b))

/-- The affected original edges are exactly the four sides of the ordinary
non-wraparound square based at an internal prefix label. -/
theorem square_support (n a b u x y : Int) (ha : 0<a) (hab : a<b)
    (hu : 0≤u) (hn : u<n-(a+b)) :
    Affected n a b u x y ↔
      (x=u ∧ y=u+a) ∨ (x=u ∧ y=u+b) ∨
      (x=u+a ∧ y=u+(a+b)) ∨ (x=u+b ∧ y=u+(a+b)) := by
  unfold Affected FiniteEdge
  omega

/-- Lengths on consecutive sides alternate; parallel sides have equal length. -/
theorem square_lengths (a b u : Int) :
    (u+a)-u=a ∧ (u+(a+b))-(u+b)=a ∧
    (u+b)-u=b ∧ (u+(a+b))-(u+a)=b := by omega

#print axioms square_support
#print axioms square_lengths
end ToeplitzSquareGeometry
