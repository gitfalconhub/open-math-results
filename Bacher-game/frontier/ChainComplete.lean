import ChainCubic
import ShortOffsets

/-!
The full sufficient range. The finite decision is isolated in ShortOffsets.
For compiler-independent variants see ChainFour, ChainLift and ChainCubic.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x b s c d k : ℕ}

theorem checkedShort : ShortFit := by
  intro a k s pa kind above small slow
  exact short_offsets pa kind above small slow

theorem withinChecked (ok : b≤x+2 ∨ 24*b≤x*x ∨ 9600000*b≤x*x*x) : Within x b := by
  by_cases small : b≤x+2
  · exact Or.inl small
  by_cases slow : 24*b≤x*x
  · exact Or.inr (Or.inl ⟨slow,Or.inr checkedShort⟩)
  have big : 5200≤x := by
    by_contra! bad
    have upper := Nat.mul_le_mul_left (x*x) bad.le
    rw [Nat.mul_comm (x*x) 5200] at upper
    omega
  exact Within.cubic big (by omega)

/-- The all-subsets result. Both the common factor and c can be arbitrary
    positive integers. The displayed restriction on x is sufficient. -/
theorem ratioFour_complete (pd : 0<d) (pc : 0<c) (hx : x%2=0)
    (ok : 8*c≤x+2 ∨ 192*c≤x*x ∨ 76800000*c≤x*x*x) :
    Good (members [8*c*d*x,4*d*x,d*x,d]) :=
  ratioFourWithin pd pc hx (withinChecked (by omega))

/-- For these rows and columns, scaling and adjoining the unit preserves
    the outcome of the full position. -/
theorem liftThreeFour_complete (law : IsPSet L) (hx : x%2=0) (side : k=3 ∨ k=4)
    (lo : 7 ≤ s) (ok : s≤x+2 ∨ 24*s≤x*x ∨ 9600000*s≤x*x*x) :
    Q L x (k*x) (s*x) ↔ R L k s :=
  liftThreeFourWithin law hx side lo (withinChecked ok)

theorem three_complete (law : IsPSet L) (hx : x%2=0)
    (lo : 7 ≤ s) (ok : s≤x+2 ∨ 24*s≤x*x ∨ 9600000*s≤x*x*x) :
    Q L x (3*x) (s*x) ↔ s%2=1 :=
  threeOutcome law hx lo (withinChecked ok)

theorem four_complete (law : IsPSet L) (hx : x%2=0)
    (lo : 7 ≤ s) (ok : s≤x+2 ∨ 24*s≤x*x ∨ 9600000*s≤x*x*x) :
    Q L x (4*x) (s*x) ↔ s%8=0 ∨ s%8=2 :=
  fourOutcome law hx lo (withinChecked ok)

#print axioms checkedShort
#print axioms ratioFour_complete
#print axioms liftThreeFour_complete
#print axioms three_complete
#print axioms four_complete
end BCert.Chain
