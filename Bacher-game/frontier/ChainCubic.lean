import ChainLift
import CubicHigh

/-! Purely analytic cubic extension of the two-row game. -/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x b s k c d : ℕ}

theorem Within.cubic (big : 5200≤x) (ok : 9600000*b ≤ x*x*x) :
    Within x b := by
  refine Or.inr (Or.inr ⟨big,?_⟩)
  intro L a k s law eq side ev le beyond
  have cube : x*x*x = 8*(a*a*a) := by rw [eq]; ring
  exact highCubic law side ev beyond (by omega)

theorem liftThreeFour_cubic (law : IsPSet L) (hx : x%2=0)
    (side : k=3 ∨ k=4) (lo : 7 ≤ s)
    (big : 5200≤x) (ok : 9600000*s ≤ x*x*x) :
    Q L x (k*x) (s*x) ↔ R L k s :=
  liftThreeFourWithin law hx side lo (Within.cubic big ok)

theorem ratioFour_cubic (pd : 0<d) (pc : 0<c) (hx : x%2=0)
    (big : 5200≤x) (ok : 76800000*c ≤ x*x*x) :
    Good (members [8*c*d*x,4*d*x,d*x,d]) :=
  ratioFourWithin pd pc hx (Within.cubic big (by omega))

#print axioms Within.cubic
#print axioms liftThreeFour_cubic
#print axioms ratioFour_cubic
end BCert.Chain
