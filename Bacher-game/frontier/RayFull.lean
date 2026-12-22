import RayThird
import RayBridge

namespace BCert.RayProjection
open Single
variable {a b p : ℕ}

/-- The larger member may itself be divisible by three. Only the
    smaller member must avoid three in this exact-period statement. -/
theorem exact_period (ha : 2 ≤ a) (lt : a < b) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) (g : Good (members [b,a])) (many : Unbounded [b,a])
    (no : ¬3 ∣ a) : Period a b p ↔ 2*a*b ∣ p :=
  sharp_coprime (ray_of ha lt even ray) g many no

theorem only_two (ha : 2 ≤ a) (lt : a < b) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) (g : Good (members [b,a])) (many : Unbounded [b,a]) :
    (∀ p, Period a b p ↔ 2*a*b ∣ p) ∨
    (3 ∣ a ∧ ∀ p, Period a b p ↔ (2*a*b)/3 ∣ p) :=
  dichotomy (ray_of ha lt even ray) g many

#print axioms exact_period
#print axioms only_two
end BCert.RayProjection
