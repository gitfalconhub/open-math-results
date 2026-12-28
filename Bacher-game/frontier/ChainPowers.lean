import PowerHigh
import ChainLift

/-!
The scale threshold depends on the exponent and middle ratio.
Only rows 3 and 4 receive a complete game classification.
-/
namespace BCert.Chain
open Magnify

/-- A threshold for ruling out the top-minus-one move at any fixed ratio. -/
theorem powerOpening (k e : ℕ) (hk : 2≤k) :
    ∃ X : ℕ, ∀ {x s : ℕ} {L : Set Pos}, IsPSet L → X ≤ x → x%2=0 →
      2*k ≤ s → margin k + k ≤ s → s ≤ x^e → (s-k)%2=0 →
      ¬Q L x (k*x) (s*x-1) := by
  have room : 0 < k*(2*k+1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨D,_,hit⟩ := Poly.polynomial_window room e
  have cover : Covers (k*(2*k+1)) e D := @hit
  refine ⟨2*(D*2^e+2*k*(2*k+1)+6*(margin k+1)+1),?_⟩
  intro x s L law big ex twice low upper ev
  let a:=x/2
  have eq : x=2*a := by unfold a;omega
  have pa : 1≤a := by omega
  have square : a ≤ a*a := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a pa
  rw [eq] at upper ⊢
  exact highPolynomial law hk cover le_rfl (by omega) (by omega) low (by omega)
    upper twice ev

/-- One scale threshold serves every column up to the chosen power. -/
theorem withinPower (e : ℕ) :
    ∃ X : ℕ, 5200≤X ∧ ∀ x : ℕ, X ≤ x → Within x (x^e) := by
  obtain ⟨m,three⟩ := powerOpening 3 e (by decide)
  obtain ⟨n,four⟩ := powerOpening 4 e (by decide)
  refine ⟨5200+m+n,by omega,?_⟩
  intro x high
  refine Or.inr (Or.inr ⟨by omega,?_⟩)
  intro L a k s law eq side ev hi large
  have sq : 2600*2600 ≤ a*a := Nat.mul_le_mul (by omega) (by omega)
  rw [eq] at hi
  rcases side with rfl|rfl
  · exact three law (by omega) (by omega) (by omega) (by unfold margin;omega) hi ev
  · exact four law (by omega) (by omega) (by omega) (by unfold margin;omega) hi ev

/-- The complete outcome, for every fixed exponent and all sufficiently
    large even scales. This statement involves no finite table. -/
theorem powerLift (e : ℕ) :
    ∃ X : ℕ, ∀ {x s k : ℕ} {L : Set Pos}, IsPSet L → X ≤ x → x%2=0 →
      (k=3 ∨ k=4) → 7 ≤ s → s ≤ x^e →
      (Q L x (k*x) (s*x) ↔ R L k s) := by
  obtain ⟨X,_,cap⟩ := withinPower e
  refine ⟨X,?_⟩
  intro x s k L law large ex side low upper
  exact liftThreeFourWithin law ex side low ((cap x large).lower upper)

/-- Every polynomial number of distinct last ratios can be used
    individually at a fixed sufficiently large even scale. -/
theorem powerGood (e : ℕ) :
    ∃ X : ℕ, ∀ {x c d : ℕ}, X ≤ x → x%2=0 → 0<c → c≤x^e → 0<d →
      Good (members [8*c*d*x,4*d*x,d*x,d]) := by
  obtain ⟨X,big,cap⟩ := withinPower (e+1)
  refine ⟨X,?_⟩
  intro x c d large ex pc upper pd
  have fits : 8*c ≤ x^(e+1) := by
    rw [pow_succ,Nat.mul_comm (x^e)]
    exact Nat.mul_le_mul (by omega) upper
  exact ratioFourWithin pd pc ex ((cap x large).lower fits)

#print axioms powerOpening
#print axioms withinPower
#print axioms powerLift
#print axioms powerGood
end BCert.Chain
