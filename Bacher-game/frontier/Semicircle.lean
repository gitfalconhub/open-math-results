import DigitPool
import Mathlib.Tactic.NormNum

namespace BCert.Box
open Finset
noncomputable section
variable {p d : ℕ}

/-- Small first and second means of unit values force an upper
    semicircle value in the span of the digit sums. -/
theorem escape (hp : 0<p) (f : ℕ → ℂ) (hf : ∀ t, ‖f t‖ = 1)
    (h₁ : ‖pool p d f‖ ≤ (1:ℝ)/4)
    (h₂ : ‖pool p d (fun t => f t * f t)‖ ≤ (1:ℝ)/4) :
    ∃ t, t≤d*p ∧ 0 < (f t).im := by
  by_contra no
  have b (t : ℕ) (ht : t≤d*p) :
      1 + ((f t).im + (f t).im) ≤ (f t * f t).re := by
    have hi : (f t).im ≤ 0 := le_of_not_gt (fun h => no ⟨t,ht,h⟩)
    have lo := (abs_le.mp (Complex.abs_im_le_norm (f t))).1
    rw [hf] at lo
    have unit := Complex.sq_norm (f t)
    rw [hf,Complex.normSq_apply] at unit
    rw [Complex.mul_re]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hi (show 0≤(f t).im+1 by linarith)]
  have g := upper d b
  rw [pool_add,pool_add,fixed hp,← pool_im,← pool_re] at g
  have h := (abs_le.mp ((Complex.abs_im_le_norm _).trans h₁)).1
  have z := (abs_le.mp ((Complex.abs_re_le_norm _).trans h₂)).2
  linarith

/-- The deliberately generous threshold is fixed as the row
    exponent grows. -/
def barrier : ℕ → ℕ → ℕ
  | 0,m => m
  | n+1,m => max (2*m^2) (barrier n (2*m^2))

theorem sharpen {x : ℝ} {m : ℕ} (hm : 0<m)
    (big : 2*m^2 < p) (hx : x^2 ≤ 1/((↑(2*m^2 : ℕ)):ℝ) + 1/(p:ℝ)) :
    x ≤ 1/(m:ℝ) := by
  have pos : (0:ℝ)<m := by exact_mod_cast hm
  have b : ((↑(2*m^2:ℕ)):ℝ) ≤ p := by exact_mod_cast (Nat.le_of_lt big)
  push_cast at b hx
  have u := one_div_le_one_div_of_le (by positivity) b
  have eq : (1:ℝ)/(2*(m:ℝ)^2)+(1:ℝ)/(2*(m:ℝ)^2)=(1/(m:ℝ))^2 := by ring
  nlinarith [show 0≤1/(m:ℝ) by positivity]

#print axioms escape
#print axioms sharpen
end
end BCert.Box
