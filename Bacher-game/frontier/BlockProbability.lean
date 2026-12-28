import Orthant
import Quadrant

/-! Any one prescribed pattern of open upper and lower semicircles. -/
namespace BCert.Box
open scoped Classical
noncomputable section
variable {L : ℕ}

theorem boxProbability (v : Fin L → Bool) (hl : 2 ≤ L) (A : ℕ) :
    ∃ H K : ℕ, 0 < K ∧
      ∀ (p d : ℕ), 0 < p → ∀ z : ℕ → Fin L → ℂ, (∀ t i, ‖z t i‖=1) →
        BlockBounds p d H K z →
        (A:ℝ)/((A+1)*2^L) ≤ pool p d (fun t => if AllSigns v (z t) then (1:ℝ) else 0) := by
  let ε := 1 / ((A:ℝ)+1)
  have ep : 0 < ε := by unfold ε;positivity
  have el : 0 < (2:ℝ)^L*L := by
    have t : 0 < L := by omega
    positivity
  obtain ⟨n,s⟩ := arcSmall ((ε/2)/(2^L*L)) (by positivity)
  have small : 2^L*(L:ℝ)*arcMean n ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ el).mp s
  obtain ⟨H,K,ki,h⟩ := product_tiny v n hl (ε/2) (by positivity)
  refine ⟨H,K,ki,?_⟩
  intro p d hp z hz ok
  have r := abs_le.mp ((Complex.abs_re_le_norm _).trans (h p d hp z hz ok))
  rw [pool_re] at r
  simp only [Complex.ofReal_re] at r
  have u : pool p d (fun t => centeredBox v n (z t)) ≤
      pool p d (fun t => 2^L*(if AllSigns v (z t) then (1:ℝ) else 0) +
        (2^L*L*arcMean n - 1)) := upper d (fun t _ => centered_box_le v n (hz t))
  rw [pool_add,real_mul_pool,fixed hp] at u
  have eq : 2^L*((A:ℝ)/((A+1)*2^L)) + ε = 1 := by
    unfold ε
    rw [← div_div, mul_div_cancel₀ _ (by positivity),← add_div,
      div_self (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^L)
  linarith only [r.1,u,small,eq]

#print axioms boxProbability
end
end BCert.Box
