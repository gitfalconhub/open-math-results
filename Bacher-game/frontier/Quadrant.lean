import ArcModes
import GateModes
import ModeLimit

/-!
A finite set of sufficiently small Fourier coefficients forces
nearly a quarter of the mass into two open upper semicircles.
The bound is uniform in the digit count and in the prime.
-/
namespace BCert.Box
open Finset
noncomputable section

def centered (n : ℕ) (z w : ℂ) :=
  jointGate n z w - 2*boundary n z - 2*boundary n w

theorem centered_tiny (n : ℕ) :
    Tiny (fun z w => (↑(centered n z w) : ℂ)) := by
  apply Modes.tiny
  have g := joint_spectrum n
  have x := edge_spectrum n
  have y := other_spectrum n
  refine ((g.add (.scale (-2) x)).add (.scale (-2) y)).eqOn ?_
  intro z w _ _
  simp only [centered,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem centered_le (n : ℕ) (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    centered n z w ≤
      4*(if 0 < z.im ∧ 0 < w.im then (1:ℝ) else 0) + (4*arcMean n - 1) := by
  obtain ⟨lx,ux⟩ := abs_le.mp ((Complex.abs_im_le_norm z).trans hz.le)
  obtain ⟨ly,uy⟩ := abs_le.mp ((Complex.abs_im_le_norm w).trans hw.le)
  unfold centered jointGate boundary
  linarith only [smooth_minor n lx ux ly uy]

theorem real_mul_pool {p : ℕ} (d : ℕ) (z : ℝ) (f : ℕ → ℝ) :
    pool p d (fun t => z * f t) = z * pool p d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [pool,ih,mul_expect]

theorem quadrant (A : ℕ) :
    ∃ H K : ℕ, 0 < K ∧
      ∀ (p d : ℕ), 0 < p → ∀ x y : ℕ → ℂ, (∀ t, ‖x t‖=1) → (∀ t, ‖y t‖=1) →
        Bounds p d H K x y →
        (A:ℝ)/(4*A+1) ≤ pool p d (fun t =>
          if 0 < (x t).im ∧ 0 < (y t).im then (1:ℝ) else 0) := by
  let ε := 1 / (4*(A:ℝ)+1)
  have ep : 0 < ε := by unfold ε;positivity
  obtain ⟨n,s⟩ := arcSmall (ε/8) (by positivity)
  obtain ⟨H,K,ki,h⟩ := centered_tiny n (ε/2) (by positivity)
  refine ⟨H,K,ki,?_⟩
  intro p d hp x y hx hy ok
  have r := abs_le.mp ((Complex.abs_re_le_norm _).trans (h p d hp x y hx hy ok))
  rw [pool_re] at r
  simp only [Complex.ofReal_re] at r
  have u : pool p d (fun t => centered n (x t) (y t)) ≤
      pool p d (fun t => 4*(if 0 < (x t).im ∧ 0 < (y t).im then (1:ℝ) else 0) +
        (4*arcMean n - 1)) := upper d (fun t _ => centered_le n _ _ (hx t) (hy t))
  rw [pool_add,real_mul_pool,fixed hp] at u
  have eq : 4*((A:ℝ)/(4*A+1)) + ε = 1 := by
    unfold ε
    rw [← mul_div_assoc,← add_div,div_self (by positivity)]
  linarith only [r.1,u,s,eq]

#print axioms centered_tiny
#print axioms centered_le
#print axioms quadrant
end
end BCert.Box
