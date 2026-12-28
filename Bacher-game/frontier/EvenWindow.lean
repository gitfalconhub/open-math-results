import Mathlib

namespace BCert.Chain

private def curve (C x : ℕ) : ℚ := (C : ℚ) / x

private theorem rounding (C x : ℕ) (px : 0 < x) :
    ((C / x : ℕ) : ℚ) ≤ curve C x ∧ curve C x < ((C / x : ℕ) : ℚ) + 1 := by
  have pos : 0 < (x : ℚ) := by exact_mod_cast px
  unfold curve
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self C x
  apply (div_lt_iff₀ pos).mpr
  rw [mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ C px

private theorem curvature (C x n : ℕ) (px : 0 < x) :
    curve C x + curve C (x + 2*n) - 2 * curve C (x + n) =
      (2 * (C : ℚ) * n * n) / ((x : ℚ) * ↑(x+n) * ↑(x+2*n)) := by
  unfold curve
  push_cast
  have pos : 0 < (x : ℚ) := by exact_mod_cast px
  have mid : 0 < (x : ℚ) + n := by positivity
  have top : 0 < (x : ℚ) + 2*n := by positivity
  field_simp
  ring

private theorem gentle {C x : ℕ} (px : 0 < x) (slow : 6*C ≤ x*x*x) :
    0 ≤ curve C x + curve C (x+2) - 2 * curve C (x+1) ∧
    curve C x + curve C (x+2) - 2 * curve C (x+1) ≤ 1/3 := by
  have bound : 6*C ≤ x*(x+1)*(x+2) :=
    le_trans slow (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have cast : 6*(C : ℚ) ≤ (x : ℚ) * ↑(x+1) * ↑(x+2) := by exact_mod_cast bound
  have den : 0 < (x : ℚ) * ↑(x+1) * ↑(x+2) := by positivity
  have eq := curvature C x 1 px
  simp only [Nat.cast_one, mul_one] at eq
  rw [eq]
  constructor
  · positivity
  apply (div_le_iff₀ den).mpr
  linarith only [cast]

private theorem bent {C x n : ℕ} (px : 0 < x)
    (bend : x*(x+n)*(x+2*n) ≤ C*n*n) :
    2 ≤ curve C x + curve C (x+2*n) - 2 * curve C (x+n) := by
  have cast : (x : ℚ) * ↑(x+n) * ↑(x+2*n) ≤ (C : ℚ) * n * n := by
    exact_mod_cast bend
  have den : 0 < (x : ℚ) * ↑(x+n) * ↑(x+2*n) := by positivity
  rw [curvature C x n px]
  apply (le_div_iff₀ den).mpr
  linarith only [cast]

/-- For the two consecutive floor second differences A and B, convexity
    gives A,B > -2. Both are even. The coefficients of A + 2B are
    (1,0,-3,2), so rounding can increase it by strictly less than three.
    The true weighted sum is at most one, forcing B = 0. -/
private theorem four_odd {C x : ℕ} (px : 0 < x) (slow : 6*C ≤ x*x*x)
    (o₀ : (C / x) % 2 = 1) (o₁ : (C / (x+1)) % 2 = 1)
    (o₂ : (C / (x+2)) % 2 = 1) (o₃ : (C / (x+3)) % 2 = 1) :
    C / (x+1) + C / (x+3) = 2 * (C / (x+2)) := by
  obtain ⟨a₀,b₀⟩ := rounding C x px
  obtain ⟨a₁,b₁⟩ := rounding C (x+1) (by omega)
  obtain ⟨a₂,b₂⟩ := rounding C (x+2) (by omega)
  obtain ⟨a₃,b₃⟩ := rounding C (x+3) (by omega)
  obtain ⟨l₀,u₀⟩ := gentle px slow
  have next : 6*C ≤ (x+1)*(x+1)*(x+1) := by
    have h : x ≤ x+1 := by omega
    exact le_trans slow (Nat.mul_le_mul (Nat.mul_le_mul h h) h)
  obtain ⟨l₁,u₁⟩ := gentle (by omega : 0 < x+1) next
  have A : 2 * (C / (x+1)) < C / x + C / (x+2) + 2 := by
    have h : 2 * ((C / (x+1) : ℕ) : ℚ) <
        ((C / x : ℕ) : ℚ) + ((C / (x+2) : ℕ) : ℚ) + 2 := by
      linarith only [l₀,b₀,a₁,b₂]
    exact_mod_cast h
  have B : 2 * (C / (x+2)) < C / (x+1) + C / (x+3) + 2 := by
    have h : 2 * ((C / (x+2) : ℕ) : ℚ) <
        ((C / (x+1) : ℕ) : ℚ) + ((C / (x+3) : ℕ) : ℚ) + 2 := by
      linarith only [l₁,b₁,a₂,b₃]
    exact_mod_cast h
  have combo : C / x + 2 * (C / (x+3)) < 3 * (C / (x+2)) + 4 := by
    have h : ((C / x : ℕ) : ℚ) + 2 * ((C / (x+3) : ℕ) : ℚ) <
        3 * ((C / (x+2) : ℕ) : ℚ) + 4 := by
      linarith only [u₀,u₁,a₀,b₂,a₃]
    exact_mod_cast h
  omega

private theorem affine_midpoint (F : ℕ → ℕ) (b n : ℕ)
    (step : ∀ x, b ≤ x → x+2 ≤ b+2*n → F x + F (x+2) = 2 * F (x+1)) :
    F b + F (b+2*n) = 2 * F (b+n) := by
  have diff (x : ℕ) (lo : b ≤ x) (hi : x+1 ≤ b+2*n) :
      F b + F (x+1) = F (b+1) + F x := by
    induction x, lo using Nat.le_induction with
    | base => omega
    | succ x lo ih =>
      have first := ih (by omega)
      have second := step x lo (by omega)
      change F b + F (x+2) = F (b+1) + F (x+1)
      omega
  have gap (j : ℕ) (hj : j ≤ n) :
      F b + F (b+n+j) = F (b+n) + F (b+j) := by
    induction j with
    | zero => exact Nat.add_comm (F b) (F (b+n))
    | succ j ih =>
      have prev := ih (by omega)
      have first := diff (b+j) (by omega) (by omega)
      have second := diff (b+n+j) (by omega) (by omega)
      change F b + F (b+n+j+1) = F (b+n) + F (b+j+1)
      omega
  have h := gap n le_rfl
  rw [show b+n+n = b+2*n by omega] at h
  omega

theorem even_window {C a n : ℕ} (pa : 0 < a) (pn : 0 < n)
    (slow : 6*C ≤ a*a*a)
    (bend : (a+1)*(a+1+n)*(a+1+2*n) ≤ C*n*n) :
    ∃ q : ℕ, a ≤ q ∧ q ≤ a+1+2*n ∧ (C/q) % 2 = 0 := by
  by_contra no
  have odd (q : ℕ) (lo : a ≤ q) (hi : q ≤ a+1+2*n) : (C/q) % 2 = 1 := by
    by_contra h
    exact no ⟨q,lo,hi,by omega⟩
  have flat := affine_midpoint (fun x => C/x) (a+1) n (by
    intro x lo hi
    let z := x-1
    have az : a ≤ z := by unfold z; omega
    have gentle_z : 6*C ≤ z*z*z := le_trans slow
      (Nat.mul_le_mul (Nat.mul_le_mul az az) az)
    have eq := four_odd (lt_of_lt_of_le pa az) gentle_z
      (odd z az (by unfold z; omega))
      (odd (z+1) (by omega) (by unfold z; omega))
      (odd (z+2) (by omega) (by unfold z; omega))
      (odd (z+3) (by omega) (by unfold z; omega))
    rw [show z+1=x by unfold z; omega, show z+3=x+2 by unfold z; omega,
      show z+2=x+1 by unfold z; omega] at eq
    exact eq)
  have cast : ((C / (a+1) : ℕ) : ℚ) + ((C / (a+1+2*n) : ℕ) : ℚ) =
      2 * ((C / (a+1+n) : ℕ) : ℚ) := by exact_mod_cast flat
  have left := (rounding C (a+1) (by omega)).2
  have mid := (rounding C (a+1+n) (Nat.add_pos_right _ pn)).1
  have right := (rounding C (a+1+2*n) (by omega)).2
  have curve_gap := bent (by omega : 0 < a+1) bend
  linarith only [cast,left,mid,right,curve_gap]

#print axioms even_window
end BCert.Chain
