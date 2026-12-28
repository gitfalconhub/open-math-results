import DigitPool

/-! Polynomial approximations to the sign function on the unit interval.
The error terms include the endpoints of the open positive half. -/
namespace BCert.Box
noncomputable section

def smooth : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => (3*smooth n x - (smooth n x)^3)/2

theorem smooth_odd (n : ℕ) (x : ℝ) : smooth n (-x) = -smooth n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smooth, smooth, ih]
    ring

theorem smooth_range (n : ℕ) {x : ℝ} (lx : -1 ≤ x) (ux : x ≤ 1) :
    -1 ≤ smooth n x ∧ smooth n x ≤ 1 := by
  induction n with
  | zero => exact ⟨lx, ux⟩
  | succ n ih =>
    rw [smooth]
    constructor
    · have h := mul_nonneg (sq_nonneg (1 + smooth n x))
        (show 0 ≤ 2 - smooth n x by linarith [ih.2])
      linarith only [h]
    · have h := mul_nonneg (sq_nonneg (1 - smooth n x))
        (show 0 ≤ 2 + smooth n x by linarith [ih.1])
      linarith only [h]

private theorem unitError {x : ℝ} (lx : -1 ≤ x) (ux : x ≤ 1) : 0 ≤ 1-x^2 := by
  have h := mul_nonneg (sub_nonneg.mpr ux) (show 0 ≤ 1+x by linarith)
  linarith only [h]

theorem smooth_ge (n : ℕ) {x : ℝ} (lx : 0 ≤ x) (ux : x ≤ 1) :
    x ≤ smooth n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hr := smooth_range n (by linarith : -1 ≤ x) ux
    have h := mul_nonneg (lx.trans ih) (unitError hr.1 hr.2)
    rw [smooth]
    linarith only [h, ih]

/-- The displacement from one contracts by a factor of at most 1-x²
at each step, including the stationary case x = 0. -/
theorem smooth_error (n : ℕ) {x : ℝ} (lx : 0 ≤ x) (ux : x ≤ 1) :
    1 - smooth n x ≤ (1-x^2)^n := by
  have lo : -1 ≤ x := by linarith
  induction n with
  | zero => rw [smooth, pow_zero]; linarith
  | succ n ih =>
    have ge := smooth_ge n lx ux
    have pos := lx.trans ge
    have gap := sub_nonneg.mpr (smooth_range n lo ux).2
    have sqdiff := mul_nonneg (sub_nonneg.mpr ge) (add_nonneg pos lx)
    rw [smooth, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (unitError lo ux))
    linarith only [mul_nonneg gap sqdiff, mul_nonneg pos (sq_nonneg (1 - smooth n x))]

theorem smooth_nonpos (n : ℕ) {x : ℝ} (lx : -1 ≤ x) (ux : x ≤ 0) :
    1 + smooth n x ≤ (1-x^2)^n := by
  have h := smooth_error n (neg_nonneg.mpr ux) (show -x ≤ 1 by linarith)
  rwa [smooth_odd, sub_neg_eq_add, neg_sq] at h

/-- A two-variable lower estimate for the open positive quadrant after
subtracting the two polynomial errors. -/
theorem smooth_minor (n : ℕ) {x y : ℝ}
    (lx : -1 ≤ x) (ux : x ≤ 1) (ly : -1 ≤ y) (uy : y ≤ 1) :
    (1+smooth n x)*(1+smooth n y) ≤ 4*(if 0<x ∧ 0<y then (1:ℝ) else 0) +
      2*(1-x^2)^n + 2*(1-y^2)^n := by
  have rx := smooth_range n lx ux
  have ry := smooth_range n ly uy
  have px : 0 ≤ 1+smooth n x := by linarith [rx.1]
  have py : 0 ≤ 1+smooth n y := by linarith [ry.1]
  have bx : 1+smooth n x ≤ 2 := by linarith [rx.2]
  have by' : 1+smooth n y ≤ 2 := by linarith [ry.2]
  have ex := pow_nonneg (unitError lx ux) n
  have ey := pow_nonneg (unitError ly uy) n
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · rw [if_pos ⟨hx, hy⟩]
      linarith only [mul_le_mul bx by' py (by linarith : (0:ℝ) ≤ 2), ex, ey]
    · rw [if_neg (fun h => hy h.2)]
      linarith only [mul_le_mul_of_nonneg_right bx py, smooth_nonpos n ly (le_of_not_gt hy), ex]
  · rw [if_neg (fun h => hx h.1)]
    linarith only [mul_le_mul_of_nonneg_left by' px, smooth_nonpos n lx (le_of_not_gt hx), ey]

#print axioms smooth_odd
#print axioms smooth_range
#print axioms smooth_ge
#print axioms smooth_error
#print axioms smooth_nonpos
#print axioms smooth_minor
end
end BCert.Box
