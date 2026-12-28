import DigitPool
import Mathlib.Tactic.NormNum

/-! A two-variable minorant for the mass in the product of two open
upper semicircles. Only Fourier modes of absolute order at most two
in each coordinate are used. -/

namespace BCert.Box
open Finset ComplexConjugate
noncomputable section
variable {p d : ℕ}

def pairValue (x y : ℝ) := (x+y+3*x*y-1)*(1+x)*(1+y)

theorem pairValue_nonpos {x y : ℝ} (lx : -1 ≤ x) (ux : x ≤ 1)
    (ly : -1 ≤ y) (uy : y ≤ 1) (outside : x ≤ 0 ∨ y ≤ 0) :
    pairValue x y ≤ 0 := by
  have px : 0 ≤ 1+x := by linarith
  have py : 0 ≤ 1+y := by linarith
  unfold pairValue
  apply mul_nonpos_of_nonpos_of_nonneg _ py
  apply mul_nonpos_of_nonpos_of_nonneg _ px
  rcases outside with h|h
  · linarith [mul_nonpos_of_nonneg_of_nonpos px (sub_nonpos.mpr uy),
      mul_nonpos_of_nonpos_of_nonneg h py]
  · linarith [mul_nonpos_of_nonneg_of_nonpos py (sub_nonpos.mpr ux),
      mul_nonpos_of_nonpos_of_nonneg h px]

theorem pairValue_le {x y : ℝ} (lx : -1 ≤ x) (ux : x ≤ 1)
    (ly : -1 ≤ y) (uy : y ≤ 1) : pairValue x y ≤ 16 := by
  have px : 0 ≤ 1+x := by linarith
  have py : 0 ≤ 1+y := by linarith
  have xy : x*y ≤ 1 := by
    linarith [mul_nonneg px (show 0 ≤ 1-y by linarith),
      mul_nonneg (show 0 ≤ 1-x by linarith) py]
  have h : x+y+3*x*y-1 ≤ 4 := by linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h px) py).trans ?_
  linarith

private theorem mulPool (d : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    pool p d (fun t => z * f t) = z * pool p d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [pool,ih,mul_expect]

private theorem mulRealPool (d : ℕ) (z : ℝ) (f : ℕ → ℝ) :
    pool p d (fun t => z * f t) = z * pool p d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [pool,ih,mul_expect]

private theorem subPool (d : ℕ) (f g : ℕ → ℂ) :
    pool p d (fun t => f t - g t) = pool p d f - pool p d g := by
  have e : (fun t => f t - g t) = fun t => f t + (-1 : ℂ)*g t := by
    funext t
    ring
  rw [e,pool_add,mulPool]
  ring

private theorem firstId {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    z^(1:ℤ)*w - z^(-1:ℤ)*w = (2*Complex.I)*(↑z.im*w) := by
  rw [zpow_neg,zpow_one,Complex.inv_eq_conj hz]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

private theorem secondId {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    z^(2:ℤ)*w + z^(-2:ℤ)*w = 2*w - 4*((↑z.im:ℂ)^2*w) := by
  have eq : z^(2:ℤ) + z^(-2:ℤ) = 2 - 4*(↑z.im:ℂ)^2 := by
    rw [zpow_neg,← inv_zpow,Complex.inv_eq_conj hz]
    have u := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at u
    apply Complex.ext <;> norm_num [sq,Complex.mul_re,Complex.mul_im] <;> linarith
  rw [← add_mul,eq]
  ring

private def eps : ℝ := 1/2048

/-- Taking either the first or second moment of the imaginary part
    preserves the error budget, even with a complex weight. -/
private theorem moments (f w : ℕ → ℂ) (c : ℂ) (hf : ∀ t, ‖f t‖ = 1)
    (hw : ‖pool p d w - c‖ ≤ eps)
    (h : ∀ a : ℤ, -2 ≤ a → a ≤ 2 → a ≠ 0 →
      ‖pool p d (fun t => f t ^ a * w t)‖ ≤ eps) :
    ‖pool p d (fun t => (↑(f t).im:ℂ)*w t)‖ ≤ eps ∧
    ‖pool p d (fun t => (↑(f t).im:ℂ)^2*w t) - c/2‖ ≤ eps := by
  constructor
  · have u := (norm_sub_le _ _).trans (add_le_add
      (h 1 (by decide) (by decide) (by decide))
      (h (-1) (by decide) (by decide) (by decide)))
    rw [← subPool] at u
    simp only [firstId (hf _),mulPool,norm_mul,Complex.norm_I,mul_one] at u
    norm_num at u
    linarith
  have u := (norm_add_le _ _).trans (add_le_add
    (h 2 (by decide) (by decide) (by decide))
    (h (-2) (by decide) (by decide) (by decide)))
  rw [← pool_add] at u
  simp only [secondId (hf _),subPool,mulPool] at u
  let v := pool p d (fun t => (↑(f t).im:ℂ)^2*w t)
  have b : ‖(2:ℂ)*(pool p d w - c)‖ ≤ 2*eps := by
    rw [norm_mul]
    norm_num
    linarith
  have e : (4:ℂ)*(v-c/2) = 2*(pool p d w - c) - (2*pool p d w - 4*v) := by ring
  have r := (norm_sub_le _ _).trans (add_le_add b u)
  change ‖(2:ℂ)*(pool p d w - c) - (2*pool p d w - 4*v)‖ ≤ _ at r
  rw [← e,norm_mul] at r
  norm_num at r
  change ‖v-c/2‖ ≤ eps
  linarith


private theorem plain (hp : 0 < p) (f : ℕ → ℂ) (hf : ∀ t, ‖f t‖ = 1)
    (h : ∀ a : ℤ, -2 ≤ a → a ≤ 2 → a ≠ 0 →
      ‖pool p d (fun t => f t ^ a)‖ ≤ eps) :
    ‖pool p d (fun t => (↑(f t).im:ℂ))‖ ≤ eps ∧
    ‖pool p d (fun t => (↑(f t).im:ℂ)^2) - 1/2‖ ≤ eps := by
  have m := moments (p:=p) (d:=d) f (fun _ => 1) 1 hf
    (by rw [fixed hp,sub_self,norm_zero]; norm_num [eps])
    (fun a al au nz => by simpa only [mul_one] using h a al au nz)
  simpa only [mul_one] using m

private theorem lowerReal {f : ℕ → ℝ} {c : ℝ}
    (h : ‖pool p d (fun t => (↑(f t):ℂ)) - ↑c‖ ≤ eps) :
    c-eps ≤ pool p d f := by
  have b := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  simp only [Complex.sub_re,pool_re,Complex.ofReal_re] at b
  linarith

private theorem mean_value (hp : 0 < p) (f g : ℕ → ℂ)
    (hf : ∀ t, ‖f t‖ = 1) (hg : ∀ t, ‖g t‖ = 1)
    (h : ∀ a b : ℤ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 → (a ≠ 0 ∨ b ≠ 0) →
      ‖pool p d (fun t => f t ^ a * g t ^ b)‖ ≤ (1:ℝ)/2048) :
    (48:ℝ)/65 ≤ pool p d (fun t => pairValue (f t).im (g t).im) := by
  have fx := plain (d:=d) hp f hf (fun a al au nz => by
    simpa only [zpow_zero,mul_one,eps] using
      h a 0 al au (by decide) (by decide) (Or.inl nz))
  have gy := plain (d:=d) hp g hg (fun b bl bu nz => by
    simpa only [zpow_zero,one_mul,eps] using
      h 0 b (by decide) (by decide) bl bu (Or.inr nz))
  have col (b : ℤ) (bl : -2 ≤ b) (bu : b ≤ 2) (nz : b ≠ 0) :
      ‖pool p d (fun t => g t ^ b * (↑(f t).im:ℂ))‖ ≤ eps ∧
      ‖pool p d (fun t => g t ^ b * (↑(f t).im:ℂ)^2)‖ ≤ eps := by
    have m := moments (p:=p) (d:=d) f (fun t => g t ^ b) 0 hf
      (by simpa only [sub_zero,zpow_zero,one_mul,eps] using h 0 b (by decide) (by decide) bl bu (Or.inr nz))
      (fun a al au na => h a b al au bl bu (Or.inl na))
    simpa only [zero_div,sub_zero,mul_comm] using m
  have mixOne := moments (p:=p) (d:=d) g (fun t => ↑(f t).im) 0 hg
    (by simpa only [sub_zero] using fx.1)
    (fun b bl bu nz => (col b bl bu nz).1)
  have mixTwo := moments (p:=p) (d:=d) g (fun t => (↑(f t).im:ℂ)^2) (1/2) hg
    fx.2 (fun b bl bu nz => (col b bl bu nz).2)
  let x : ℕ → ℝ := fun t => (f t).im
  let y : ℕ → ℝ := fun t => (g t).im
  have xx : (1:ℝ)/2-eps ≤ pool p d (fun t => x t ^ 2) := by
    apply lowerReal
    push_cast
    exact fx.2
  have yy : (1:ℝ)/2-eps ≤ pool p d (fun t => y t ^ 2) := by
    apply lowerReal
    push_cast
    exact gy.2
  have xy : 0-eps ≤ pool p d (fun t => y t * x t) := by
    apply lowerReal
    push_cast
    rw [sub_zero]
    exact mixOne.1
  have xyy : 0-eps ≤ pool p d (fun t => y t ^ 2 * x t) := by
    apply lowerReal
    push_cast
    simpa only [zero_div] using mixOne.2
  have xxy : 0-eps ≤ pool p d (fun t => y t * x t ^ 2) := by
    apply lowerReal
    push_cast
    rw [sub_zero]
    exact mixTwo.1
  have xxyy : (1:ℝ)/2/2-eps ≤ pool p d (fun t => y t ^ 2 * x t ^ 2) := by
    apply lowerReal
    push_cast
    exact mixTwo.2
  have id : (fun t => pairValue (f t).im (g t).im) =
      fun t => -1 + x t ^ 2 + y t ^ 2 + 4*(y t*x t) +
        4*(y t ^ 2*x t) + 4*(y t*x t ^ 2) + 3*(y t ^ 2*x t ^ 2) := by
    funext t
    dsimp only [pairValue,x,y]
    ring
  rw [id]
  simp only [pool_add,mulRealPool,fixed hp]
  unfold eps at xx yy xy xyy xxy xxyy
  linarith only [xx,yy,xy,xyy,xxy,xxyy]

/-- Small joint Fourier modes of two unit-valued functions force at least
    three sixty-fifths of the digit mass into the two open upper semicircles. -/
theorem two_heights (hp : 0 < p) (f g : ℕ → ℂ)
    (hf : ∀ t, ‖f t‖ = 1) (hg : ∀ t, ‖g t‖ = 1)
    (h : ∀ a b : ℤ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 → (a ≠ 0 ∨ b ≠ 0) →
      ‖pool p d (fun t => f t ^ a * g t ^ b)‖ ≤ (1:ℝ)/2048) :
    (3:ℝ)/65 ≤ (pool p d (fun t =>
      if 0 < (f t).im ∧ 0 < (g t).im then (1:ℂ) else 0)).re := by
  let hit : ℕ → ℂ := fun t =>
    if 0 < (f t).im ∧ 0 < (g t).im then (1:ℂ) else 0
  have hmass : pool p d (fun t => pairValue (f t).im (g t).im) ≤
      pool p d (fun t => 16*(hit t).re) := by
    apply upper d
    intro t _
    obtain ⟨lx,ux⟩ := abs_le.mp ((Complex.abs_im_le_norm (f t)).trans (hf t).le)
    obtain ⟨ly,uy⟩ := abs_le.mp ((Complex.abs_im_le_norm (g t)).trans (hg t).le)
    by_cases a : 0 < (f t).im ∧ 0 < (g t).im
    · simpa [hit,a] using pairValue_le lx ux ly uy
    have z : (f t).im ≤ 0 ∨ (g t).im ≤ 0 := by
      exact or_iff_not_imp_left.mpr fun hx =>
        le_of_not_gt fun hy => a ⟨lt_of_not_ge hx,hy⟩
    simpa [hit,a] using pairValue_nonpos lx ux ly uy z
  rw [mulRealPool,← pool_re] at hmass
  change (3:ℝ)/65 ≤ (pool p d hit).re
  linarith only [hmass,mean_value hp f g hf hg h]

#print axioms pairValue_nonpos
#print axioms pairValue_le
#print axioms two_heights
end
end BCert.Box
