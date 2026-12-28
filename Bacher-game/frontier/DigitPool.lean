import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset ComplexConjugate
open scoped BigOperators
open scoped NNRat

/-!
Test a sequence on sums of independent digits. Splitting one digit
creates localized finite differences. The basic inequality uses
Cauchy-Schwarz only. No asymptotic estimate is assumed.
-/
namespace BCert.Box
noncomputable section

variable {R : Type} [AddCommMonoid R] [Module ℚ≥0 R] {p : ℕ}

def pool (p : ℕ) : ℕ → (ℕ → R) → R
  | 0,f => f 0
  | d+1,f => 𝔼 x ∈ range p, pool p d (fun t => f (t+x))

theorem nonempty (hp : 0<p) : (range p).Nonempty := ⟨0,mem_range.mpr hp⟩

theorem fixed (hp : 0<p) (d : ℕ) (a : R) : pool p d (fun _ => a) = a := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [pool,ih,expect_const (nonempty hp)]

theorem turn (d : ℕ) (f : ℕ → ℕ → R) :
    pool p d (fun t => 𝔼 x ∈ range p, f t x) =
    𝔼 x ∈ range p, pool p d (fun t => f t x) := by
  induction d generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pool]
    simp only [pool,ih]
    exact expect_comm _ _ _

theorem upper {f g : ℕ → ℝ} (d : ℕ) (h : ∀ t, t≤d*p → f t ≤ g t) :
    pool p d f ≤ pool p d g := by
  induction d generalizing f g with
  | zero => exact h 0 (Nat.zero_le _)
  | succ n ih =>
    rw [pool,pool]
    apply expect_le_expect
    intro x hx
    apply ih
    intro t ht
    have a := mem_range.mp hx
    exact h (t+x) (by rw [Nat.succ_mul];omega)

theorem pool_re (d : ℕ) (f : ℕ → ℂ) : (pool p d f).re = pool p d (fun t => (f t).re) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [pool,Complex.re_expect,ih]

theorem pool_im (d : ℕ) (f : ℕ → ℂ) : (pool p d f).im = pool p d (fun t => (f t).im) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [pool,Complex.im_expect,ih]

theorem pool_add (d : ℕ) (f g : ℕ → R) :
    pool p d (fun t => f t + g t) = pool p d f + pool p d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih => simp only [pool,expect_add_distrib,ih]

private theorem cs (hp : 0<p) (f : ℕ → ℝ) :
    (𝔼 x ∈ range p, f x)^2 ≤ 𝔼 x ∈ range p, (f x)^2 := by
  have h := expect_mul_sq_le_sq_mul_sq (range p) f (fun _ => 1)
  simpa only [mul_one,one_pow,expect_const (nonempty hp)] using h

theorem sq_pool (hp : 0<p) (d : ℕ) (f : ℕ → ℝ) :
    (pool p d f)^2 ≤ pool p d (fun t => (f t)^2) := by
  induction d generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pool,pool]
    exact (cs hp _).trans (expect_le_expect fun x _ => ih (fun t => f (t+x)))

theorem norm_pool (hp : 0<p) (d : ℕ) (f : ℕ → ℂ) :
    ‖pool p d f‖^2 ≤ pool p d (fun t => ‖f t‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,← sq,pool_re,pool_im,pool_add]
  exact add_le_add (sq_pool hp d _) (sq_pool hp d _)

private theorem energy (p : ℕ) (f : ℕ → ℂ) :
    ‖𝔼 x ∈ range p, f x‖^2 =
      𝔼 x ∈ range p, 𝔼 y ∈ range p, (f x * conj (f y)).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_expect,Complex.im_expect,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,expect_add_distrib,expect_mul_expect]

/-- Removing one digit costs a square. The difference then has one
    lower degree, except at equal digits. -/
theorem splitDigit (hp : 0<p) (d : ℕ) (f : ℕ → ℂ) :
    ‖pool p (d+1) f‖^2 ≤
      𝔼 x ∈ range p, 𝔼 y ∈ range p,
        (pool p d (fun t => f (t+x) * conj (f (t+y)))).re := by
  rw [pool,← turn]
  refine (norm_pool hp _ _).trans ?_
  simp only [energy,turn,pool_re]
  exact le_rfl

theorem unit_bound (hp : 0<p) (d : ℕ) (f : ℕ → ℂ)
    (hf : ∀ t, ‖f t‖ = 1) : ‖pool p d f‖ ≤ 1 := by
  have h := norm_pool hp d f
  simp only [hf,one_pow,fixed hp] at h
  nlinarith

/-- Using a bound δ away from the diagonal and one on the diagonal. -/
theorem offDiagonal (hp : 0<p) (d : ℕ) (f : ℕ → ℂ) (unit : ∀ t, ‖f t‖=1)
    {δ : ℝ} (hd : 0≤δ) (h : ∀ x y, x<p → y<p → x≠y →
      ‖pool p d (fun t => f (t+x) * conj (f (t+y)))‖ ≤ δ) :
    ‖pool p (d+1) f‖^2 ≤ δ + 1/(p : ℝ) := by
  refine (splitDigit hp d f).trans ?_
  apply expect_le (nonempty hp)
  intro x hx
  have aux : (𝔼 y ∈ range p, (δ + if x=y then (1:ℝ) else 0)) = δ+1/(p:ℝ) := by
    rw [expect_add_distrib,expect_const (nonempty hp),expect_eq_sum_div_card]
    simp [hx]
  rw [← aux]
  apply expect_le_expect
  intro y hy
  refine (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans ?_
  by_cases eq : x=y
  · rw [if_pos eq]
    refine (unit_bound hp _ _ ?_).trans (by linarith)
    intro t
    rw [norm_mul,Complex.norm_conj,unit,unit,mul_one]
  rw [if_neg eq,add_zero]
  exact h x y (mem_range.mp hx) (mem_range.mp hy) eq

#print axioms offDiagonal
#print axioms splitDigit
end
end BCert.Box
