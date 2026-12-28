import DigitPool
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

namespace BCert.Box
noncomputable section

def arcMean (n : ℕ) : ℝ := ((2*n).choose n : ℝ) / 2^(2*n)

private theorem arcRec (n : ℕ) :
    (2 * ((n : ℝ) + 1)) * arcMean (n+1) = (2 * (n : ℝ) + 1) * arcMean n := by
  have h : ((n : ℝ)+1) * ((2*(n+1)).choose (n+1) : ℝ) =
      2 * (2 * (n : ℝ)+1) * ((2*n).choose n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold arcMean
  rw [← mul_div_assoc, ← mul_div_assoc, mul_assoc, h]
  have step : (2 : ℝ) ^ (2*(n+1)) = 2^(2*n) * 2^2 := by
    rw [Nat.mul_succ, pow_add]
  rw [step]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

theorem arcMean_bound (n : ℕ) : arcMean n ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => simp [arcMean]
  | succ n ih =>
    rw [Nat.cast_succ]
    have factor : (2*(n : ℝ)+1)^2 * (n+1+1) ≤
        (2*((n : ℝ)+1))^2 * (n+1) := by
      nlinarith [(show 0 ≤ (n : ℝ) by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (2*((n : ℝ)+1))^2 by positivity)
    calc
      _ = (2*((n : ℝ)+1) * arcMean (n+1))^2 * (n+1+1) := by ring
      _ = arcMean n ^ 2 * ((2*(n : ℝ)+1)^2 * (n+1+1)) := by rw [arcRec]; ring
      _ ≤ arcMean n ^ 2 * ((2*((n : ℝ)+1))^2 * (n+1)) :=
        mul_le_mul_of_nonneg_left factor (sq_nonneg _)
      _ = (2*((n : ℝ)+1))^2 * (arcMean n ^ 2 * (n+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sq_nonneg _)

theorem arcSmall (ε : ℝ) (he : 0 < ε) : ∃ n : ℕ, arcMean n ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε^2)
  have large := (div_lt_iff₀ (show 0 < ε^2 by positivity)).mp hn
  refine ⟨n, ?_⟩
  by_contra! hh
  have hs : ε^2 ≤ arcMean n ^ 2 := by nlinarith
  have h := (mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (n : ℝ)+1 by positivity)).trans (arcMean_bound n)
  nlinarith [sq_nonneg ε]

theorem arcSeries (n : ℕ) (z : ℂ) (h : ‖z‖ = 1) :
    (((1-z.im^2)^n : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (2*n+1), (((2*n).choose k : ℂ) / 2^(2*n)) *
        z^((2:ℤ)*k-2*n) := by
  have nz : z ≠ 0 := by
    intro hz
    simp [hz] at h
  have hr : 1-z.im^2 = z.re^2 := by
    have q := Complex.sq_norm z
    rw [h, Complex.normSq_apply] at q
    nlinarith
  rw [hr, ← pow_mul, Complex.ofReal_pow, Complex.re_eq_add_conj,
    ← Complex.inv_eq_conj h, div_pow, add_pow, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have kn := Finset.mem_range.mp hk
  have exp : (2:ℤ)*k-2*n = (k : ℤ) - ((2*n-k : ℕ) : ℤ) := by omega
  rw [exp, zpow_sub₀ nz, zpow_natCast, zpow_natCast, inv_pow]
  ring

#print axioms arcMean_bound
#print axioms arcSmall
#print axioms arcSeries

end
end BCert.Box
