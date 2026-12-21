import FormalConjectures.ErdosProblems.«647»
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! A divisibility certificate for intervals after powers of two in Erdős #647. -/

open ArithmeticFunction.sigma

namespace Erdos647Powers

set_option exponentiation.threshold 512

private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factorProduct fs

private def divisorCount : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: fs => (e + 1) * divisorCount fs

private def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: fs =>
    decide (Nat.Prime p) && decide (Nat.Coprime (p ^ e) (factorProduct fs)) && valid fs

private theorem count_factorProduct (fs : List (ℕ × ℕ)) (h : valid fs = true) :
    σ 0 (factorProduct fs) = divisorCount fs := by
  induction fs with
  | nil => simp [factorProduct, divisorCount]
  | cons f fs ih =>
    rcases f with ⟨p, e⟩
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [factorProduct, divisorCount, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h.1.2,
      ArithmeticFunction.sigma_zero_apply_prime_pow h.1.1, ih h.2]

private theorem valid_cons {p e : ℕ} {fs : List (ℕ × ℕ)} (hp : Nat.Prime p)
    (hc : Nat.Coprime (p ^ e) (factorProduct fs)) (ht : valid fs = true) :
    valid ((p, e) :: fs) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hp, hc⟩, ht⟩

/-- Small prime powers which divide 2^360−1. A complete factorization is unnecessary. -/
private def factors : List (ℕ × ℕ) :=
  [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1),
   (37, 1), (41, 1), (61, 1), (73, 1), (109, 1), (151, 1), (181, 1),
   (241, 1), (331, 1), (433, 1), (631, 1), (1321, 1), (23311, 1),
   (38737, 1), (54001, 1), (61681, 1)]

set_option maxRecDepth 8000 in
private theorem certified_count : σ 0 (factorProduct factors) = 50331648 := by
  have h : valid factors = true := by
    unfold factors
    repeat' refine valid_cons (by norm_num1) (by decide) ?_
    rfl
  rw [count_factorProduct _ h]
  decide

/-- Every exponent divisible by 360 inherits the same local obstruction. -/
theorem excluded_after_mersenne {h r : ℕ} (hh : 360 ∣ h) (hhpos : 0 < h)
    (hr : r ≤ 50331644) :
    ¬ (⨆ m : Fin (2 ^ h + r), (m : ℕ) + σ 0 m) ≤ 2 ^ h + r + 2 := by
  have hx : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) (by omega)
  have hdiv : factorProduct factors ∣ 2 ^ h - 1 :=
    (by decide : factorProduct factors ∣ 2 ^ 360 - 1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hh)
  have hsub := Nat.divisors_subset_of_dvd (by omega : 2 ^ h - 1 ≠ 0) hdiv
  have count := Finset.card_le_card hsub
  have hbound : 50331648 ≤ σ 0 (2 ^ h - 1) := by
    rw [← certified_count, ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
    exact count
  let i : Fin (2 ^ h + r) := ⟨2 ^ h - 1, by omega⟩
  let F : Fin (2 ^ h + r) → ℕ := fun m => (m : ℕ) + σ 0 m
  have hsup := le_ciSup (f := F) (Set.finite_range F).bddAbove i
  change 2 ^ h - 1 + σ 0 (2 ^ h - 1) ≤ ⨆ m : Fin (2 ^ h + r), (m : ℕ) + σ 0 m at hsup
  omega

end Erdos647Powers

#print axioms Erdos647Powers.excluded_after_mersenne
