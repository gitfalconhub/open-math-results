import OddGaps
import Mathlib.Data.Nat.Log

/-! Sum the bounds for finitely many odd gap lengths without division.
The remainder after L terms has relative size 1/4^L. -/
namespace BCert.Box
open Finset
open scoped Classical

/-- Clear the geometric denominators using the common factor 4^L.
The first term on the right accounts for the discarded tail. -/
theorem weightedGaps {A L n : ℕ} {v : ℕ → ℕ}
    (lower : ∀ g, g < L → A*n ≤ (A+1)*4^(g+1)*v g) :
    4^L*(A*n) ≤ A*n + 3*(A+1)*4^L*(∑ g ∈ range L, v g) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have prev := ih (fun g lt => lower g (by omega))
    have next := lower L (by omega)
    rw [pow_succ] at next
    rw [pow_succ, sum_range_succ]
    ring_nf at prev next ⊢
    omega

/-- A = 6M+1 makes 3(A+1) = 6(3M+1), so 4^L ≥ A suffices. -/
theorem gapBound {M L : ℕ} (large : 6*M+1 ≤ 4^L)
    (v : ℕ → ℕ) (n z : ℕ)
    (lower : ∀ g, g < L → (6*M+1)*n ≤ (6*M+1+1)*4^(g+1)*v g)
    (upper : (∑ g ∈ range L, v g) ≤ z) :
    M*n ≤ (3*M+1)*z := by
  have estimate := (weightedGaps lower).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _)
  have tail := Nat.mul_le_mul_right n large
  have full : (6*4^L)*(M*n) ≤ (6*4^L)*((3*M+1)*z) := by
    ring_nf at estimate tail ⊢
    omega
  exact Nat.le_of_mul_le_mul_left full (by positivity)

theorem gapTotal (M : ℕ) :
    ∃ A L : ℕ, 0 < A ∧ ∀ (v : ℕ → ℕ) (n z : ℕ),
      (∀ g, g < L → A*n ≤ (A+1)*4^(g+1)*v g) →
      (∑ g ∈ range L, v g) ≤ z → M*n ≤ (3*M+1)*z := by
  refine ⟨6*M+1, (Nat.log 4 (6*M)).succ, by omega, gapBound ?_⟩
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) (6*M)

#print axioms weightedGaps
#print axioms gapBound
#print axioms gapTotal
end BCert.Box
