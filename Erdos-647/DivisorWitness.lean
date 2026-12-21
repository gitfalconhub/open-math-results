import FormalConjectures.ErdosProblems.«647»

/-! A divisor certificate for one candidate in the first Erdős 647 search interval. -/

open ArithmeticFunction.sigma

namespace Erdos647Experiment

/-- An explicit collection of enough divisors at one shift rules out a candidate. -/
theorem excluded_by_divisors {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (cert : Finset ℕ) (hdiv : ∀ d ∈ cert, d ∣ n - k) (hcard : k + 3 ≤ cert.card) :
    ¬ (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2 := by
  have hm : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hsub : cert ⊆ (n - k).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨hdiv d hd, hm.ne'⟩
  have htau : k + 3 ≤ σ 0 (n - k) := by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact hcard.trans (Finset.card_le_card hsub)
  let m : Fin n := ⟨n - k, by omega⟩
  let f : Fin n → ℕ := fun i => (i : ℕ) + σ 0 i
  have hle := le_ciSup (f := f) (Set.finite_range f).bddAbove m
  change (n - k) + σ 0 (n - k) ≤ ⨆ i : Fin n, (i : ℕ) + σ 0 i at hle
  omega

/-- One of the candidates surviving the modular sieve, ruled out at shift one. -/
theorem example_from_interval :
    ¬ (⨆ m : Fin 10001000000000000791800, (m : ℕ) + σ 0 m) ≤
        10001000000000000791800 + 2 := by
  apply excluded_by_divisors (k := 1) (by decide) (by decide)
    {1, 19, 526368421052631620621, 10001000000000000791799}
  · decide
  · decide

end Erdos647Experiment

#print axioms Erdos647Experiment.excluded_by_divisors
#print axioms Erdos647Experiment.example_from_interval
