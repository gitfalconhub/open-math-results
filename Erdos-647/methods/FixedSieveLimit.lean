import FormalConjectures.ErdosProblems.«647»

/-! A limitation of bounded divisor-and-complement certificates for Erdős problem 647. -/

namespace Erdos647Experiment

/-- Every proper divisor lies between 1 and half the original number. -/
private theorem twice_card_divisors_le (k : ℕ) (hk : 0 < k) :
    2 * k.divisors.card ≤ k + 2 := by
  have hs : k.properDivisors ⊆ Finset.Icc 1 (k / 2) := by
    intro d hd
    have hpos := Nat.pos_of_mem_properDivisors hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      by_contra! hn
      interval_cases q <;> simp_all
    have hbound : d * 2 ≤ k := hq ▸ Nat.mul_le_mul_left d hq2
    exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  have hcard := Finset.card_le_card hs
  rw [Nat.card_Icc] at hcard
  rw [← Nat.cons_self_properDivisors hk.ne', Finset.card_cons]
  omega

/-- For a fixed small-divisor bound, even testing every shift below n leaves
arbitrarily large n for which small divisors and their complements certify no failure. -/
theorem fixed_sieve_has_arbitrarily_large_survivors (B H : ℕ) :
    ∃ n : ℕ, H < n ∧ ∀ k : ℕ, 0 < k → k < n →
      2 * ((Finset.Icc 1 B).filter (fun d : ℕ => d ∣ n - k)).card ≤ k + 2 := by
  let n := B.factorial * (H + 1)
  have hbig : H + 1 ≤ n := Nat.le_mul_of_pos_left _ (Nat.factorial_pos B)
  refine ⟨n, by omega, ?_⟩
  intro k hk hkn
  have hs : (Finset.Icc 1 B).filter (fun d : ℕ => d ∣ n - k) ⊆ k.divisors := by
    intro d hd
    obtain ⟨hb, hdiff⟩ := Finset.mem_filter.mp hd
    obtain ⟨hpos, hB⟩ := Finset.mem_Icc.mp hb
    have hdn : d ∣ n := dvd_mul_of_dvd_left (Nat.dvd_factorial hpos hB) _
    have hdk : d ∣ k := by
      have : d ∣ n - (n - k) := Nat.dvd_sub hdn hdiff
      rwa [show n - (n - k) = k by omega] at this
    exact Nat.mem_divisors.mpr ⟨hdk, hk.ne'⟩
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)).trans (twice_card_divisors_le k hk)

end Erdos647Experiment

#print axioms Erdos647Experiment.fixed_sieve_has_arbitrarily_large_survivors
