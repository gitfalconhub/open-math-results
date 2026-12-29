import BeyondTest

/-! A choice between two twenty-edge tests. The reading, the block,
and the offending interval within the block may depend on the prime. -/
namespace BCert.Row12.Neighbors.Six.Extra
open Window Progression
variable {L : Set Pos}

theorem twoTwenties (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        N < k ∧ ∀ t a, k/3-1≤t → a%120=51 → a+40≤N →
          8≤changes (Travel.sample L k t) a 20 ∧
          8≤changes (Travel.sample L k t) (a+20) 20 := by
  obtain ⟨d,hd,ps⟩ := alignedPrimes law none (N+56)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  refine ⟨p,gt,hp,md,fun j => ?_⟩
  have h := all j
  exact ⟨by have := h.tracks.high;omega,fun t a late start fit =>
    ⟨h.firstEight law (by omega) start late,h.nextEight law (by omega) start late⟩⟩

#print axioms twoTwenties
end BCert.Row12.Neighbors.Six.Extra

namespace BCert.Stitch
open Window Row12 Row12.Warm Row12.Neighbors.Six.Extra Row12.Progression
variable {L : Set Pos}

theorem shortTest (law : IsPSet L) (N u : ℕ)
    (test : ∀ p : ℕ, u < p → p.Prime → p%360=359 → N < p →
      ∃ T a : ℕ, p/3-1≤T ∧ a%120=51 ∧ a+40≤N ∧
        (Limit (field L) (2*p) T a 20 7 ∨
         Limit (field L) (2*p) T (a+20) 20 7 ∨
         Limit (field L) (2*p) T a 40 15)) :
    Family := by
  by_contra none
  obtain ⟨d,_,ps⟩ := twoTwenties law none N
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  have h := all 0
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  obtain ⟨T,a,late,start,fit,bound⟩ := test p gt hp md h.1
  obtain ⟨left,right⟩ := h.2 T a late start fit
  have big := h.1
  rcases bound with b|b|b
  · have z := game law hp.two_le (by omega) (by omega) b
    omega
  · have z := game law hp.two_le (by omega) (by omega) b
    omega
  have z := game law hp.two_le (by omega) (by omega) b
  rw [adjacent _ a 20 20] at z
  omega

#print axioms shortTest
end BCert.Stitch
