import ReachUniform
import StitchFullGame

namespace BCert.Stitch
open Window Row12 Row12.Warm Row12.Neighbors.Six.Extra Row12.Progression
variable {L : Set Pos}

/-- The interval can depend on the prime. Only the containing prefix
    and an additive deviation from one third have to be uniform. -/
theorem flexible (law : IsPSet L) (C N : ℕ)
    (test : ∀ d : ℕ, 0 < d → ∃ u : ℕ, ∀ p : ℕ, u < p → p.Prime → p%360=359 →
      ∃ j T a n : ℕ, let k := p^(d*j+1);
        k/3-1≤T ∧ a+n≤N ∧ 949+60*C≤n ∧
        changes (Travel.sample L k T) a n ≤ n/3+C) : Family := by
  by_contra none
  obtain ⟨d,hd,ps⟩ := allWindows law none N
  obtain ⟨u,ts⟩ := test d hd
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  obtain ⟨j,T,a,n,late,fit,wide,c⟩ := ts p gt hp md
  have q := ((all j).2 T late).2 a n fit
  omega

theorem fromPrevious (law : IsPSet L) (C N u : ℕ)
    (test : ∀ p : ℕ, u < p → p.Prime → p%360=359 → N < p →
      ∃ T a n : ℕ, p/3-1≤T ∧ 1≤a ∧ a+n≤N ∧ 949+60*C≤n ∧
        Limit (field L) (2*p) T a n (n/3+C)) : Family := by
  apply flexible law C N
  intro _ _
  refine ⟨u+N,fun p gt hp md => ?_⟩
  obtain ⟨T,a,n,late,pos,fit,wide,c⟩ := test p (by omega) hp md (by omega)
  refine ⟨0,T,a,n,?_⟩
  simp only [Nat.mul_zero,Nat.zero_add,pow_one]
  exact ⟨late,fit,wide,game law hp.two_le pos (by omega) c⟩

theorem alignedTest (law : IsPSet L) (u m : ℕ)
    (test : ∀ p : ℕ, u < p → p.Prime → p%360=359 → 51+120*m < p →
      ∃ T B : ℕ, p/3-1≤T ∧ Limit (field L) (2*p) T 51 (120*m) B ∧ B<42*m) :
    Family := by
  by_contra none
  obtain ⟨d,_,ps⟩ := sevenTwentieths law none m
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  have h := all 0
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  obtain ⟨T,B,late,cap,small⟩ := test p gt hp md h.1
  exact (not_lt.mpr (le_trans (h.2 T late) (game law hp.two_le (by decide) h.1 cap))) small

#print axioms flexible
#print axioms fromPrevious
#print axioms alignedTest
end BCert.Stitch
