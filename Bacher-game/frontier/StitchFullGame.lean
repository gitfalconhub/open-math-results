import StitchMerge
import StitchSignedGame

namespace BCert.Stitch
open Window Row12 Row12.Warm Row12.Progression
variable {L : Set Pos} {k a T n B : ℕ}

theorem bestTile (law : IsPSet L) (hk : 2≤k) (ha : 1≤a) :
    Limit (field L) (2*k) (T+1) a n B ↔
      ∀ w, Reading (field L) (2*k) a n 0 T w → changes w a n ≤ B :=
  complete (dLaws law) (by omega) ha

/-- Even if we impose no triangular data, the single largest tile
    contains the actual answer word and refines every price bound. -/
theorem between (law : IsPSet L) (hk : 2≤k) (ha : 1≤a) (hn : a+n<k)
    (h : Limit (field L) (2*k) (T+1) a n B) :
    Reading (field L) (2*k) a n 0 T (Travel.sample L k (T+1)) ∧
    ∀ w, Reading (field L) (2*k) a n 0 T w → changes w a n ≤ B := by
  refine ⟨?_,(bestTile law hk ha).mp h⟩
  have q := covered (secondLaws law) (dLaws law) (by omega : 4≤2*k) ha
    (by omega : 2*(a+n)<2*k) 0 T
  rw [Nat.zero_add] at q
  exact q

theorem onePrimeTest (law : IsPSet L) (h u : ℕ) (pos : 0<h)
    (test : ∀ p : ℕ, u<p → p.Prime → p%360=359 →
      ∀ w, Reading (field L) (2*p) 45 (120*h) 0 (p/3-2) w →
        changes w 45 (120*h) < 36*h) : Family := by
  apply sufficient law h
  intro _ _
  refine ⟨u,fun p hp pp md => ?_⟩
  have hk : 2≤p := pp.two_le
  refine ⟨0,p/3-2+1,36*h-1,?_⟩
  simp only [Nat.mul_zero,Nat.zero_add,pow_one]
  refine ⟨by omega,?_,by omega⟩
  apply (bestTile law hk (by decide)).mpr
  intro w hw
  have := test p hp pp md w hw
  omega

#print axioms bestTile
#print axioms between
#print axioms onePrimeTest
end BCert.Stitch
