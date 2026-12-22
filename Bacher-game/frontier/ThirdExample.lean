import ThirdSet
import RayThird

namespace PairWindow.Fibers
variable {L : Set Pos}

/-- The lower bound five is attained for a progression of pair successes. -/
theorem lower_attained (law : IsPSet L) :
    (∀ k : ℕ, pair 15 (6+10*k) ∈ L) ∧ ¬2*15 ∣ 10 ∧ 5 / Nat.gcd 6 5 = 5 := by
  have a : pair 15 6 ∈ L := by
    rw [show 15=9+6 by decide, subtract law 9 6 (by decide) (by decide), show 9=3+6 by decide,
      subtract law 3 6 (by decide) (by decide), swap 3 6, show 6=3+3 by decide,
      subtract law 3 3 (by decide) (by decide)]
    simp only [not_not]
    exact diag law 3 (by decide)
  have b : pair 15 16 ∈ L := by
    have miss : pair 1 15 ∉ L := by
      intro h
      have := (scaled_pair law (by decide : 0<1) (by decide : 0<15)).mp (by simpa using h)
      contradiction
    rw [swap 15 16,show 16=1+15 by decide,subtract law _ _ (by decide) (by decide)]
    exact miss
  have c : pair 15 26 ∈ L := by
    rw [swap 15 26, show 26=11+15 by decide, subtract law 11 15 (by decide) (by decide),
      swap 11 15, show 15=4+11 by decide, subtract law 4 11 (by decide) (by decide),
      swap 4 11, show 11=7+4 by decide, subtract law 7 4 (by decide) (by decide),
      show 7=3+4 by decide, subtract law 3 4 (by decide) (by decide), swap 3 4,
      show 4=1+3 by decide, subtract law 1 3 (by decide) (by decide), swap 1 3,
      show 3=2+1 by decide, subtract law 2 1 (by decide) (by decide), show 2=1+1 by decide,
      subtract law 1 1 (by decide) (by decide)]
    simp only [not_not]
    exact diag law 1 (by decide)
  refine ⟨?_,by decide⟩
  intro k
  have shift (r : ℕ) (e : 0<r) (rel : 6+10*k ≡ r [MOD 2*15]) (yes : pair 15 r ∈ L) :
      pair 15 (6+10*k) ∈ L := by
    rw [swap] at yes ⊢
    exact (pair_same law (by decide) (by omega) e rel).mpr yes
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with i|i|i
  · exact shift 6 (by decide) (by unfold Nat.ModEq;omega) a
  · exact shift 16 (by decide) (by unfold Nat.ModEq;omega) b
  exact shift 26 (by decide) (by unfold Nat.ModEq;omega) c

#print axioms lower_attained
end PairWindow.Fibers

namespace BCert.RayProjection
open Single

/-- Apply with ray_of from RayBridge.lean. -/
theorem small_cofactor {a b p d j : ℕ} (h : Ray a b) (g : Good (members [b,a]))
    (many : Unbounded [b,a]) (form : a=d*3^j) (small : d≤4) :
    Period a b p ↔ 2*a*b ∣ p := by
  obtain ⟨L,law⟩ := exists_game
  refine ⟨?_,fun dv => (period_hit law h g).mpr (full_step law h dv)⟩
  intro per
  have da : 2*a ∣ p := anchor_period (by have := h.ha;omega) (by simp) form small many per
  have cp : Nat.Coprime (2*a) b :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h.odd)).mul_left h.cop
  exact cp.mul_dvd_of_dvd_of_dvd da (forced h g many per).1

#print axioms small_cofactor
end BCert.RayProjection
