import LiftIndex

/- A sharp example for the two-heap test alone. -/
namespace PairWindow.Fibers
variable {L : Set Pos}

theorem three_successes (law : IsPSet L) :
    pair 24 1 ∈ L ∧ pair 24 17 ∈ L ∧ pair 24 33 ∈ L := by
  have a : pair 24 1 ∈ L := by
    rw [swap 24 1]
    simpa using (scaled_pair law (by decide : 0<1) (by decide : 0<24)).mpr rfl
  have b : pair 24 17 ∈ L := by
    rw [show 24=7+17 by decide, subtract law 7 17 (by decide) (by decide), swap 7 17,
      show 17=10+7 by decide, subtract law 10 7 (by decide) (by decide), show 10=3+7 by decide,
      subtract law 3 7 (by decide) (by decide), swap 3 7, show 7=4+3 by decide,
      subtract law 4 3 (by decide) (by decide), show 4=1+3 by decide, subtract law 1 3 (by decide) (by decide),
      swap 1 3, show 3=2+1 by decide, subtract law 2 1 (by decide) (by decide),
      show 2=1+1 by decide, subtract law 1 1 (by decide) (by decide)]
    simp only [not_not]
    exact diag law 1 (by decide)
  have c : pair 24 33 ∈ L := by
    rw [swap 24 33, show 33=9+24 by decide, subtract law 9 24 (by decide) (by decide),
      swap 9 24, show 24=15+9 by decide, subtract law 15 9 (by decide) (by decide),
      show 15=6+9 by decide, subtract law 6 9 (by decide) (by decide), swap 6 9,
      show 9=3+6 by decide, subtract law 3 6 (by decide) (by decide), swap 3 6,
      show 6=3+3 by decide, subtract law 3 3 (by decide) (by decide)]
    simp only [not_not]
    exact diag law 3 (by decide)
  exact ⟨a,b,c⟩

theorem sharp_example (law : IsPSet L) :
    (∀ k : ℕ, pair 24 (1+16*k) ∈ L) ∧ ¬2*24 ∣ 16 := by
  refine ⟨?_,by decide⟩
  intro k
  obtain ⟨u,v,w⟩ := three_successes law
  have shift (r : ℕ) (e : 0<r) (rel : 1+16*k ≡ r [MOD 2*24]) (yes : pair 24 r ∈ L) :
      pair 24 (1+16*k) ∈ L := by
    rw [swap] at yes ⊢
    exact (pair_same law (by decide) (by omega) e rel).mpr yes
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with i|i|i
  · exact shift 1 (by decide) (by unfold Nat.ModEq;omega) u
  · exact shift 17 (by decide) (by unfold Nat.ModEq;omega) v
  exact shift 33 (by decide) (by unfold Nat.ModEq;omega) w

#print axioms three_successes
#print axioms sharp_example
end PairWindow.Fibers
