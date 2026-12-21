import Reflect

/- A useful sufficient condition for the least pair period to divide every
   eventual period of the full set of admissions. -/
namespace BCert
open PairWindow (PairAdd pair)

theorem common_factor {A : Finset ℕ} (pos : ∀ a ∈ A, 0<a)
    {N M x : ℕ} (step : ∀ y≥N, Good (insert (y+M) (A : Set ℕ)) ↔ Good (insert y (A : Set ℕ)))
    (large : N ≤ x) (px : 0<x) (ok : Good (insert x (A : Set ℕ)))
    (div : ∀ a ∈ A, 2*a ∣ x) : A.lcm (fun a => 2*a) ∣ M := by
  have yes (k : ℕ) : Good (insert (x+M*k) (A : Set ℕ)) := by
    induction k with
    | zero => simpa using ok
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,step _ (by omega)]; exact ih
  obtain ⟨L,law⟩ := exists_game
  rw [Finset.lcm_dvd_iff]
  refine PairWindow.aligned law pos px div ?_
  intro k a ha
  have bound := Nat.le_of_dvd px (div a ha)
  have pa := pos a ha
  have H := yes k L law {x+M*k,a} (by simp) (by
    intro b hb
    change b ∈ ({x+M*k,a} : Finset ℕ) at hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ha)
  rw [Finset.insert_val_of_notMem (by simp;omega),Finset.singleton_val] at H
  exact H

/-- The successful common multiple may be any sufficiently large member
    of a divisibility chain. There is no requirement that every member be a
    multiple, or that the supplementary values be mutually compatible. -/
theorem common_factor_of_unbounded {A : Finset ℕ} (pos : ∀ a ∈ A, 0<a)
    (hits : ∀ K, ∃ x>K, Good (insert x (A : Set ℕ)) ∧ ∀ a ∈ A, 2*a ∣ x)
    {M : ℕ} (per : ∃ N, ∀ y≥N,
      Good (insert (y+M) (A : Set ℕ)) ↔ Good (insert y (A : Set ℕ))) :
    A.lcm (fun a => 2*a) ∣ M := by
  obtain ⟨N,step⟩ := per
  obtain ⟨x,big,h,d⟩ := hits N
  exact common_factor pos step big.le (by omega) h d

#print axioms common_factor
#print axioms common_factor_of_unbounded
end BCert
