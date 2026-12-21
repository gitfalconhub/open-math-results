import AllSeeds
import Consecutive
import Scaling

/- Connection to the exact game predicate and to arbitrary positive scales. -/
namespace BCert

/-- Both developments describe the same family of sets by definition. -/
theorem upstream (S : Set ℕ) :
    Good S ↔ (∀ L : Set (Multiset ℕ), OMA.S_mo_401753.IsPSet L →
      ∀ U : Finset ℕ, U.Nonempty → (U : Set ℕ) ⊆ S → U.val ∈ L) := Iff.rfl

theorem pull {S : Set ℕ} (g : Good S) {d : ℕ} (hd : 0 < d) :
    Good {x | d*x ∈ S} := by
  intro L hL U ne inc
  let f : ℕ ↪ ℕ := ⟨(d * ·),fun _ _ h => Nat.mul_left_cancel hd h⟩
  have hf : (↑(U.map f) : Set ℕ) ⊆ S := by
    intro y hy
    obtain ⟨z,m,rfl⟩ := Finset.mem_map.mp hy
    exact inc m
  have hg := g L hL (U.map f) ne.map hf
  exact (BacherScaling.scale_iff hd hL U.val).mp hg

theorem scaled_bound (S : Set ℕ) (pos : ∀ x ∈ S, 0 < x) (g : Good S)
    (d : ℕ) (hd : 0 < d) (h1 : d ∈ S) (h2 : d*2 ∈ S)
    (h12 : d*12 ∈ S) (h72 : d*72 ∈ S) (z : ℕ) (hz : d*z ∈ S) :
    z = 1 ∨ z = 2 ∨ z = 12 ∨ z = 72 ∨ z = 96 := by
  let T : Set ℕ := {x | d*x ∈ S}
  have pt : ∀ x ∈ T, 0 < x := by
    intro x m
    have h := pos (d*x) m
    by_contra! k
    simp [Nat.eq_zero_of_le_zero k] at h
  have inc : members seed ⊆ T := by
    intro x h
    simp [members,seed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact h72
    · exact h12
    · exact h2
    · exact show d*1 ∈ S by simpa using h1
  have only := bounded T pt (pull g hd) inc (show z ∈ T from hz)
  change z ∈ (96::seed) at only
  simp [seed] at only
  rcases only with e|e|e|e|e <;> omega

theorem chain_end (S : Set ℕ) (pos : ∀ x ∈ S, 0 < x) (g : Good S)
    (d : ℕ) (hd : 0 < d) (h1 : d ∈ S) (h2 : d*2 ∈ S)
    (h12 : d*12 ∈ S) (h72 : d*72 ∈ S) (x : ℕ) (hx : x ∈ S)
    (chain : 2*(d*72) ∣ x) : False := by
  obtain ⟨r,rfl⟩ := chain
  have he : d*(144*r) ∈ S := by
    rw [show d*(144*r) = 2*(d*72)*r by ring]
    exact hx
  have := scaled_bound S pos g d hd h1 h2 h12 h72 (144*r) he
  omega

#print axioms upstream
#print axioms pull
#print axioms scaled_bound
#print axioms chain_end
end BCert
