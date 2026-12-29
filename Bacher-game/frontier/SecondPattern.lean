import SecondWitness
import SecondCorners
import TwoCreations

/-! The six-site exclusion for the second even sample in the
ordinary game, and a forced further change after that sample. -/
namespace BCert.Row12.SecondStrip

open Travel BCert.Row12.Warm Early Progression Ends LeftCertificate
variable {L : Set Pos} {k j a n r : ℕ}

def pattern (v : ℕ → Prop) : Prop :=
  ∀ t, 8 ≤ t → t ≤ 13 → (v t ↔ t%2=0)

theorem second (law : IsPSet L) (h : 465585120 ∣ k+1) :
    ¬pattern (Travel.sample L k 2) := by
  have g := Nat.le_of_dvd (by omega : 0 < k+1) h
  have align : modulus ∣ 2*(k+1) := by unfold modulus;omega
  have ok := corners law (by omega : 1000 ≤ 2*(k+1)) align
  intro v
  apply incompatible _ ok
  intro z hz
  apply signed
  simp only [request,decide_eq_true_eq] at hz
  have w := v ((z-32)/2) (by omega) (by omega)
  unfold Travel.sample slot at w
  simp only [cells,beq_iff_eq]
  rw [show 2*(k+1)-2=2*k by omega,
      show 4*(2*(k+1))+z-40=2*k*(2*2)+2*((z-32)/2) by omega,w]
  omega

theorem late_hole (law : IsPSet L) (h : 465585120 ∣ k+1) :
    ∃ c ∈ [9,11,13], ¬Hollow (Travel.sample L k 2) c := by
  by_contra q
  have f (c : ℕ) (hc : c ∈ [9,11,13]) : Hollow (Travel.sample L k 2) c :=
    Classical.byContradiction (fun d => q ⟨c,hc,d⟩)
  have x := f 9 (by simp)
  have y := f 11 (by simp)
  have z := f 13 (by simp)
  apply second law h
  intro r a b
  interval_cases r
  · exact iff_of_true x.1 (by decide)
  · exact iff_of_false x.2.1 (by decide)
  · exact iff_of_true x.2.2 (by decide)
  · exact iff_of_false y.2.1 (by decide)
  · exact iff_of_true y.2.2 (by decide)
  exact iff_of_false z.2.1 (by decide)

#print axioms second
#print axioms late_hole

end BCert.Row12.SecondStrip
