import SixUniform
import PeakProof

namespace BCert.Sixfold
open EvenSeeds

/-- At scale 6, a period must include the entire factor of 16 in addition
    to the mandatory factor 72. -/
theorem peak_period (m : ℕ) :
    (∃ N, ∀ z≥N, Fresh 6 6 (z+m) ↔ Fresh 6 6 z) ↔ 1152 ∣ m := by
  constructor
  · intro H
    have d : 72∣m := divisor (by decide : 0<6) (by decide) (by decide) H
    obtain ⟨N,F⟩ := H
    by_contra bad
    have res : m%1152=576 ∨ (m*2)%1152=576 ∨ (m*4)%1152=576 ∨ (m*8)%1152=576 := by
      omega
    obtain ⟨k,hk⟩ : ∃ k, m*k%1152=576 := by
      rcases res with e|e|e|e
      · exact ⟨1,by simpa using e⟩
      · exact ⟨2,e⟩
      · exact ⟨4,e⟩
      · exact ⟨8,e⟩
    have good := (repeatPeriod (P:=Fresh 6 6) F (5+1152*N) (by omega) k).mpr
      (SixPeak.contrast N).1
    apply (SixPeak.contrast (N+(m*k)/1152)).2
    have R := Nat.mod_add_div (m*k) 1152
    rw [hk] at R
    rw [show 581+1152*(N+m*k/1152) = 5+1152*N+m*k by omega]
    exact good
  · rintro ⟨k,rfl⟩
    exact ⟨643,fun z hz => repeatPeriod (P:=Fresh 6 6)
      (N:=643) (p:=1152) (fun _ x => six (by decide) x) z hz k⟩

/-- A multiplier that works for every scale is exactly a multiple of 192.
    The threshold in the forward construction is 107p+1. -/
theorem uniform_iff (a : ℕ) :
    (∀ p : ℕ, 0<p → ∃ N, ∀ z≥N, Fresh p 6 (z+a*p) ↔ Fresh p 6 z) ↔ 192∣a := by
  constructor
  · intro H
    have d := (peak_period (a*6)).mp (H 6 (by decide))
    omega
  · rintro ⟨k,rfl⟩ p hp
    rw [Nat.mul_right_comm 192 k p]
    exact ⟨107*p+1,fun z hz => repeatPeriod (P:=Fresh p 6)
      (N:=107*p+1) (p:=192*p) (fun _ x => six hp x) z hz k⟩

#print axioms peak_period
#print axioms uniform_iff
end BCert.Sixfold
