import StrideBuild
import PhaseBase

namespace BCert.Phase

set_option maxHeartbeats 0

/-- On the progression n = 1152k+3 the full position is P.
    The other seven tests containing n are handled by PhaseCheck. -/
theorem long_check :
    ∃ b g, Stride.passes b g [24,4,3] 4 3 24 24500 110880 288 = true := by
  exact ⟨proposed 4 99,
    Stride.Build.make (proposed 4 99) [24,4,3] 4 3 24 (24500+110880),
    by native_decide⟩

theorem long_hit {L : Set Pos} (law : IsPSet L) {n : ℕ} (high : 96 < n)
    (m : n%1152=3) : (↑(n::stem 4) : Pos) ∈ L := by
  obtain ⟨b,g,ok⟩ := long_check
  let i := 288*(n/1152)
  have eq : n=4*i+3 := by unfold i;omega
  have big : 24 < i := by unfold i;omega
  rw [eq]
  exact Stride.all_multiples law ok big (dvd_mul_right _ _)

#print axioms long_check
#print axioms long_hit
end BCert.Phase
