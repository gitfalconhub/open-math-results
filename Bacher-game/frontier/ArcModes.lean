import ArcMoment
import Modes

namespace BCert.Box
open Finset
noncomputable section

def boundary (n : ℕ) (z : ℂ) := (1-z.im^2)^n - arcMean n

theorem edge_spectrum (n : ℕ) :
    Modes Nonzero (fun z _w => (↑(boundary n z) : ℂ)) := by
  let s := range (2*n+1)
  let h : ℕ → Test := fun k z _w => (((2*n).choose k : ℂ) / 2^(2*n)) *
    z^((2:ℤ)*k-2*n)
  have a : n ∈ s := mem_range.mpr (by omega)
  have inc (k : ℕ) (m : k ∈ s.erase n) : Modes Nonzero (h k) := by
    have neq := (mem_erase.mp m).1
    have nz : Nonzero ((2:ℤ)*k-2*n) 0 := .inl (by omega)
    refine (Modes.scale (((2*n).choose k : ℂ)/2^(2*n)) (.atom nz)).eqOn ?_
    intro z w _ _
    simp [h]
  refine (Modes.sum _ _ inc).eqOn ?_
  intro z w hz _
  have u := add_sum_erase s (fun k => h k z w) a
  have mid : h n z w = (↑(arcMean n) : ℂ) := by
    simp [h,arcMean]
  have v : (∑ k ∈ s, h k z w) = (((1-z.im^2)^n : ℝ) : ℂ) := (arcSeries n z hz).symm
  rw [mid,v] at u
  rw [boundary,Complex.ofReal_sub,← u]
  ring

theorem other_spectrum (n : ℕ) :
    Modes Nonzero (fun _z w => (↑(boundary n w) : ℂ)) :=
  (edge_spectrum n).swap.weaken (by unfold Nonzero;intros;omega)

#print axioms edge_spectrum
#print axioms other_spectrum
end
end BCert.Box
