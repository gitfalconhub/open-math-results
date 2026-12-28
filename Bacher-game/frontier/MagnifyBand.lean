import MagnifyMoves

/-!
Ho2ru's rule (C) on the quotient-two interval, and a direct version of
their four-heap argument at c = 1 (Left to Solve note 2625693).
-/
namespace BCert.Magnify
open Multiset
variable {L : Set Pos} {u e w x : ℕ}

theorem band (law : IsPSet L) (hu : u%2=1) (he : e%2=0) (hw : w%2=1)
    (ue : u<e) (lo : 2*e<w) (hi : w<3*e) : Q L u e w := by
  have pe : 0<e := by omega
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases one : u=1
    · subst u
      change Row12.F L e w
      rw [Row12.mixed law pe he hw]
      have div : w/e = 2 := by
        calc
          w/e = (w-2*e+e+e)/e := by rw [show w-2*e+e+e=w by omega]
          _ = 2 := by rw [Nat.add_div_right _ pe,Nat.add_div_right _ pe,
            Nat.div_eq_of_lt (by omega)]
      rw [div]
    apply ordered law (by omega) ue (by omega)
    · apply down₁ law (by omega)
      rw [show u-1-1=u-2 by omega]
      exact ih (u-2) (by omega) (by omega) (by omega)
    · exact oddN law hu (by omega) hw
    · exact down₂ law (by omega) (maxP law hu (by omega) (by omega) (by omega) (by omega))
    · exact oddN law hu (by omega) hw
    · exact down₂ law (by omega) (maxP law hu (by omega) (by omega) (by omega) (by omega))
    · apply subtract₃ (t:=e) law (by simp) (by omega) pe
      rw [swap₂₃]
      exact maxP law hu (by omega) he ue (by omega)

/-- The follower after removing one unit from 4x is winning. -/
theorem highN (law : IsPSet L) (px : 0<x) (even : x%2=0) :
    ¬Q L x (2*x) (4*x-1) := by
  by_cases base : Q L x x (4*x-1)
  · rw [swap₂₃]
    apply subtract₃ (t:=x) law (by simp) (by omega) px
    rw [show 2*x-x=x by omega,swap₂₃]
    exact base
  have go (p : ℕ) (lo : x≤p) (hi : p≤2*x) (ep : p%2=0) :
      ¬Q L x p (4*x-1) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases eq : p=x
      · rw [eq]
        exact base
      have hp : x+2≤p := by omega
      have safe : Q L x (p-1-x) (4*x-1-x) := by
        rw [swap₁₂]
        exact band law (by omega) even (by omega) (by omega) (by omega) (by omega)
      apply down₂ law (by omega)
      apply ordered law (by omega) (by omega) (by omega)
      · exact oddN law (by omega) (by omega) (by omega)
      · exact ih (p-1-1) (by omega) (by omega) (by omega) (by omega)
      · exact down₁ law (by omega) (maxP law (by omega) (by omega) (by omega)
          (by omega) (by omega))
      · exact subtract₃ (t:=x) law (by simp) (by omega) px safe
      · rw [swap₂₃]
        apply subtract₃ (t:=x) law (by simp) (by omega) px
        rw [swap₂₃]
        exact safe
      · exact down₁ law (by omega) (maxP law (by omega) (by omega) (by omega)
          (by omega) (by omega))
  exact go (2*x) (by omega) (by omega) (by omega)

#print axioms band
#print axioms highN
end BCert.Magnify
