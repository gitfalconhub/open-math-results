import MagnifyBand
import MagnifyPair

/-!
At c = 1, Ho2ru's family (Left to Solve 2625693) gives
{1,x,2x,4x}. We use that result in a different four-heap position.
-/
namespace BCert.Magnify
open Multiset
variable {L : Set Pos} {x m n : ℕ}

theorem duplicateTriple (law : IsPSet L) (px : 0<x) (even : x%2=0) :
    Q L x x (3*x) := by
  apply duplicate law (by omega) (by omega)
  · exact down₂ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · exact thrice law px even
  · exact down₁ law (by omega) (band law (by omega) even (by omega) (by omega) (by omega) (by omega))
  · rw [show 3*x-x=2*x by omega]
    exact erase law px (twice law px even)

theorem consecutive (law : IsPSet L) (px : 0<x) (even : x%2=0) :
    Q L x (2*x) (4*x) := by
  apply ordered law (by omega) (by omega) (by omega)
  · exact down₂ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · exact down₁ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · exact highN law px even
  · rw [show 2*x-x=x by omega]
    exact erase law px (four law px even)
  · rw [show 4*x-x=3*x by omega,swap₂₃]
    apply subtract₃ (t:=x) law (by simp) (by omega) px
    rw [show 2*x-x=x by omega,swap₂₃]
    exact duplicateTriple law px even
  · rw [show 4*x-2*x=2*x by omega,swap₁₃]
    apply erase law (by omega)
    unfold R
    rw [cons_swap x (2*x)]
    exact twice law px even

/-- On the odd columns between 3e and 4e, the duplicate row is
    the negation of the preceding even column. -/
theorem duplicateStep {e : ℕ} (law : IsPSet L) (pe : 0<e) (he : e%2=0)
    (hn : n%2=1) (lo : 3*e < n) (hi : n<4*e) :
    Q L e e n ↔ ¬Q L e e (n-1) := by
  refine ⟨fun ok no => down₃ law (by omega) no ok,fun no => ?_⟩
  have C : Q L (e-1) e (n-e) := band law (by omega) he (by omega)
    (by omega) (by omega) (by omega)
  apply duplicate law (by omega) (by omega)
  · exact subtract₃ (t:=e) law (by simp) (by omega) pe C
  · rw [unit law pe (by omega)]
    omega
  · exact no
  exact down₁ law (by omega) C

theorem propagate {e : ℕ} (law : IsPSet L) (pe : 0<e) (he : e%2=0)
    (start : 3*e < m) (em : m%2=0) (ok : R L e m)
    (hn : n%2=1) (lo : m < n) (hi : n<4*e) : Q L e e n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [duplicateStep law pe he hn (by omega) hi]
    by_cases eq : n-1=m
    · rw [eq]
      exact erase law pe ok
    exact down₃ law (by omega)
      (ih (n-1-1) (by omega) (by omega) (by omega) (by omega))

theorem sevenMinusOne (law : IsPSet L) (lo : 6≤x) (hx : x%2=0) :
    Q L (2*x) (2*x) (7*x-1) := by
  obtain ⟨m,hm,lt,em,ok⟩ := starter law lo hx
  exact propagate law (by omega) (by omega) (by omega) em ok
    (by omega) (by omega) (by omega)

/-- A concrete winning reply to an attempted insertion of 1. -/
theorem seven (law : IsPSet L) (lo : 6≤x) (hx : x%2=0) :
    Q L (2*x) (4*x) (7*x) := by
  have safe := consecutive law (by omega : 0<x) hx
  have start := sevenMinusOne law lo hx
  apply ordered law (by omega) (by omega) (by omega)
  · exact down₂ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · exact down₁ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · rw [swap₂₃]
    apply subtract₃ (t:=2*x) law (by simp) (by omega) (by omega)
    rw [show 4*x-2*x=2*x by omega,swap₂₃]
    exact start
  · rw [show 4*x-2*x=2*x by omega]
    exact down₃ law (by omega) start
  · apply subtract₃ (t:=4*x) law (by simp) (by omega) (by omega)
    rw [show 7*x-2*x-4*x=x by omega,swap₂₃,swap₁₂]
    exact safe
  · apply subtract₃ (t:=2*x) law (by simp) (by omega) (by omega)
    rw [show 7*x-4*x-2*x=x by omega,swap₂₃,swap₁₂]
    exact safe

theorem blocked (law : IsPSet L) (lo : 6≤x) (hx : x%2=0) :
    ¬Q L (2*x) (4*x) (9*x) := by
  apply subtract₃ (t:=2*x) law (by simp) (by omega) (by omega)
  rw [show 9*x-2*x=7*x by omega]
  exact seven law lo hx

theorem blocked_set (lo : 6≤x) (hx : x%2=0) :
    ¬Good (members [9*x,4*x,2*x,1]) := by
  intro g
  obtain ⟨L,law⟩ := exists_game
  apply blocked law lo hx
  exact needed (s:=[9*x,4*x,2*x,1]) (t:=[9*x,4*x,2*x,1]) g
    (by simp; omega) (List.Sublist.refl _) (by simp) L law

#print axioms consecutive
#print axioms duplicateStep
#print axioms propagate
#print axioms sevenMinusOne
#print axioms seven
#print axioms blocked
#print axioms blocked_set
end BCert.Magnify
