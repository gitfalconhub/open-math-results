import ChainActions
import ChainRange
import ChainSubsets

/-!
A family of good sets in Roland Bacher's game. A losing full position
and the even successive quotients suffice for all 15 nonempty subsets.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x s c d : ℕ}

/-- Odd columns from seven up to the stated bound in the third row. -/
theorem threeRow (law : IsPSet L) (hx : x%2=0) (hs : s%2=1)
    (lo : 7 ≤ s) (large : Within x s) :
    Q L x (3*x) (s*x) := by
  have px : 0<x := large.positive lo
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have tall := Nat.mul_le_mul_right x lo
    have earlier (j : ℕ) (lj : 4≤j) (js : j < s) (ej : j%2=0) :
        ¬Q L x (3*x) (j*x) := by
      by_cases four : j=4
      · subst j
        apply dropMiddle law px (by omega)
        rw [show 3*x-x=2*x by omega]
        exact consecutive law px hx
      by_cases six : j=6
      · subst j
        apply subtract₃ (t:=3*x) law (by simp) (by omega) (by omega)
        rw [show 6*x-3*x=3*x by omega]
        exact threeThree law px hx
      have big := Nat.mul_le_mul_right x lj
      apply subtract₃ (t:=x) law (by simp) (by omega) px
      rw [show j*x-x=(j-1)*x by rw [Nat.sub_mul,one_mul]]
      exact ih (j-1) (by omega) (by omega) (by omega) (large.lower (by omega))
    refine evenStep law px hx (by omega) (by omega) (by omega) (evenMul hx s)
      (blockThree law hx hs lo large) ?_ ?_ ?_
    · rw [show 3*x-x=2*x by omega]
      exact noTwoOdd law px hx (by omega) hs
    · rw [show s*x-x=(s-1)*x by rw [Nat.sub_mul,one_mul]]
      exact earlier _ (by omega) (by omega) (by omega)
    · rw [← Nat.sub_mul]
      exact earlier _ (by omega) (by omega) (by omega)

/-- The fourth row at the multiples of eight in the stated range. -/
theorem fourRow (law : IsPSet L) (hx : x%2=0) (pc : 0<c)
    (large : Within x (8*c)) : Q L x (4*x) (8*c*x) := by
  have px : 0<x := large.positive (by omega)
  induction c using Nat.strong_induction_on with
  | h c ih =>
    have tall := Nat.mul_le_mul_right x (by omega : 8≤8*c)
    have earlier := threeRow (s:=8*c-1) law hx (by omega) (by omega) (large.lower (by omega))
    have eq : 8*c*x-x=(8*c-1)*x := by rw [Nat.sub_mul,one_mul]
    refine evenStep law px hx (by omega) (by omega) (by omega) (evenMul hx _)
      (blockFour law hx pc large) ?_ ?_ ?_
    · rw [show 4*x-x=3*x by omega]
      apply subtract₃ (t:=x) law (by simp) (by omega) px
      rw [eq]
      exact earlier
    · apply dropMiddle law px (by omega)
      rw [eq,show 4*x-x=3*x by omega]
      exact earlier
    · by_cases one : c=1
      · subst c
        rw [show 8*1*x-4*x=4*x by omega]
        exact eraseUpper law (by omega) (Magnify.four law px hx)
      have big := Nat.mul_le_mul_right x (by omega : 16≤8*c)
      have total : 8*(c-1)*x+8*x=8*c*x := by
        rw [← Nat.add_mul,show 8*(c-1)+8=8*c by omega]
      apply subtract₃ (t:=4*x) law (by simp) (by omega) (by omega)
      rw [show 8*c*x-4*x-4*x=8*(c-1)*x by omega]
      exact ih (c-1) (by omega) (by omega) (large.lower (by omega))

/-- Any positive common factor is allowed. -/
theorem ratioFourWithin (pd : 0<d) (pc : 0<c) (hx : x%2=0)
    (large : Within x (8*c)) :
    Good (members [8*c*d*x,4*d*x,d*x,d]) := by
  rw [show 8*c*d*x=d*x*4*(2*c) by ring, show 4*d*x=d*x*4 by ring]
  apply proper_chain_scaled pd (large.positive (by omega)) (by decide) (by omega) hx (by decide) (by omega)
  intro L law
  rw [show x*4*(2*c)=8*c*x by ring,show x*4=4*x by omega]
  exact fourRow law hx pc large

theorem ratioFourWithin_unit (pc : 0<c) (hx : x%2=0) (large : Within x (8*c)) :
    Good (members [8*c*x,4*x,x,1]) := by
  simpa only [Nat.mul_one,Nat.one_mul] using
    ratioFourWithin (by decide : 0<1) pc hx large

/-- This version has no checked-table premise or native evaluation. -/
theorem ratioFour (pd : 0<d) (pc : 0<c) (hx : x%2=0)
    (ok : 8*c≤x+2 ∨ (5200≤x ∧ 24*(8*c)≤x*x)) :
    Good (members [8*c*d*x,4*d*x,d*x,d]) :=
  ratioFourWithin pd pc hx (Within.analytic ok)

theorem ratioFour_unit (pc : 0<c) (hx : x%2=0)
    (ok : 8*c≤x+2 ∨ (5200≤x ∧ 24*(8*c)≤x*x)) :
    Good (members [8*c*x,4*x,x,1]) :=
  ratioFourWithin_unit pc hx (Within.analytic ok)

#print axioms ratioFour
#print axioms ratioFour_unit
#print axioms threeRow
#print axioms fourRow
#print axioms ratioFourWithin
#print axioms ratioFourWithin_unit
end BCert.Chain
