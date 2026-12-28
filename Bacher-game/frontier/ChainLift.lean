import ChainFour

/-!
Scaling equality for the actual four-heap position. The unscaled side
has three piles and need not itself be good on all of its subsets.
-/
namespace BCert.Chain
open Magnify
open PairWindow (pair)
variable {L : Set Pos} {x s k c : ℕ}

theorem threeOutcome (law : IsPSet L) (hx : x%2=0) (lo : 7 ≤ s)
    (large : Within x s) : Q L x (3*x) (s*x) ↔ s%2=1 := by
  refine ⟨?_,fun odd => threeRow law hx odd lo large⟩
  have px := large.positive lo
  intro hit
  by_contra bad
  have tall := Nat.mul_le_mul_right x lo
  have prev := threeRow (s:=s-1) law hx (by omega) (by omega) (large.lower (by omega))
  refine subtract₃ (t:=x) law (by simp) (by omega) (by omega) ?_ hit
  rw [show s*x-x=(s-1)*x by rw [Nat.sub_mul,one_mul]]
  exact prev

theorem fourPlusTwo (law : IsPSet L) (px : 0<x) (hx : x%2=0)
    (large : Within x (8*c+2)) : Q L x (4*x) ((8*c+2)*x) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases zero : c=0
    · subst c
      rw [swap₂₃]
      exact consecutive law px hx
    have tall := Nat.mul_le_mul_right x (by omega : 10≤8*c+2)
    have ec := evenMul hx (8*c+2)
    have eq : (8*c+2)*x-x=(8*c+1)*x := by
      rw [show (8*c+2)*x=(8*c+1)*x+x by ring]
      omega
    have earlier := threeRow (s:=8*c+1) law hx (by omega) (by omega) (large.lower (by omega))
    refine evenStep law px hx (by omega) (by omega) (by omega) ec ?_ ?_ ?_ ?_
    · have startEq : 2*c*(4*x)+2*x=(8*c+2)*x := by ring
      exact start (j:=2*c) law (by omega) hx (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · rw [show 4*x-x=3*x by omega]
      apply subtract₃ (t:=x) law (by simp) (by omega) px
      rw [eq]
      exact earlier
    · apply dropMiddle law px (by omega)
      rw [eq,show 4*x-x=3*x by omega]
      exact earlier
    · have total : (8*(c-1)+2)*x+8*x=(8*c+2)*x := by
        rw [← Nat.add_mul,show 8*(c-1)+2+8=8*c+2 by omega]
      apply subtract₃ (t:=4*x) law (by simp) (by omega) (by omega)
      rw [show (8*c+2)*x-4*x-4*x=(8*(c-1)+2)*x by omega]
      exact ih (c-1) (by omega) (large.lower (by omega))

private theorem fourHit (law : IsPSet L) (hx : x%2=0) (lo : 7 ≤ s)
    (large : Within x s) (rem : s%8=0 ∨ s%8=2) : Q L x (4*x) (s*x) := by
  rcases rem with zero|two
  · rw [show s=8*(s/8) by omega]
    exact fourRow law hx (by omega) (large.lower (by omega))
  · rw [show s=8*(s/8)+2 by omega]
    exact fourPlusTwo law (large.positive lo) hx (large.lower (by omega))

theorem fourOutcome (law : IsPSet L) (hx : x%2=0) (lo : 7 ≤ s)
    (large : Within x s) : Q L x (4*x) (s*x) ↔ s%8=0 ∨ s%8=2 := by
  have px := large.positive lo
  refine ⟨?_,fourHit law hx lo large⟩
  intro hit
  by_contra bad
  by_cases odd : s%2=1
  · refine dropMiddle law (by omega) (by omega) ?_ hit
    rw [show 4*x-x=3*x by omega]
    exact threeRow law hx odd lo large
  have tall := Nat.mul_le_mul_right x lo
  refine subtract₃ (t:=4*x) law (by simp) (by omega) (by omega) ?_ hit
  rw [←Nat.sub_mul]
  exact fourHit law hx (by omega) (large.lower (by omega)) (by omega)

private theorem pairFour (law : IsPSet L) (ps : 0 < s) (es : s%2=0) :
    pair 4 s ∈ L ↔ s%8=0 ∨ s%8=2 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have two : pair 4 2 ∈ L := by
      rw [PairWindow.swap]
      exact ratio law (by decide : 0<2) (by decide : 0<2) (by decide)
    by_cases low : s≤8
    · have options : s=2 ∨ s=4 ∨ s=6 ∨ s=8 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact iff_of_true two (by decide)
      · exact iff_of_false (PairWindow.diag law _ (by decide)) (by decide)
      · rw [show 6=2+4 by decide,add law (by decide) (by decide)]
        exact iff_of_false (fun h => h two) (by decide)
      · exact iff_of_true (ratio law (by decide : 0<4) (by decide : 0<2) (by decide)) (by decide)
    have step : pair 4 s ∈ L ↔ pair 4 (s-8) ∈ L := by
      have h : pair 4 (s-8+4+4) ∈ L ↔ pair 4 (s-8) ∈ L := by
        rw [add law (by decide) (by omega), add law (by decide) (by omega),not_not]
      rwa [show s-8+4+4=s by omega] at h
    rw [step,ih _ (by omega) (by omega) (by omega)]
    omega

theorem liftThreeFourWithin (law : IsPSet L) (hx : x%2=0) (side : k=3 ∨ k=4)
    (lo : 7 ≤ s) (large : Within x s) : Q L x (k*x) (s*x) ↔ R L k s := by
  rcases side with rfl|rfl
  · rw [threeOutcome law hx lo large,unit law (by decide) (by omega)]
    omega
  · rw [fourOutcome law hx lo large]
    by_cases even : s%2=0
    · rw [evenR law (by decide) (by omega) (by decide) even,
        pairFour law (by omega) even]
    rw [unit law (by decide) (by omega)]
    omega

theorem liftThreeFour (law : IsPSet L) (hx : x%2=0) (side : k=3 ∨ k=4)
    (lo : 7 ≤ s) (ok : s≤x+2 ∨ (5200≤x ∧ 24*s≤x*x)) :
    Q L x (k*x) (s*x) ↔ R L k s :=
  liftThreeFourWithin law hx side lo (Within.analytic ok)

#print axioms liftThreeFour
#print axioms threeOutcome
#print axioms fourPlusTwo
#print axioms fourOutcome
#print axioms liftThreeFourWithin
end BCert.Chain
