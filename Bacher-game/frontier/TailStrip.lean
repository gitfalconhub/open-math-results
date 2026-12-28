import TailThree

/-! A strip of second-row positions forced by the ratio-two family. -/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x s c w : ℕ}

/-- Every odd site in the open interval ((4c+2)x,(4c+3)x) is losing.
    No search for a suitable divisor, and no upper bound on c, is needed. -/
theorem secondStrip (law : IsPSet L) (px : 0 < x) (ex : x%2=0) (pc : 0 < c)
    (lo : 4*c*x+2*x < w) (hi : w < 4*c*x+3*x) (ow : w%2=1) :
    Q L x (2*x) w := by
  have big := Nat.mul_le_mul_right x (by omega : 4 ≤ 4*c)
  have eq : 2*c*(2*x)=4*c*x := by ring
  have next : (4*c+2)*x=4*c*x+2*x := Nat.add_mul _ _ _
  have es := evenMul ex (4*c)
  induction w using Nat.strong_induction_on with
  | h w ih =>
    have same : Q L (x-1) x w :=
      evenBand (j:=4*c+2) law (by omega) ex ow (by omega) (by omega) (by omega) (by omega)
    have prior : Q L (x-1) (2*x) (w-2*x) :=
      evenBand (j:=2*c) law (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    apply ordered law (by omega) (by omega) (by omega)
    · exact subtract₃ (t:=2*x) law (by simp) (by omega) (by omega) prior
    · apply dropMiddle law px (by omega)
      rw [show 2*x-1-x=x-1 by omega, swap₁₂]
      exact same
    · by_cases first : w=4*c*x+2*x+1
      · apply subtract₃ (t:=2*x) law (by simp) (by omega) (by omega)
        rw [show w-1-2*x=4*c*x by omega]
        exact ratioTwo law px ex pc
      exact down₃ law (by omega)
        (ih (w-1-1) (by omega) (by omega) (by omega) (by omega))
    · rw [show 2*x-x=x by omega]
      exact down₁ law (by omega) same
    · exact start (j:=2*c) law (by omega) ex (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · exact down₁ law (by omega) prior

/-- No upper bound. The only remaining odd columns are 5 modulo 12. -/
theorem thirdWide (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (lo : 7 ≤ s) (hs : s%2=1) (ok : s%12≠5) : Q L x (3*x) (s*x) := by
  rw [thirdOdd law px ex lo hs]
  by_cases plain : s%6≠5
  · exact thirdEasy law px ex hs plain
  apply dropMiddle law px (by omega)
  rw [show 3*x-x=2*x by omega]
  let c:=s/4
  have eq : s*x=4*c*x+3*x := by rw [← Nat.add_mul,show 4*c+3=s by unfold c; omega]
  have es := evenMul ex s
  exact secondStrip (c:=c) law px ex (by unfold c; omega) (by omega) (by omega) (by omega)

#print axioms secondStrip
#print axioms thirdWide
end BCert.Chain
