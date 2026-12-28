import ChainActions

/-!
The third row without a bound on the top ratio.
Write Q for a losing position with the fixed pile 1.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x s : ℕ}

/-- Two of the three odd residue classes give an immediate response. -/
theorem thirdEasy (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (hs : s%2=1) (rest : s%6≠5) : ¬ Q L x (3*x) (s*x-1) := by
  let j := 2*(s/6)
  have a := Nat.mul_le_mul_right x (show j*3+1 ≤ s by unfold j; omega)
  have b := Nat.mul_le_mul_right x (show s ≤ j*3+3 by unfold j; omega)
  rw [Nat.add_mul, Nat.mul_assoc, one_mul] at a
  rw [Nat.add_mul, Nat.mul_assoc] at b
  have es := evenMul ex s
  exact start (j:=j) law (by omega) ex (by omega) (by omega) (by omega)
    (by unfold j; omega) (by omega) (by omega)

private theorem thirdForce (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (lo : 7 ≤ s) (hs : s%2=1) (miss : ¬ Q L x (3*x) (s*x-1))
    (prior : ∀ j : ℕ, 4 ≤ j → j < s → j%2=0 → ¬ Q L x (3*x) (j*x)) :
    Q L x (3*x) (s*x) := by
  have tall := Nat.mul_le_mul_right x lo
  refine evenStep law px ex (by omega) (by omega) (by omega) (evenMul ex s)
    miss ?_ ?_ ?_
  · rw [show 3*x-x=2*x by omega]
    exact noTwoOdd law px ex (by omega) hs
  · rw [show s*x-x=(s-1)*x by rw [Nat.sub_mul,one_mul]]
    exact prior _ (by omega) (by omega) (by omega)
  · rw [← Nat.sub_mul]
    exact prior _ (by omega) (by omega) (by omega)

/-- Every even column from four on is winning for the player to move.
    A bad odd column, if one exists, cannot propagate to the next even one. -/
theorem thirdEven (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (lo : 4 ≤ s) (hs : s%2=0) : ¬ Q L x (3*x) (s*x) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases four : s=4
    · subst s
      apply dropMiddle law px (by omega)
      rw [show 3*x-x=2*x by omega]
      exact consecutive law px ex
    by_cases six : s=6
    · subst s
      apply subtract₃ (t:=3*x) law (by simp) (by omega) (by omega)
      rw [show 6*x-3*x=3*x by omega]
      exact threeThree law px ex
    have tall := Nat.mul_le_mul_right x lo
    have good (j : ℕ) (low : 7 ≤ j) (less : j < s) (odd : j%2=1) (ok : j%6≠5) :
        Q L x (3*x) (j*x) := by
      exact thirdForce law px ex low odd (thirdEasy law px ex odd ok)
        (fun i li ij ei => ih i (by omega) li ei)
    by_cases last : (s-1)%6=5
    · apply subtract₃ (t:=3*x) law (by simp) (by omega) (by omega)
      rw [← Nat.sub_mul]
      exact good _ (by omega) (by omega) (by omega) (by omega)
    apply subtract₃ (t:=x) law (by simp) (by omega) px
    rw [show s*x-x=(s-1)*x by rw [Nat.sub_mul,one_mul]]
    exact good _ (by omega) (by omega) (by omega) last

/-- Exact reduction on the odd columns, with no scale or height threshold. -/
theorem thirdOdd (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (lo : 7 ≤ s) (hs : s%2=1) :
    Q L x (3*x) (s*x) ↔ ¬ Q L x (3*x) (s*x-1) := by
  have tall := Nat.mul_le_mul_right x lo
  exact ⟨fun ok bad => down₃ law (by omega) bad ok,
    fun miss => thirdForce law px ex lo hs miss
      (fun _ li _ ei => thirdEven law px ex li ei)⟩

#print axioms thirdEven
#print axioms thirdOdd
end BCert.Chain
