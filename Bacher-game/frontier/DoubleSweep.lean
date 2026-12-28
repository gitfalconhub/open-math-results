import TailStrip

/-!
Propagate through two consecutive intervals using one losing position
and a winning predecessor. This version allows arbitrary odd offsets.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x q w s i : ℕ}

theorem thirdGate (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (xq : x < q) (eq : q%2=0) (small : q < 2*x)
    (high : 6*x ≤ w+1) (ow : w%2=1) (base : ¬ Q L x q (w-x))
    (hit : Q L x q w)
    (first : ∀ b, b%2=0 → q < b → b ≤ 2*x → Q L x (b-1-x) (w-x-x)) :
    Q L x (3*x-1) w := by
  have second (b : ℕ) (eb : b%2=0) (low : q+x < b) (up : b ≤ 3*x) :
      Q L x (b-1-x) (w-x) := by
    rw [show b-1-x=b-x-1 by omega]
    exact sweep (y:=2*x) law px ex (by omega) (by omega) eq (by omega)
      base first (by omega) (by omega) (by omega)
  have miss : ¬ Q L x (q+x) w := by
    apply dropMiddle law px (by omega)
    rwa [Nat.add_sub_cancel]
  exact sweep (y:=3*x) law px ex ow (by omega) (by omega) (by omega)
    miss second (by omega) (by omega) le_rfl

theorem thirdGateAt (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (xq : x < q) (eq : q%2=0) (small : q < 2*x) (big : 7 ≤ s)
    (os : s%2=1) (oi : i%2=1) (ix : i < x)
    (base : ¬ Q L x q (s*x-i-x)) (hit : Q L x q (s*x-i)) :
    Q L x (3*x-1) (s*x-i) := by
  have tall := Nat.mul_le_mul_right x big
  have es := evenMul ex s
  have plus : (s-3)*x+3*x=s*x := by
    rw [←Nat.add_mul,show s-3+3=s by omega]
  refine thirdGate law px ex xq eq small (by omega) (by omega) base hit ?_
  intro b eb low up
  rw [swap₁₂]
  exact evenBand (j:=s-3) law (by omega) ex (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Two even-quotient windows supply all replies except to taking one
    off the largest pile. The middle pile is four thirds of the smaller one. -/
theorem bridgeStep {a m j : ℕ} (law : IsPSet L) (pa : 4 ≤ a) (ea : a%2=0)
    (ow : w%2=1) (high : 4*a < w)
    (em : m%2=0) (low : m*(3*a) < w) (up : w < m*(3*a)+3*a)
    (ej : j%2=0) (l : j*(4*a)+4*a < w) (h : w < j*(4*a)+7*a)
    (previous : ¬ Q L (3*a) (4*a) (w-1)) :
    Q L (3*a) (4*a) w := by
  have small : Q L (a-1) (3*a) w :=
    evenBand law (by omega) (by omega) ow (by omega) em low up
  have before : Q L (3*a-1) (4*a) (w-4*a) :=
    evenBand law (by omega) (by omega) (by omega) (by omega) ej (by omega) (by omega)
  apply ordered law (by omega) (by omega) high
  · exact subtract₃ (t:=4*a) law (by simp) high (by omega) before
  · apply dropMiddle law (by omega) (by omega)
    rw [show 4*a-1-3*a=a-1 by omega,swap₁₂]
    exact small
  · exact previous
  · rw [show 4*a-3*a=a by omega,swap₁₂]
    exact down₁ law (by omega) small
  · exact start (j:=j) law (by omega) (by omega) (by omega) (by omega) (by omega)
      ej (by omega) (by omega)
  · exact down₁ law (by omega) before

#print axioms thirdGateAt
#print axioms bridgeStep
end BCert.Chain
