import MagnifyWin

/-!
Four-heap ingredients for even-ratio chains in Bacher's game.
The odd-quotient response and even-quotient win for the second player
are the four-heap part of Ho2ru's rule (C), Left to Solve note 2625693.
The step below reuses the two-pile response on the middle and largest piles.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x u e w p q y j : ℕ}

theorem evenMul (hx : x%2=0) (c : ℕ) : (c*x)%2=0 := by
  rw [Nat.mul_mod,hx]
  simp

/-- Rule (C) stated with explicit upper and lower bounds. -/
theorem evenBand {u w j : ℕ} (law : IsPSet L) (hu : u%2=1) (he : e%2=0) (hw : w%2=1)
    (ue : u<e) (hj : j%2=0) (lo : j*e<w) (hi : w<j*e+e) : Q L u e w := by
  have pe : 0<e := by omega
  by_cases first : j=0
  · subst j
    simp only [Nat.zero_mul, zero_add] at hi
    rw [swap₂₃]
    exact maxP law hu hw he ue hi
  have block : (j-2)*e+e+e=j*e := by
    rw [← Nat.succ_mul,← Nat.succ_mul,show (j-2).succ.succ=j by omega]
  have large : 2*e<w := by omega
  by_cases one : u=1
  · subst u
    change Row12.F L e w
    rw [Row12.mixed law pe he hw]
    have low := (Nat.le_div_iff_mul_le pe).mpr lo.le
    have up : w/e<j+1 := (Nat.div_lt_iff_lt_mul pe).mpr (by rw [Nat.succ_mul];exact hi)
    omega
  apply ordered law (by omega) ue (by omega)
  · apply down₁ law (by omega)
    exact evenBand law (by omega) he hw (by omega) hj lo hi
  · exact oddN law hu (by omega) hw
  · exact down₂ law (by omega) (maxP law hu (by omega) (by omega) (by omega) (by omega))
  · exact oddN law hu (by omega) hw
  · exact down₂ law (by omega) (maxP law hu (by omega) (by omega) (by omega) (by omega))
  · apply subtract₃ (t:=e) law (by simp) (by omega) pe
    exact evenBand (j:=j-2) law hu he (by omega) ue (by omega) (by omega) (by omega)
termination_by u+w
decreasing_by all_goals omega

theorem dropMiddle (law : IsPSet L) (px : 0<x) (xp : x<p)
    (ok : Q L x (p-x) w) : ¬ Q L x p w := by
  rw [swap₂₃] at ok ⊢
  exact subtract₃ law (by simp) xp px ok

/-- A two-step response moves both larger piles down by x. -/
theorem stepG (law : IsPSet L) (px : 0<x) (ex : x%2=0) (ep : p%2=0)
    (hw : w%2=1) (xp : x<p) (pw : 2*p≤w+1)
    (prior : ¬Q L x (p-2) w) (both : Q L x (p-1-x) (w-x)) :
    Q L x (p-1) w := by
  apply ordered law (by omega) (by omega) (by omega)
  · exact oddN law (by omega) (by omega) hw
  · rw [show p-1-1=p-2 by omega]
    exact prior
  · exact down₁ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · exact subtract₃ (t:=x) law (by simp) (by omega) px both
  · exact dropMiddle law px (by omega) both
  · exact down₁ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))

/-- Non-strict alignment of successive starting points suffices.
    The first column that needs a simultaneous response is q+2. -/
theorem sweep (law : IsPSet L) (px : 0<x) (ex : x%2=0) (hw : w%2=1)
    (xq : x≤q) (eq : q%2=0) (yw : 2*y≤w+1)
    (base : ¬Q L x q w)
    (both : ∀ b, b%2=0 → q<b → b≤y → Q L x (b-1-x) (w-x))
    (ep : p%2=0) (qp : q<p) (py : p≤y) : Q L x (p-1) w := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    refine stepG law px ex ep hw (by omega) (by omega) ?_ (both p ep qp py)
    by_cases first : p-2=q
    · rw [first]
      exact base
    apply down₂ law (by omega)
    exact ih (p-2) (by omega) (by omega) (by omega) (by omega)

/-- An even-quotient hit in the preceding column supplies a starting point. -/
theorem start (law : IsPSet L) (px : 1<x) (ex : x%2=0) (hw : w%2=1)
    (xq : x<q) (eq : q%2=0) (hj : j%2=0) (lo : j*q<w)
    (hi : w<j*q+q) : ¬Q L x q w := by
  exact down₁ law px (evenBand law (by omega) eq hw (by omega) hj lo hi)

/-- Base responses when moving back to the first interval of width x. -/
theorem firstInterval (law : IsPSet L) (_px : 0<x) (ex : x%2=0)
    (hj : j%2=0) (big : 4≤j) (ep : p%2=0) (xp : x<p) (pe : p≤2*x) :
    Q L x (p-1-x) (j*x-1-x) := by
  have ec := evenMul ex j
  have block : (j-2)*x+x+x=j*x := by
    rw [← Nat.succ_mul,← Nat.succ_mul,show (j-2).succ.succ=j by omega]
  rw [swap₁₂]
  exact evenBand (j:=j-2) law (by omega) ex (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-- The move reducing the largest multiple by 1 does not win in row 2. -/
theorem noHighTwo (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (hj : j%2=0) (big : 4≤j) : ¬Q L x (2*x) (j*x-1) := by
  by_cases base : Q L x x (j*x-1)
  · exact dropMiddle law px (by omega) (by simpa only [show 2*x-x=x by omega] using base)
  have ec := evenMul ex j
  have tall := Nat.mul_le_mul_right x big
  apply down₂ law (by omega)
  exact sweep (y:=2*x) law px ex (by omega) le_rfl ex (by omega) base
    (fun _ => firstInterval law px ex hj big) (by omega) (by omega) le_rfl

#print axioms evenBand
#print axioms stepG
#print axioms sweep
#print axioms noHighTwo
end BCert.Chain
