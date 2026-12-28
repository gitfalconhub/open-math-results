import ChainSweep
import WindowFit
import EvenWindow

/-!
A uniform theorem for the opening which takes one from the largest heap.
The normalized middle ratio k is arbitrary, and the upper bound on the
largest ratio is quadratic in the initial even gap 2a.
-/
namespace BCert.Chain
open Magnify
variable {a k j d : ℕ} {L : Set Pos}

def margin (k : ℕ) := k*k*k*(2*k+1)*(2*k+1)

/-- The required windows are independent of the game logic. -/
def Fitted (a k d : ℕ) : Prop :=
  ∃ q : ℕ → ℕ, (∀ j, 2≤j → j≤k →
    (j-1)*a < q j ∧ q j < j*a ∧ ((d+j)*a-1)/q j%2=0) ∧
    (∀ j, 2≤j → j<k → q j+a ≤ q (j+1))

theorem highOfFit (law : IsPSet L) (atLeast : 0<a)
    (hk : 2≤k) (kd : k≤d) (even : d%2=0) (ok : Fitted a k d) :
    ¬Q L (2*a) (k*(2*a)) ((d+k)*(2*a)-1) := by
  obtain ⟨q,good,step⟩ := ok
  refine sweepMany law (by omega) (by omega) hk kd even (fun j => 2*q j) ?_ ?_
  · intro j lj jk
    obtain ⟨lo,hi,hit⟩ := good j lj jk
    have ge : a≤(j-1)*a := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (by omega : 1≤j-1)
    rw [Nat.mul_left_comm (j-1) 2 a, Nat.mul_left_comm j 2 a]
    exact ⟨by omega,by omega,by omega,windowStart law atLeast (by omega) (by omega) hit⟩
  · intro j lj jk
    have gap := step j lj jk
    omega

/-- A single move is ruled out. This statement by itself does not classify
    the position against the five remaining moves. -/
theorem highRule (law : IsPSet L) (hk : 2≤k) (kd : k≤d) (even : d%2=0)
    (big : 2*k*(2*k+1)≤a) (low : margin k ≤ d) (upper : 6*(d+k)≤a*a) :
    ¬Q L (2*a) (k*(2*a)) ((d+k)*(2*a)-1) := by
  have atLeast : 0<a := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) big
  have inWindow (j : ℕ) : ∃ q : ℕ, 2≤j → j≤k →
      windowA a k j ≤ q ∧ q ≤ windowA a k j+1+2*windowN a k ∧
      ((d+j)*a-1)/q%2=0 := by
    by_cases lj : 2≤j
    · by_cases jk : j≤k
      · obtain ⟨pn,_,left,_,_⟩ := window_fit hk lj jk big
        obtain ⟨slow,bend⟩ := window_bounds (s:=d+j) hk lj jk big
          (by unfold margin at low; omega) (by omega)
        obtain ⟨q,hq⟩ := even_window (by omega) pn slow bend
        exact ⟨q,fun _ _ => hq⟩
      exact ⟨0,fun _ h => (jk h).elim⟩
    exact ⟨0,fun h => (lj h).elim⟩
  choose q fits using inWindow
  apply highOfFit law atLeast hk kd even
  refine ⟨q,?_,?_⟩
  · intro j lj jk
    obtain ⟨_,_,left,right,_⟩ := window_fit hk lj jk big
    obtain ⟨lo,hi,hit⟩ := fits j lj jk
    exact ⟨by omega,by omega,hit⟩
  · intro j lj jk
    obtain ⟨_,_,_,_,edge⟩ := window_fit hk lj jk.le big
    have hi := (fits j lj jk.le).2.1
    have lo := (fits (j+1) (by omega) (by omega)).1
    omega

#print axioms highOfFit
#print axioms highRule
end BCert.Chain
