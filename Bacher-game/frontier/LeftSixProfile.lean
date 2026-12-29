import LeftSixMarks
import Left35Profile

/-! Express all nine ordinary tests on one aligned center. -/
namespace BCert.Row12.Neighbors.Six
open Progression UnitRows PairWindow Falling BCert.Counterflow.FixedPair
variable {L : Set Pos} {x N a : ℕ}

set_option maxHeartbeats 1500000 in
theorem Center.profile (law : IsPSet L) (cx : Center L x N)
    (fit : a+9≤N) (md : a%120=26) : Profile L (60*x+59) a := by
  have big := cx.big
  have six := cx.six
  constructor
  · have h := Center.force law cx (by unfold label;decide : label 3 20) (by decide)
      cx.third (((60*x+59)/3+a+2)/3) 1 (a+2)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 3*ix 20 x=60*x+59-2 by unfold ix;omega,
      show 3*(((60*x+59)/3+a+2)/3)=(60*x+59)/3+a+2 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact fun v => (by omega : ¬(((60*x+59)/3+a+2)/3)%2=0) (h.mp v)
  · have h := Center.force law cx (by unfold label;decide : label 3 20) (by decide)
      cx.third (((60*x+59)/3+a+5)/3) 1 (a+5)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 3*ix 20 x=60*x+59-2 by unfold ix;omega,
      show 3*(((60*x+59)/3+a+5)/3)=(60*x+59)/3+a+5 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact h.mpr (by omega)
  · have h := Center.force law cx (by unfold label;decide : label 3 20) (by decide)
      cx.third (((60*x+59)/3+a+8)/3) 1 (a+8)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 3*ix 20 x=60*x+59-2 by unfold ix;omega,
      show 3*(((60*x+59)/3+a+8)/3)=(60*x+59)/3+a+8 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact fun v => (by omega : ¬(((60*x+59)/3+a+8)/3)%2=0) (h.mp v)
  · have h := Center.force law cx (by unfold label;decide : label 4 15) (by decide)
      cx.fourth ((a-2)/4) 0 (3*((a-2)/4))
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 4*ix 15 x=60*x+59-3 by unfold ix;omega,
      show 4*((a-2)/4)=a-2 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact h.mpr (by omega)
  · have h := Center.force law cx (by unfold label;decide : label 4 15) (by decide)
      cx.fourth ((a+2)/4) 0 (3*((a+2)/4))
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 4*ix 15 x=60*x+59-3 by unfold ix;omega,
      show 4*((a+2)/4)=a+2 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact fun v => (by omega : ¬((a+2)/4)%2=0) (h.mp v)
  · have h := Center.force law cx (by unfold label;decide : label 4 15) (by decide)
      cx.fourth ((a+6)/4) 0 (3*((a+6)/4))
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 4*ix 15 x=60*x+59-3 by unfold ix;omega,
      show 4*((a+6)/4)=a+6 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact h.mpr (by omega)
  · have h := Center.force law cx (by unfold label;decide : label 5 12) (by decide)
      cx.fifth ((2*((60*x+59)/3)+a-4)/5) 2 ((3*a-8)/5)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 5*ix 12 x=60*x+59-4 by unfold ix;omega,
      show 5*((2*((60*x+59)/3)+a-4)/5)=2*((60*x+59)/3)+a-4 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact h.mpr (by omega)
  · have h := Center.force law cx (by unfold label;decide : label 5 12) (by decide)
      cx.fifth ((2*((60*x+59)/3)+a+1)/5) 2 ((3*a+7)/5)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 5*ix 12 x=60*x+59-4 by unfold ix;omega,
      show 5*((2*((60*x+59)/3)+a+1)/5)=2*((60*x+59)/3)+a+1 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact fun v => (by omega : ¬((2*((60*x+59)/3)+a+1)/5)%2=0) (h.mp v)
  · have h := Center.force law cx (by unfold label;decide : label 6 10) (by decide)
      cx.sixth (((60*x+59)/3+a-1)/6) 1 (a/2)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 6*ix 10 x=60*x+59-5 by unfold ix;omega,
      show 6*(((60*x+59)/3+a-1)/6)=(60*x+59)/3+a-1 by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    exact h.mpr (by omega)

#print axioms Center.profile
end BCert.Row12.Neighbors.Six
