import GateGame
import FourPrices

namespace BCert.Row12.Powers
open BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Warm BCert.Row12.Travel Progression
variable {L : Set Pos} {k r a n : ℕ}


theorem four_zone (law : IsPSet L) (hk : 16≤k) (dv : k%3=1) :
    BCert.Advance.Fast.Four (Early.board L) (2*k) (2*(k/3)) := by
  refine ⟨?_,by omega,?_⟩
  · rw [show 2*(k/3)+2=fastTime k by unfold fastTime;omega]
    exact back_zone law (by omega)
  rw [show 2*k-3=2*(k-1)-1 by omega,show 2*(k/3)=2*((k-1)/3) by omega]
  exact grid law (by omega) (by omega)

noncomputable def runLimit (L : Set Pos) (k : ℕ) :=
  limit4 (carried L k) (middleWord L (k-1)) (Ends.atHeap L (k-3)) (k/3)

theorem four_interior (law : IsPSet L) (hk : 16≤k) (dv : k%3=1)
    (ha : 2≤a) (fit : a+n<k) :
    4*runCount (extraBit L k) a n ≤ n+5 ∧
    runCount (extraBit L k) a n ≤ 1+
      hits (matchAt (carried L k) (middleWord L (k-1)) (Ends.atHeap L (k-3))) a n ∧
    4*runCount (extraBit L k) a n ≤ changes (middleWord L (k-1)) a n+6 := by
  have z := (four_zone law hk dv).bounds (Early.laws law) ha (by omega : 2*(a+n)<2*k)
  have aux : 15≤k-1 := by omega
  have div : (k-1)%3=0 := by omega
  rw [show 2*(k/3)+2=fastTime k by unfold fastTime;omega,
    mixed_read _ _ (by omega),carry_read law (by omega),
    show 2*k-3=2*(k-1)-1 by omega,show 2*(k/3)=2*((k-1)/3) by omega,
    middle_read law aux div,witness_read law aux div,show k-1-2=k-3 by omega] at z
  exact z

theorem four_runs (law : IsPSet L) (hk : 16≤k) (dv : k%3=1) :
    runCount (extraBit L k) 1 (k-2) ≤ runLimit L k := by
  have z := (four_zone law hk dv).price (Early.laws law)
    (by omega : 2*(1+(k-2))<2*k) (by omega)
  have aux : 15≤k-1 := by omega
  have div : (k-1)%3=0 := by omega
  rw [show 2*(k/3)+2=fastTime k by unfold fastTime;omega,
    mixed_read _ _ (by omega),carry_read law (by omega),
    show 2*k-3=2*(k-1)-1 by omega,show 2*(k/3)=2*((k-1)/3) by omega,
    middle_read law aux div,witness_read law aux div,show k-1-2=k-3 by omega,
    show 2*((k-1)/3)/2=k/3 by omega] at z
  exact z

theorem four_cost (law : IsPSet L) (hk : 16≤k) (dv : k%3=1)
    (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      changes (Travel.sample L k (k/3)) a n + 2*runLimit L k := by
  have z := (zone law (by omega : 12≤k)).overlay (Early.laws law)
    (by omega : 2*(1+(k-2))<2*k) ha (by omega : a+n≤1+(k-2))
  rw [fast_read law (by omega),old_read,mixed_read _ _ (by omega)] at z
  rw [←sameCount]
  have := four_runs law hk dv
  omega

theorem four_cap (L : Set Pos) (k : ℕ) (dv : k%3=1) :
    runLimit L k ≤ 1+(k+2)/12 := by unfold runLimit limit4;omega

theorem fourth_total (law : IsPSet L) (hk : 16≤k) (dv : k%3=1) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) ≤
      changes (Travel.sample L k (k/3)) 1 (k-2) + 2 + 2*((k+2)/12) := by
  have z := four_cost law hk dv (by omega : 1≤1) (by omega : 1+(k-2)<k)
  rw [show 1+(k-2)=k-1 by omega] at z
  have := four_cap L k dv
  omega

#print axioms four_zone
#print axioms four_interior
#print axioms four_runs
#print axioms four_cost
#print axioms four_cap
#print axioms fourth_total
end BCert.Row12.Powers
