import NearCount
import FourGame

namespace BCert.Row12.Powers
open BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Warm BCert.Row12.Travel Progression
variable {L : Set Pos} {k r a n : ℕ}


theorem near_zone (law : IsPSet L) (hk : 26≤k) (dv : k%3=2) :
    BCert.Advance.Fast.Near (Early.board L) (2*k) (2*(k/3)) := by
  refine ⟨?_,by omega,by omega,?_,?_⟩
  · rw [show 2*(k/3)+2=fastTime k by unfold fastTime;omega]
    exact back_zone law (by omega)
  · rw [show 2*k-2=2*(k-1) by omega,show 2*(k/3)+2=fastTime (k-1) by unfold fastTime;omega]
    exact zone law (by omega)
  rw [show 2*k-5=2*(k-2)-1 by omega,show 2*(k/3)=2*((k-2)/3) by omega]
  exact grid law (by omega) (by omega)

def rareTail (L : Set Pos) (k : ℕ) :=
  Near.tailTest (middleWord L (k-2)) (Ends.atHeap L (k-4)) (2*(k/3))

noncomputable def earlyHits (L : Set Pos) (k : ℕ) :=
  Near.alignmentCount (carried L k) (Ends.atHeap L (k-2)) (Ends.atHeap L (k-3)) (k/3)

theorem tail_required (law : IsPSet L) (hk : 26≤k) (dv : k%3=2)
    (on : Near.shade (Early.board L) (2*k) (2*(k/3)) 6) :
    rareTail L k := by
  have z := (near_zone law hk dv).tail (Early.laws law) (by omega) on
  have h : 15≤k-2 := by omega
  have d : (k-2)%3=0 := by omega
  rw [show 2*k-5=2*(k-2)-1 by omega,show 2*(k/3)=2*((k-2)/3) by omega,
    middle_read law h d,witness_read law h d,show k-2-2=k-4 by omega,
    show (k-2)/3=k/3 by omega] at z
  exact z

theorem near_interior (law : IsPSet L) (hk : 26≤k) (dv : k%3=2)
    (lo : 5≤a) (hi : a+n≤k/3+1) :
    4*many (newAt (extraBit L k)) a n ≤ n+5 := by
  have u := (near_zone law hk dv).quarter (Early.laws law) lo (by omega : 2*(a+n)≤2*(k/3)+2)
  rw [← mixed_read L k (by omega),show fastTime k=2*(k/3)+2 by unfold fastTime;omega]
  exact u

theorem near_runs (law : IsPSet L) (hk : 26≤k) (dv : k%3=2) :
    runCount (extraBit L k) 1 (k-2) ≤ 2+k/12 := by
  have z := (near_zone law hk dv).full (Early.laws law)
    (by omega : 2*(1+(k-2))<2*k) (by omega)
  rw [show 2*(k/3)+2=fastTime k by unfold fastTime;omega,
    mixed_read _ _ (by omega),show 2*(k/3)/2/4=k/12 by omega] at z
  exact z

theorem rare_runs (law : IsPSet L) (hk : 26≤k) (dv : k%3=2) (off : ¬rareTail L k) :
    runCount (extraBit L k) 1 (k-2) ≤ 3+earlyHits L k := by
  have z := (near_zone law hk dv).clearCount (Early.laws law)
    (by omega : 2*(1+(k-2))<2*k) (by omega) (fun h => off (tail_required law hk dv h))
  rw [show 2*(k/3)+2=fastTime k by unfold fastTime;omega,
    mixed_read _ _ (by omega),carry_read law (by omega),
    show 2*k-4=2*(k-2) by omega,show 2*k-6=2*(k-3) by omega,
    show 2*(k/3)/2=k/3 by omega,show fastTime k=fastTime (k-2) by unfold fastTime;omega,
    show 2*(k/3)=fastTime (k-3) by unfold fastTime;omega,
    fast_read law (by omega),fast_read law (by omega)] at z
  exact z

#print axioms near_zone
#print axioms tail_required
#print axioms near_interior
#print axioms near_runs
#print axioms rare_runs
end BCert.Row12.Powers
