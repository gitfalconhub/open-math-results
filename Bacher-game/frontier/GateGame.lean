import GateTest
import SingleFill

namespace BCert.Row12.Powers
open BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Warm BCert.Row12.Travel Progression
variable {L : Set Pos} {k r a n : ℕ}

theorem grid (law : IsPSet L) (hk : 15≤k) (dv : k%3=0) :
    BCert.Advance.Fast.Bridge (Early.board L) (2*k-1) (2*(k/3)) := by
  have m : 2*k-1+1 = 3*(2*(k/3)) := by omega
  have p : 8 ≤ 2*(k/3) := by omega
  have A : Advance.Fast.count (2*k-1-2) = 2*(k/3) := by unfold Advance.Fast.count;omega
  have C : Advance.Fast.count (2*k-1-4) = 2*(k/3) := by unfold Advance.Fast.count;omega
  have U : Advance.Fast.count (2*k-1) = 2*(k/3)+2 := by unfold Advance.Fast.count;omega
  refine ⟨⟨m,by omega,p,?_,?_,?_⟩,?_,?_⟩
  · intro j h
    apply Faster.even law (by omega) (by omega)
    rw [show 2*k-1-3-1=2*k-1-4 by omega,C];exact h
  · intro j h
    apply Faster.even law (by omega) (by omega)
    rw [show 2*k-1-1-1=2*k-1-2 by omega,A];exact h
  · intro j hi ev
    apply Faster.clear law (by omega) (by omega) _ ev
    rwa [A]
  · rw [show 2*k-1-1=2*(k-1) by omega,show 2*(k/3)=fastTime (k-1) by unfold fastTime;omega]
    exact back_zone law (by omega)
  intro j h ev
  apply Faster.clear law (by omega) (by omega) _ ev
  rw [U,show 2*(k/3)+2-1=2*(k/3)+1 by omega]
  exact h

def middleWord (L : Set Pos) (k : ℕ) : Word := fun j => Ends.atHeap L (k-1) (k/3+j)
def isolatedTest (L : Set Pos) (k : ℕ) := isolatedDrop (middleWord L k) (Ends.atHeap L (k-2)) (k/3+1)

theorem middle_read (law : IsPSet L) (hk : 15≤k) (dv : k%3=0) :
    BCert.Advance.Fast.control (Early.board L) (2*k-1) (2*(k/3)) = middleWord L k := by
  funext j
  unfold middleWord
  rw [← fast_read law (by omega : 8≤k-1),show fastTime (k-1)=2*(k/3) by unfold fastTime;omega]
  unfold BCert.Advance.Fast.control endRead
  have eq : (2*k-1)*(2*(k/3))=2*(k-1)*(2*(k/3))+2*(k/3) := by
    rw [show 2*k-1=2*(k-1)+1 by omega,Nat.add_mul,Nat.one_mul]
  rw [show 2*k-1-1=2*(k-1) by omega,eq]
  congr 1
  omega

theorem witness_read (law : IsPSet L) (hk : 15≤k) (dv : k%3=0) :
    witnessRow (Early.board L) (2*k-1) (2*(k/3)) = Ends.atHeap L (k-2) := by
  rw [← fast_read law (by omega : 8≤k-2),show fastTime (k-2)=2*(k/3) by unfold fastTime;omega]
  unfold witnessRow endRead
  rw [show 2*k-1-3=2*(k-2) by omega]

theorem extra_trigger (law : IsPSet L) (hk : 15≤k) (dv : k%3=0)
    (hr : 1≤r) (fit : r<k) (on : extraBit L k r) : isolatedTest L k := by
  have q := third_zone law (by omega : 12≤k) dv
  rw [← mixed_read _ _ (by omega : 12≤k)] at on
  have u : 2*k=2*k-1+1 := by omega
  have time : fastTime k=2*(k/3)+2 := by unfold fastTime;omega
  rw [u,time] at q on
  have z := fastWindow q (grid law hk dv) (Early.laws law) hr (by omega) on
  rwa [middle_read law hk dv,witness_read law hk dv,show 2*(k/3)/2=k/3 by omega] at z

theorem agree_without_trigger (law : IsPSet L) (hk : 15≤k) (dv : k%3=0)
    (off : ¬isolatedTest L k) (hr : 1≤r) (fit : r<k) :
    Ends.atHeap L k r ↔ Travel.sample L k (k/3) r := by
  rw [single_fill law (by omega) dv hr fit]
  exact or_iff_left fun t => off (extra_trigger law hk dv hr fit t)

theorem no_charge (law : IsPSet L) (hk : 15≤k) (dv : k%3=0)
    (off : ¬isolatedTest L k) (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) = changes (Travel.sample L k (k/3)) a n := by
  rw [←sameCount]
  exact Packing.same_changes fun _ lo hi => agree_without_trigger law hk dv off (by omega) (by omega)

theorem one_test_cost (law : IsPSet L) (hk : 15≤k) (dv : k%3=0)
    (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      changes (Travel.sample L k (k/3)) a n + 2*bit (isolatedTest L k) := by
  by_cases h : isolatedTest L k
  · have t := pulse_cost law (by omega) dv ha fit
    rw [show bit (isolatedTest L k)=1 by simp [bit,h]]
    omega
  rw [no_charge law hk dv h ha fit]
  omega

#print axioms grid
#print axioms middle_read
#print axioms witness_read
#print axioms extra_trigger
#print axioms agree_without_trigger
#print axioms no_charge
#print axioms one_test_cost
end BCert.Row12.Powers
