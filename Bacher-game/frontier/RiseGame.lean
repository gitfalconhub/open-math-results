import RiseTerminal
import RiseBound
import GapApply

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! The endpoint of the count is the ordinary answer word from
the four-pile game, extended to exactly k edges. -/
open Row12 Row12.Powers Row12.Warm
variable {L : Set Pos} {k a n x : Nat}

def stop (k a : Nat) := GapCut.finish k a + 2

theorem terminal (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) :
    changes (Ends.atHeap L k) a k = mass (field L) (2*k) (stop k a) := by
  rw [GapCut.ending L k ha,stop,show GapCut.finish k a+2=GapCut.finish k a+1+1 by omega]
  have h : phase (field L) (2*k) (GapCut.finish k a+1) := by
    intro z hz
    have u := Nat.mul_le_mul_right (2*Early.horizon k) (show 2*k-1≤2*k by omega)
    have reg := Early.ready law hk (show (2*k-1)*(2*Early.horizon k)≤z by
      unfold GapCut.finish Travel.slot at hz
      omega)
    rw [Phase,if_pos (by omega)] at reg
    exact reg.1
  have ev : (GapCut.finish k a+1)%2=0 := by
    unfold GapCut.finish Travel.slot
    rw [Nat.mul_assoc]
    omega
  exact complete h (by omega) ev rfl

theorem identity (law : IsPSet L) (hk : 5≤k) (ha : 1≤a)
    (hx : 2*k+3 ≤ x) (le : x ≤ stop k a) :
    changes (Ends.atHeap L k) a k + removals (field L) (2*k) x (stop k a-x) =
      mass (field L) (2*k) x + additions (field L) (2*k) x (stop k a-x) := by
  have c := account (secondLaws law) (by omega) hx (stop k a-x)
  rw [Nat.add_sub_of_le le] at c
  rw [terminal law hk ha,c]

def score (L : Set Pos) (k a x : Nat) :=
  mass (field L) (2*k) x + estimate (field L) (2*k) x (stop k a-x)

theorem ordinary (law : IsPSet L) (hk : 5≤k) (ha : 1≤a)
    (len : n≤k) (hx : 2*k+5 ≤ x) (le : x ≤ stop k a) :
    changes (Ends.atHeap L k) a n + removals (field L) (2*k) x (stop k a-x) ≤
      score L k a x := by
  have d := earlier (secondLaws law) (by omega) hx (stop k a-x)
  have v := identity law hk ha (by omega : 2*k+3 ≤ x) le
  have m : changes (Ends.atHeap L k) a n ≤ changes (Ends.atHeap L k) a k := Window.mono len
  unfold score
  omega

#print axioms terminal
#print axioms identity
#print axioms ordinary
end
end BCert.RiseTransfer
