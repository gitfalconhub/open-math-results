import OpenBound
import GapPowers

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! The open interval theorem and an alternative sufficient statistic
for Bacher's four heaps using mixed entries of the target row alone. -/
open Row12 Row12.Powers Row12.Warm
variable {L : Set Pos} {k a n s r : Nat}

theorem in_game (law : IsPSet L) (hr : 5 ≤ r) (ha : 2*r<a)
    (g : ∀ j, j ≤ n → openAt r (a+j)) :
    total (OpenGaps.count (E L r)) a (n+1) ≤ 1 + price (field L) r a n :=
  bound (secondLaws law) (dRule law) hr ha g

def beginAt (r s : Nat) := r*(2*s+1)-1

theorem extends_to (hr : 5 ≤ r) (hs : 1 ≤ s) :
    2*r < beginAt r s ∧ ∀ j, j ≤ r-2 → openAt r (beginAt r s+j) := by
  have big := Nat.mul_le_mul_left r (show 3≤2*s+1 by omega)
  have ok : ∀ u, u < r → ((r*(2*s+1)+u)/r)%2=1 := by
    intro u lt
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt lt]
    omega
  unfold beginAt
  refine ⟨by omega,fun j le => ?_⟩
  unfold openAt
  rw [show r*(2*s+1)-1+j+1=r*(2*s+1)+j by omega,
    show r*(2*s+1)-1+j+2=r*(2*s+1)+(j+1) by omega]
  exact ⟨ok j (by omega),ok _ (by omega)⟩

def observation (L : Set Pos) (k s : Nat) :=
  price (field L) (2*k) (beginAt (2*k) s) (2*k-2)

theorem leading (law : IsPSet L) (hk : 5 ≤ k) (hs : 1 ≤ s) :
    across (E L (2*k)) (2*k) (beginAt (2*k) s) ≤ 2 + observation L k s :=
  across_bound (secondLaws law) (dRule law) (by omega)
    (extends_to (by omega) hs).1 (extends_to (by omega) hs).2

def expense (L : Set Pos) (k a s : Nat) :=
  2 + observation L k s +
  total (fun y => Window.Runs.bit (event (E L) (guardBit L) (2*k) y))
    (beginAt (2*k) s) (finish k a-beginAt (2*k) s)

theorem compared (law : IsPSet L) (hk : 5 ≤ k) (hs : 1 ≤ s) :
    budget L k a (beginAt (2*k) s) ≤ expense L k a s := by
  unfold budget expense
  exact Nat.add_le_add_right (leading law hk hs) _

theorem ordinary (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n<k)
    (hs : 1 ≤ s) (hi : s < Early.horizon k) :
    changes (Ends.atHeap L k) a n ≤ expense L k a s := by
  apply Nat.le_trans _ (OpenGaps.compared law hk hs)
  apply earlier law hk ha fit (extends_to (by omega) hs).1
  have h := Nat.mul_le_mul_left (2*k) (show 2*s+1≤2*Early.horizon k by omega)
  unfold beginAt finish Travel.slot
  omega

#print axioms in_game
#print axioms extends_to
#print axioms leading
#print axioms ordinary
end
end BCert.OpenGaps
