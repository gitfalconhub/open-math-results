import RouteEdges
import RiseGame

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

open Row12 Row12.Powers Row12.Warm

variable {L : Set Pos} {k a x n : Nat}

def select (L : Set Pos) (k a n : Nat) : Word :=
  follow (field L) (2*k) (stop k a+2*k+1) n

def early (L : Set Pos) (k a n x : Nat) :=
  weight (field L) (2*k) x (select L k a n)

def charge (L : Set Pos) (k a n x : Nat) (f : Word) :=
  price f (2*k) x (stop k a-x) (select L k a n)

theorem at_game (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (hn : n<k) :
    changes (Ends.atHeap L k) a n =
    weight (field L) (2*k) (stop k a) (select L k a n) := by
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
  rw [GapCut.ending L k ha]
  unfold select stop
  rw [show GapCut.finish k a+2=GapCut.finish k a+1+1 by omega]
  exact exact_word h (by omega) (by omega) ev (by omega)

theorem local_identity (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (hn : n<k)
    (hx : 2*k+3≤x) (le : x ≤ stop k a) :
    changes (Ends.atHeap L k) a n + charge L k a n x (stoppedAt (field L) (2*k)) =
    early L k a n x + charge L k a n x (birth (field L) (2*k)) := by
  have d := ledger (secondLaws law) (by omega) hx
    (keyed (field L) (by omega) x (stop k a) n) (show x+(stop k a-x) ≤ stop k a by omega)
  rw [Nat.add_sub_of_le le] at d
  rw [at_game law hk ha hn]
  exact d

#print axioms at_game
#print axioms local_identity
end Track
end
end BCert.RiseTransfer
