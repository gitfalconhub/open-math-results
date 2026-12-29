import RouteRange
import RouteBounds

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

open Row12 Row12.Powers Row12.Warm
variable {L : Set Pos} {k a n x : Nat} {lo hi : Word}

def origin (k a : Nat) := GapCut.finish k a + 1

def evidence (L : Set Pos) (k : Nat) (w : Word) (d : Nat) :=
  rounds (field L) (2*k) w d

def checked (L : Set Pos) (k a n x : Nat) (w : Word) (d : Nat) (lo hi : Word) :=
  Bounds (field L) (2*k) x (band (origin k a) n) (evidence L k w d) lo hi

theorem interval (law : IsPSet L) (hk : 5≤k) (ha : 1≤a)
    (hx : 2*k+5≤x) (le : x ≤ stop k a) {w : Word} {d : Nat}
    (b : checked L k a n x w d lo hi) :
    tally lo (origin k a) n ≤ changes (Ends.atHeap L k) a n ∧
    changes (Ends.atHeap L k) a n ≤ tally hi (origin k a) n ∧
    changes (Ends.atHeap L k) a n ≤ greedy hi (origin k a) n := by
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
  exact certified (secondLaws law) (by omega) hx (by unfold stop at le; unfold origin; omega)
    h (by omega) ev (valid (secondLaws law) (by omega) w d) b

theorem recover (law : IsPSet L) (hk : 5≤k) (ha : 1≤a)
    (hx : 2*k+5≤x) (le : x ≤ stop k a) {w : Word} {d : Nat}
    (b : checked L k a n x w d lo hi)
    (tight : tally hi (origin k a) n = tally lo (origin k a) n) :
    changes (Ends.atHeap L k) a n = tally lo (origin k a) n := by
  have z := interval law hk ha hx le b
  exact Nat.le_antisymm (Nat.le_trans z.2.1 tight.le) z.1

#print axioms interval
#print axioms recover
end Track
end
end BCert.RiseTransfer
