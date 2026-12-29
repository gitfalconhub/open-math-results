import LeftSixTwin
import PulseCount

/-!
An additional retained edge in each of two separated ranges.
The 120-edge block starts at 45 so that the prescribed pair
from the following period lies entirely inside the block.
-/
namespace BCert.Row12.Neighbors.Six.Extra
open Window
variable {L : Set Pos} {k a N j m : ℕ}

def Credit (L : Set Pos) (k a : ℕ) : Prop :=
  kept L k (a+5)=1 ∨ kept L k (a+13)=1 ∨ kept L k (a+10)=1

structure Block (L : Set Pos) (k a : ℕ) : Prop where
  first : retained L k a
  west : Credit L k (a+24)
  east : Credit L k (a+64)
  left : retained L k (a+104)
  right : retained L k (a+108)

private theorem join {l m n r : ℕ} {f : ℕ → ℕ}
    (h : l≤total f a n) (g : r≤total f (a+n) m) :
    l+r≤total f a (n+m) := by
  rw [splitCost (l:=n) (by omega : n≤n+m),Nat.add_sub_cancel_left]
  exact Nat.add_le_add h g

private theorem pairs (tr : Tracks L k N) (law : IsPSet L) (lo : 21≤a)
    (mod : a%4=1) (fit : a+8*j≤N) : 2*j≤total (kept L k) a (8*j) := by
  cases j with
  | zero => omega
  | succ j =>
    have p := tr.persistent (m:=j) law lo (by omega) mod
    exact le_trans p (mono (by omega))

private theorem lone (h : retained L k a) : 2≤total (kept L k) a 4 := by
  have := retained.cost h
  simp only [total,Nat.add_zero]
  omega

/-- Two retained centers at odd index distance give an extra pair
of edges in the first 104. The tail after the second one is even. -/
theorem oddPair (tr : Tracks L k N) (law : IsPSet L)
    (fit : a+104≤N) (md : a%120=45) (first : retained L k a)
    (hj : j≤12) (later : retained L k (a+4+8*j)) :
    28 ≤ total (kept L k) a 104 := by
  have inner := pairs tr law (by omega : 21≤a+4) (by omega) (by omega : a+4+8*j≤N)
  have rest := pairs tr law (by omega : 21≤a+4+8*j+4) (by omega)
    (by omega : a+4+8*j+4+8*(12-j)≤N)
  have sum := join (lone first) (join inner (join (lone later) rest))
  rwa [show 4+(8*j+(4+8*(12-j)))=104 by omega,
     show 2+(2*j+(2+2*(12-j)))=28 by omega] at sum

theorem credit16 (tr : Tracks L k N) (law : IsPSet L) (lo : 21≤a)
    (mod : a%4=1) (fit : a+16≤N) (bonus : Credit L k a)
    (one : ¬retained L k (a+4)) (two : ¬retained L k (a+12)) :
    5 ≤ total (kept L k) a 16 := by
  have left := retained.cost ((tr.pair law lo (by omega) mod).resolve_right one)
  rw [show a+12=a+8+4 by omega] at two
  have right := retained.cost ((tr.pair law (by omega : 21≤a+8) (by omega)
    (by omega)).resolve_right two)
  rw [show a+8+1=a+9 by omega] at right
  simp only [total,Nat.add_zero]
  rcases bonus with b|b|b <;> omega

theorem Block.front (h : Block L k a) (tr : Tracks L k N) (law : IsPSet L)
    (fit : a+104≤N) (md : a%120=45) : 28 ≤ total (kept L k) a 104 := by
  by_cases p : retained L k (a+24+4)
  · exact oddPair (j:=3) tr law fit md h.first (by decide) (by
      rwa [show a+4+8*3=a+24+4 by omega])
  by_cases q : retained L k (a+24+12)
  · exact oddPair (j:=4) tr law fit md h.first (by decide) (by
      rwa [show a+4+8*4=a+24+12 by omega])
  by_cases s : retained L k (a+64+4)
  · exact oddPair (j:=8) tr law fit md h.first (by decide) (by
      rwa [show a+4+8*8=a+64+4 by omega])
  by_cases t : retained L k (a+64+12)
  · exact oddPair (j:=9) tr law fit md h.first (by decide) (by
      rwa [show a+4+8*9=a+64+12 by omega])
  have west := credit16 tr law (by omega) (by omega) (by omega) h.west p q
  have east := credit16 tr law (by omega) (by omega) (by omega) h.east s t
  have low := pairs (j:=3) tr law (by omega : 21≤a) (by omega) (by omega)
  have middle := pairs (j:=3) tr law (by omega : 21≤a+40) (by omega) (by omega)
  have last := pairs (j:=3) tr law (by omega : 21≤a+80) (by omega) (by omega)
  exact join low (join west (join middle (join east last)))

theorem Block.count (h : Block L k a) (tr : Tracks L k N) (law : IsPSet L)
    (fit : a+120≤N) (md : a%120=45) : 34 ≤ total (kept L k) a 120 := by
  have front := h.front tr law (by omega) md
  have last := pairs (j:=1) tr law (by omega : 21≤a+112) (by omega) (by omega)
  exact join front (join (lone h.left) (join (lone h.right) last))

#print axioms oddPair
#print axioms credit16
#print axioms Block.front
#print axioms Block.count
end BCert.Row12.Neighbors.Six.Extra
