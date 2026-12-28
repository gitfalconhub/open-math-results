import GameVertical
import Greedy

namespace BCert.Row12.Powers
open BCert.Second BCert.Row12.Warm
variable {L : Set Pos} {k a n b N D : ℕ}

/-- Only one earlier width-k window and a binary sequence computed
from row 2k-1 are needed on the right side. -/
noncomputable def allowance (L : Set Pos) (k b N : ℕ) :=
  strides (E L (2*k)) (b-2*k) k +
    strides (selector (field L) (2*k)) b N + 1

theorem atCut (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (hn : n ≤ k)
    (hb : 4*k ≤ b) (loc : b-2*k+2*N=atX (2*k) (endTime k) a) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ allowance L k b N := by
  have h := greedy_bound (secondLaws law) (dRule law) (by omega : 2 ≤ k) hb N
  rw [loc,← asStrides] at h
  rw [actualCount law hk ha]
  exact le_trans (Window.mono hn) h

theorem initialCut (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (hn : n ≤ k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      allowance L k (4*k+2*a) (k*(endTime k-1)) :=
  atCut law hk ha hn (by omega) (location k a)

theorem required (law : IsPSet L) (hk : 5 ≤ k) (busy : Busy L k D)
    (ha : 1 ≤ a) (fit : a+n < k) (wide : k ≤ n^D)
    (hb : 4*k ≤ b) (loc : b-2*k+2*N=atX (2*k) (endTime k) a) :
    n ≤ 22 * allowance L k b N :=
  le_trans (busy a n ha fit wide)
    (Nat.mul_le_mul_left _ (atCut law hk ha (by omega) hb loc))

#print axioms atCut
#print axioms initialCut
#print axioms required
end BCert.Row12.Powers
