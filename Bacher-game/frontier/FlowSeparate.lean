import FlowApart
import PackGame
import SweepGame

namespace BCert.Counterflow
open BCert.Row12 BCert.Row12.Horizon BCert.Row12.Powers
variable {L : Set Pos} {k a j : ℕ}

theorem upper_read (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (fit : a+j<k) :
    (read L k a).H 2 0 (20+2*j) ↔ earlyUpper L k (a+j) := by
  rw [← earlyBeam law hk]
  have eq := (zone law hk).light (by omega : 1≤a+j) (by omega)
  apply Iff.trans _ eq
  simp only [read,excerpt,col,Advance.Fast.site,Nat.sub_zero]
  rw [Nat.mul_comm (fastTime k - 1)]
  rw [show 2*k*(fastTime k-1)+2*(a+1)+(20+2*j)-24 =
    2*k*(fastTime k-1)+2*(a+j)-2 by omega]

/-- If the four final sites at offsets 2, 3, 4 and 6 read 0100 and the earlier
upper bit is one, the two indicated later fills cannot coexist. -/
theorem separate (law : IsPSet L) (hk : 12≤k) (dv : k%3 ≠ 0)
    (lo : 17 ≤ a) (hi : a+19 ≤ width k)
    (bright : earlyUpper L k (a+1))
    (dark : ¬ Ends.atHeap L k (a+2)) (out : Ends.atHeap L k (a+3))
    (before : ¬ Ends.atHeap L k (a+4)) (after : ¬ Ends.atHeap L k (a+6))
    (one : earlyFill L k (a+5)) (two : earlyFill L k (a+9)) : False := by
  have bound : a+9 < k := by unfold width at hi;omega
  have mid := Sweep.Play.meet law hk (by omega) (by omega) out
  have no (j : ℕ) (ok : j≤9) (off : ¬Ends.atHeap L k (a+j)) :
      ¬earlyFill L k (a+j) := fun u =>
    off ((earlyUpdate law hk (by omega) (by omega)).mpr (.inr (.inl u)))
  have dark' : ¬earlyLower L k (a+2) := fun h =>
    dark (fast_mono law hk (by omega) (by omega) h)
  have fill (j : ℕ) (ok : j≤9) := see (a:=a) (j:=j) law hk (by omega) (by omega)
  exact fourApart (read L k a) (rules (temperature law) (strip dv lo hi))
    ((upper_read (a:=a) (j:=1) law hk (by omega) (by omega)).mpr bright)
    (fun h => dark' ((prior L k a 2).mp h))
    (mid.imp (fill 3 (by decide)).mpr (prior L k a 3).mpr)
    (fun h => no 4 (by decide) before ((fill 4 (by decide)).mp h))
    (fun h => no 6 (by decide) after ((fill 6 (by decide)).mp h))
    ((fill 5 (by decide)).mpr one)
    ((fill 9 (by decide)).mpr two)

#print axioms upper_read
#print axioms separate
end BCert.Counterflow
