import FastGame
import FastOutput
import ClockGame

namespace BCert.Row12.Powers
open BCert.Advance.Fast BCert.Window BCert.Window.Directed
open BCert.Row12.Travel Progression

variable {L : Set Pos} {k r b : ℕ}

def fastTime (k : ℕ) := 2*(k/3+1)

theorem fast_time (k : ℕ) (hk : 1≤k) :
    Advance.Fast.count (2*k-1) = fastTime k := by
  unfold Advance.Fast.count fastTime
  omega

theorem zone (law : IsPSet L) (hk : 12≤k) :
    Top (Early.board L) (2*k) (fastTime k) := by
  refine ⟨by omega,by omega,by unfold fastTime;omega,by unfold fastTime;omega,
    by unfold fastTime;omega,by unfold fastTime;omega,?_,?_,?_⟩
  · intro j lo ev
    rw [←fast_time k (by omega)] at lo
    exact Faster.clear law (by omega) (by omega) lo ev
  · intro j lo
    apply Faster.even law (by omega) (by omega)
    rw [show 2*k-2-1=2*k-3 by omega]
    have c := Nat.mul_le_mul_left (2*k-3)
      (show Advance.Fast.count (2*k-3) ≤ fastTime k by unfold Advance.Fast.count fastTime;omega)
    omega
  intro j lo
  rw [←fast_time k (by omega)] at lo
  exact Faster.even law (by omega) (by omega) lo

theorem read_at (law : IsPSet L) (hk : 8≤k)
    (low : fastTime k ≤ b) (up : b ≤ 2*Early.horizon k) (even : b%2=0) :
    endRead (Early.board L) (2*k) b = Ends.atHeap L k := by
  funext j
  rw [heap_sample]
  unfold endRead Travel.sample Travel.slot
  change E L (2*k) (2*k*b+2*j) = E L (2*k) (2*k*(2*Early.horizon k)+2*j)
  by_cases same : b=2*Early.horizon k
  · rw [same]
  have next : 2*Early.horizon k=b+2 := by unfold fastTime Early.horizon at *;omega
  have hi : Faster.onset (2*k) ≤ 2*k*b+2*j := by
    rw [Faster.onset,if_neg (by omega),if_neg (by omega),fast_time _ (by omega)]
    have v := Nat.mul_le_mul_left (2*k-1) low
    have u := Nat.mul_le_mul_right b (show 1≤2*k by omega)
    have pos : 1≤b := by unfold fastTime at low;omega
    rw [Nat.sub_mul (2*k) 1 b,Nat.one_mul] at v
    omega
  have q := (Faster.shifts law (by omega : 0 < 2*k) hi).1
  rw [next, Nat.mul_add,show 2*k*b+2*k*2+2*j=2*k*b+2*j+2*(2*k) by omega]
  exact propext q.symm

theorem fast_read (law : IsPSet L) (hk : 8≤k) :
    endRead (Early.board L) (2*k) (fastTime k) = Ends.atHeap L k :=
  read_at law hk le_rfl (by unfold fastTime Early.horizon;omega) (by unfold fastTime;omega)

theorem old_read (L : Set Pos) (k : ℕ) :
    endRead (Early.board L) (2*k) (fastTime k-2) = Travel.sample L k (k/3) := by
  rw [show fastTime k-2=2*(k/3) by unfold fastTime;omega]
  rfl

/-- Translate the preceding row by 2 floor(k/3), then append zeros. -/
def carried (L : Set Pos) (k : ℕ) : Word := fun r =>
  r+2*(k/3)<k-1 ∧ Ends.atHeap L (k-1) (r+2*(k/3))

theorem carry_read (law : IsPSet L) (hk : 12≤k) :
    beam (Early.board L) (2*k) (fastTime k) = carried L k := by
  have h := read_at (b:=fastTime k) law (by omega : 8≤k-1)
    (by unfold fastTime;omega) (by unfold fastTime Early.horizon;omega) (by unfold fastTime;omega)
  funext j
  unfold beam carried
  rw [show 2*k-2=2*(k-1) by omega,h,
    show j+fastTime k-2=j+2*(k/3) by unfold fastTime;omega]
  exact propext (and_congr_left fun _ => by omega)

theorem suffix_agreement (law : IsPSet L) (hk : 12≤k) (fit : r<k)
    (lo : k-2*(k/3)≤r) : Ends.atHeap L k r ↔ Travel.sample L k (k/3) r := by
  rw [← fast_read law (by omega : 8≤k), ← old_read]
  exact (zone law hk).retain (Early.laws law) (by omega) (by omega)
    (by unfold fastTime;omega)

theorem drop_transfer (law : IsPSet L) (hk : 12≤k) (hr : 1≤r) (fit : r+1<k)
    (edge : dropAt (Ends.atHeap L k) r) :
    dropAt (Travel.sample L k (k/3)) r ∨ dropAt (carried L k) r ∨
      dropAt (carried L k) (r-1) := by
  rw [← fast_read law (by omega : 8≤k)] at edge
  rw [← old_read,← carry_read law hk]
  exact (zone law hk).drops (Early.laws law) hr (by omega) edge

#print axioms zone
#print axioms read_at
#print axioms fast_read
#print axioms old_read
#print axioms carry_read
#print axioms suffix_agreement
#print axioms drop_transfer
end BCert.Row12.Powers
