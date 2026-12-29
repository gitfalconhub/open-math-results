import GapScreen
import ThirdGame
import ClockGame

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

open Row12 Row12.Powers Row12.Warm
variable {L : Set Pos} {k a n b m x t : Nat}

def guardBit (L : Set Pos) (r u : Nat) :=
  (u/r)%2=1 ∧ ¬D L (r-1) u ∧ ¬H L (r-1) u

theorem game (law : IsPSet L) : Recurs (E L) (H L) :=
  fun _ hr _ hu => stepE law hr hu

theorem gate_game (law : IsPSet L) : Gates (E L) (H L) (guardBit L) := by
  intro r hr u hu
  rw [stepH law hr hu]
  simp only [guardBit,and_assoc]

/-- One column before the first physical sample. -/
def finish (k a : Nat) := Travel.slot k (Early.horizon k) a - 1

theorem ending (L : Set Pos) (k : Nat) (ha : 1 ≤ a) (n : Nat) :
    changes (Ends.atHeap L k) a n =
      changes (sample (E L (2*k)) (finish k a + 1)) 0 n := by
  rw [heap_sample]
  have same : (fun e => Travel.sample L k (Early.horizon k) (a+e)) =
      sample (E L (2*k)) (finish k a + 1) := by
    funext u
    unfold Travel.sample sample finish Travel.slot
    rw [show 2*k*(2*Early.horizon k)+2*a-1+1+2*u =
      2*k*(2*Early.horizon k)+2*(a+u) by omega]
  rw [←same]
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold changes at *
    rw [total,total,Nat.zero_add,ih]
    simp only [delta,Nat.add_assoc]

theorem final_count (law : IsPSet L) (hk : 5 ≤ k)
    (ha : 1 ≤ a) (fit : a+n < k) :
    changes (Ends.atHeap L k) a n ≤ across (E L (2*k)) (2*k) (finish k a) := by
  have d := Nat.mul_le_mul_left (2*k)
    (show 2 ≤ 2*Early.horizon k by unfold Early.horizon; omega)
  have z : 2*(2*k) < finish k a := by unfold finish Travel.slot; omega
  rw [ending L k ha]
  exact compared (game law) (by omega) z (by omega)

theorem signed (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a)
    (fit : a+n < k) (ht : 2*k = b+m+1) (le : x ≤ finish k a) :
    changes (Ends.atHeap L k) a n + mass (E L) b (2*k) (finish k a) m +
      credits (E L) b (2*k) x (m+1) (finish k a-x) ≤
    mass (E L) b (2*k) x (m+1) + charges (E L) b (2*k) x (m+1) (finish k a-x) := by
  have st := exact_top (E L) b (2*k) x m (finish k a-x) ht
  rw [Nat.add_sub_of_le le] at st
  have z := final_count law hk ha fit
  omega

def budget (L : Set Pos) (k a x : Nat) :=
  across (E L (2*k)) (2*k) x +
    total (fun y => bit (event (E L) (guardBit L) (2*k) y)) x (finish k a-x)

theorem earlier (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a)
    (fit : a+n < k) (hx : 2*(2*k)<x) (le : x ≤ finish k a) :
    changes (Ends.atHeap L k) a n ≤ budget L k a x := by
  have h := simple (game law) (gate_game law) (by omega : 3 ≤ 2*k) hx (finish k a-x)
  rw [Nat.add_sub_of_le le] at h
  exact Nat.le_trans (final_count law hk ha fit) h

#print axioms game
#print axioms final_count
#print axioms signed
#print axioms earlier
end
end BCert.GapCut
