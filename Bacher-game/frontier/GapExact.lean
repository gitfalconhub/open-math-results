import GapApply
import GapComplete

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

open Row12 Row12.Powers Row12.Warm
variable {L : Set Pos} {k a : Nat}

theorem blank (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (u : Nat) :
    ¬ E L (2*k) (finish k a+2*u) := by
  have h := Nat.mul_le_mul_right (2*Early.horizon k) (show 2*k-1 ≤ 2*k by omega)
  have tall : (2*k-1)*(2*Early.horizon k) ≤ finish k a+2*u := by
    unfold finish Travel.slot
    omega
  have regular := Early.ready law hk tall
  rw [Phase,if_pos (by omega)] at regular
  have odd : (finish k a+2*u)%2=1 := by
    unfold finish Travel.slot
    rw [Nat.mul_assoc]
    omega
  have far : 2*(2*k)<finish k a+2*u := by
    have d := Nat.mul_le_mul_left (2*k)
      (show 2 ≤ 2*Early.horizon k by unfold Early.horizon; omega)
    unfold finish Travel.slot
    omega
  exact fun e => ((stepE law (by omega) far).mp e).1 (regular.1.mpr odd)

theorem full (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) :
    changes (Ends.atHeap L k) a k = across (E L (2*k)) (2*k) (finish k a) := by
  rw [ending L k ha]
  exact all_edges (blank law hk ha) (by omega)

/-- Exact balance after extending the ordinary sample to k edges. -/
theorem identity (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a)
    {b m x : Nat} (ht : 2*k=b+m+1) (le : x ≤ finish k a) :
    changes (Ends.atHeap L k) a k + mass (E L) b (2*k) (finish k a) m +
      credits (E L) b (2*k) x (m+1) (finish k a-x) =
    mass (E L) b (2*k) x (m+1) + charges (E L) b (2*k) x (m+1) (finish k a-x) := by
  rw [full law hk ha]
  have cmp := exact_top (E L) b (2*k) x m (finish k a-x) ht
  rw [Nat.add_sub_of_le le] at cmp
  exact cmp

#print axioms blank
#print axioms full
#print axioms identity
end
end BCert.GapCut
