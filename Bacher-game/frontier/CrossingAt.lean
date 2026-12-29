import CrossingCore
import FastProject

namespace BCert.CrossingTime
open Advance Row12 Row12.Travel
variable {L : Set Pos} {k j r : Nat}

/-- The costs can be checked on row 2k−4 even if it is still
unsettled away from the three windows. -/
theorem exact_step (law : IsPSet L) (p : Band k j r)
    (active : Ready (Early.board L) k j r) :
    Travel.sample L k j r ↔ Travel.sample L k (j-1) r := by
  have b := p.late
  have h := preserved _ (view (Early.laws law) p active)
  simp only [tile,col,show 2*j+1-1=2*j by omega,
      show 2*j+1-3=2*(j-1) by omega,Nat.sub_zero,Nat.add_sub_cancel] at h
  exact h

theorem backward (law : IsPSet L) (p : Band k j r)
    (active : Ready (Early.board L) k j r)
    (hit : E L (2*k-1) (slot k j r-2)) :
    E L (2*k-1) (slot k (j-1) r) := by
  have b := p.late
  have h := carried _ (view (Early.laws law) p active)
  have on : col k j r 1 22 = slot k j r - 2 := by
    unfold col slot
    rw [show 2*j+1-1=2*j by omega]
    omega
  have last : col k j r 3 24 = slot k (j-1) r := by
    unfold col slot
    rw [show 2*j+1-3=2*(j-1) by omega,Nat.add_sub_cancel]
  simp only [tile,on,last] at h
  exact h hit

/-- It is enough to have a settled tail in row 2k−4. -/
def Tail (L : Set Pos) (k j r : Nat) :=
  ∀ x ≥ slot k (j-1) r - 4, Regular (Early.board L) (2*k-4) x

theorem Tail.forward {j' r' : Nat} (p : Tail L k j r)
    (hj : j≤j') (hr : r≤r') : Tail L k j' r' := by
  intro x h
  apply p
  have s := Nat.mul_le_mul_left (2*k) (show 2*(j-1) ≤ 2*(j'-1) by omega)
  unfold slot at *
  omega

theorem Tail.ready (p : Tail L k j r) (b : Band k j r) :
    Ready (Early.board L) k j r := by
  intro t z ok
  apply p
  have u := b.late
  have v := b.fit
  obtain ⟨h,n⟩ := (Bool.and_eq_true _ _).mp ok
  simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at n
  obtain ⟨t1,t2,z1,z2⟩ := of_decide_eq_true h
  unfold col slot
  by_cases high : 20 ≤ z
  · have e := Nat.mul_le_mul_left (2*k) (show 2*(j-1) ≤ 2*j+1-t by omega)
    omega
  have e := Nat.mul_le_mul_left (2*k) (show 2*(j-1)+1 ≤ 2*j+1-t by omega)
  rw [Nat.mul_add,Nat.mul_one] at e
  omega

#print axioms exact_step
#print axioms backward
#print axioms Tail.ready
end BCert.CrossingTime
