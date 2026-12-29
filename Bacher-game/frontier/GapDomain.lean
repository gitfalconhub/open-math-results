import GameVertical
import Hollows
import GapDescent

/-! The middle coordinates satisfy the hypotheses on every
ordinary edge. In the range of times used below the northern
gates either start closed or have just crossed a quotient. -/
namespace BCert.Row12.Crossing
open Travel BCert.Row12.Warm Early BCert.Window BCert.Second BCert.Second.Gap
open scoped Classical
variable {L : Set Pos} {k j a n r : ℕ}

theorem band_ok (hk : 5 ≤ k) (hj : 1 ≤ j) (hr : 1 ≤ r) (up : r<k) :
    Band (2*k) (mid k j r) := by
  have h := Nat.mul_le_mul_left (2*k) (show 3≤2*j+1 by omega)
  have z : mid k j r+2*k=2*k*(2*j+2)+2*r := by
    unfold mid
    ring
  constructor
  · omega
  · unfold mid
    omega
  · rw [mid,show 2*k*(2*j+1)+2*r-1=2*k*(2*j+1)+(2*r-1) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  · rw [mid,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  · rw [z,show 2*k*(2*j+2)+2*r-1=2*k*(2*j+2)+(2*r-1) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  rw [z,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
  omega

theorem seam_ok (law : IsPSet L) (hk : 5 ≤ k) (hj : j < horizon k)
    (up : r+1<k) :
    Gap.seam (field L) (2*k) (mid k j r) := by
  have l := secondLaws law
  have u : j+1 ≤ k := by unfold horizon at hj;omega
  by_cases h : r+j+1<k
  · left
    have z : mid k j r+2*k=(2*k-1)*(2*j+2)+(2*r+2*j+2) := by
      rw [mid,Nat.sub_mul,Nat.one_mul]
      have t := Nat.mul_le_mul_right (2*j+2) (show 1≤2*k by omega)
      rw [show 2*k*(2*j+2)=2*k*(2*j+1)+2*k by ring] at t ⊢
      omega
    constructor
    · apply l.ban (by omega)
      rw [z,show (2*k-1)*(2*j+2)+(2*r+2*j+2)-2=(2*k-1)*(2*j+2)+(2*r+2*j) by omega,
        Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
      omega
    apply l.ban (by omega)
    rw [z,show (2*k-1)*(2*j+2)+(2*r+2*j+2)-1=(2*k-1)*(2*j+2)+(2*r+2*j+1) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  right
  have z : mid k j r=(2*k-1)*(2*j+2)+(2*r+2*j+2-2*k) := by
    rw [mid,Nat.sub_mul,Nat.one_mul]
    have t := Nat.mul_le_mul_right (2*j+2) (show 1≤2*k by omega)
    rw [show 2*k*(2*j+2)=2*k*(2*j+1)+2*k by ring] at t ⊢
    omega
  refine ⟨l.ban (by omega) ?_,.inr (l.ban (by omega) ?_)⟩
  · rw [z,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  rw [z,Nat.add_assoc,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
  omega

theorem step_mid (k j r : ℕ) : mid k j (r+1)=mid k j r+2 := by unfold mid;omega

theorem old_eq (L : Set Pos) (k j r : ℕ) :
    old (field L) (2*k) (mid k j r) = Travel.sample L k j r := by
  change E L (2*k) (mid k j r-2*k) = E L (2*k) (slot k j r)
  rw [show mid k j r = slot k j r + 2*k by unfold mid slot;ring,Nat.add_sub_cancel]

theorem out_eq (L : Set Pos) (k j r : ℕ) :
    out (field L) (2*k) (mid k j r) = Travel.sample L k (j+1) r := by
  change E L (2*k) (mid k j r+2*k) = E L (2*k) (slot k (j+1) r)
  rw [slot_mid]

#print axioms band_ok
#print axioms seam_ok
#print axioms old_eq
#print axioms out_eq

end BCert.Row12.Crossing
