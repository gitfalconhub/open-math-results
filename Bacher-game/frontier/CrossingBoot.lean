import CrossingAt

namespace BCert.CrossingTime
open Advance Row12 Row12.Travel
variable {L : Set Pos} {i k j r b n : Nat}

theorem twoSteps (law : IsPSet L) (e : i%2=0) (li : 12 ≤ i)
    (hb : 4 ≤ b) (eb : b%2=0) (lt : b < i-2)
    (pf : ∀ x ≥ (i-1)*(b-1), Regular (Early.board L) (i-2) x) :
    ∀ x ≥ (i-1)*b+1, Regular (Early.board L) i x := by
  have n := Nat.mul_le_mul_left (i-1) hb
  apply (Early.prior law).push (by omega) e (by omega)
  exact (Early.prior law).single (by omega) (by omega) hb eb (by omega) pf

/-- An earlier settled tail in row 2k−4 forces a settled tail in
the target row, independently of the usual time bound. -/
theorem boot (law : IsPSet L) (p : Band k j r) (ready : Tail L k j r) :
    ∀ x ≥ (2*k-1)*(2*j+4)+1, Regular (Early.board L) (2*k) x := by
  obtain ⟨l,f,u,h⟩ := p
  have first : ∀ x ≥ (2*k-3)*(2*j+2)+1, Regular (Early.board L) (2*k-2) x := by
    apply twoSteps (i:=2*k-2) (b:=2*j+2) law
      (by omega) (by omega) (by omega) (by omega) (by omega)
    intro x hx
    apply ready
    change (2*k-3)*(2*j+1) ≤ x at hx
    have ex : (2*k-3)*(2*j+1)+3*(2*j+1) = 2*k*(2*j+1) := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    rw [show 2*j+1=2*(j-1)+3 by omega, Nat.mul_add (2*k)] at ex
    rw [show 2*j+1=2*(j-1)+3 by omega] at hx
    unfold slot
    omega
  apply twoSteps (i:=2*k) (b:=2*j+4) law (by omega) (by omega) (by omega) (by omega) (by omega)
  intro x hx
  apply first
  have a := Nat.mul_le_mul_right (2*j+2) (show 2*k-3≤2*k-1 by omega)
  change (2*k-1)*(2*j+3) ≤ x at hx
  rw [show 2*j+3=2*j+2+1 by omega, Nat.mul_add _ _ 1, Nat.mul_one] at hx
  omega

#print axioms boot
end BCert.CrossingTime
