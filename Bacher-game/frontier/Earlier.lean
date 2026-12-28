import EarlyModel

/-! A defect in the final odd block forces a defect two blocks back.
    The earlier even block already has the regular D pattern. -/
namespace BCert.Advance
open Field

structure Zone (m b : Nat) : Prop where
  hm : 17 ≤ m
  om : m%2=1
  hb : 8 ≤ b
  eb : b%2=0
  low : m+7 ≤ 3*b
  high : 2*b ≤ m-1

variable {L : Field} {m b t z y x : Nat}

theorem Zone.space (q : Zone m b) : 4*m+8*b ≤ m*b := by
  have a := Nat.mul_le_mul_left m q.hb
  have c := Nat.mul_le_mul_right b q.hm
  omega

theorem Zone.early (q : Zone m b) (R : Laws L)
    (prev : ∀ j ≥ (m-6)*(b-2)+1, Regular L (m-5) j)
    (oz : z%2=1) (lo : (b-3)*m+4 ≤ z) (up : z ≤ (b-2)*m-2*b+3) :
    ¬E L (m-1) z := by
  have bg := q.space
  obtain ⟨hm,om,hb,eb,low,high⟩ := q
  rw [Nat.mul_comm (b-3),Nat.mul_sub] at lo
  rw [Nat.mul_comm (b-2),Nat.mul_sub] at up
  have pin : ∀ j ≥ (m-4)*(b-2), Regular L (m-4-1) j := by
    intro j hj
    apply prev
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub] at hj ⊢
    omega
  have f (u : Nat) (l : z-4 ≤ u) (h : u ≤ z-1) :
      D L (m-4) u ↔ u%2=1 := by
    apply toggleD R (by omega) (by omega) (by omega) (by omega) (by omega) pin
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
      omega
    rw [show b-2+1=b-1 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
    omega
  have g0 (u : Nat) (l : z-4 ≤ u) (h : u ≤ z-1) :
      u/(m-3)%2=0 := by
    apply q0 (b:=b-2) (by omega)
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
      omega
    rw [show b-2+1=b-1 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
    omega
  have g (u : Nat) (l : z-3 ≤ u) (h : u ≤ z-1) (eu : u%2=0) :
      D L (m-3) u := by
    have nd := (dOff R (by omega : 2 ≤ m-3) (by omega : 2*(m-3)<u-1)
      ((f (u-1) (by omega) (by omega)).mpr (by omega))).1
    exact (R.right (by omega) (by omega)).mpr
      ⟨fun d => (by omega : ¬u%2=1) ((f u (by omega) h).mp d),nd,
        switchOff R (by omega) (by omega) (g0 u (by omega) h)⟩
  have a1 := dOff R (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<z-1)
    (g (z-1) (by omega) (by omega) (by omega))
  have a3 := dOff R (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<z-3)
    (g (z-3) (by omega) (by omega) (by omega))
  have noG := (dOff R (by omega : 2 ≤ m-3) (by omega : 2*(m-3)<z-2)
    ((f (z-2) (by omega) (by omega)).mpr (by omega))).1
  have noH := hOff R (by omega : 3 ≤ m-1) (by omega : 2*(m-1)<z-2) noG a3.1
  have open1 : (z-1)/(m-1)%2=1 := by
    apply q1 (b:=b-3) (by omega)
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
      omega
    rw [show b-3+1=b-2 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
    omega
  exact noPrevious R (by omega) (by omega) open1 a1.1 a1.2 noH (by omega)

#print axioms Zone.early
end BCert.Advance
