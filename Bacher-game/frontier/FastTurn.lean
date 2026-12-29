import FastCorner

/-!
The old collision proof uses two points of a closed quotient.
At the new boundary only one is available. The lag on the other
side of the collision and the first-column lemma replace the second.
-/
namespace BCert.Advance.Fast
open Field

structure Zone (m b : Nat) : Prop where
  hm : 17 ≤ m
  om : m%2=1
  hb : 8 ≤ b
  eb : b%2=0
  low : m+3 ≤ 3*b
  high : 2*b ≤ m-1

variable {L : Field} {m b t z y x : Nat}

theorem Zone.space (q : Zone m b) : 4*m+8*b ≤ m*b := by
  have a := Nat.mul_le_mul_left m q.hb
  have c := Nat.mul_le_mul_right b q.hm
  omega

theorem Zone.early (q : Zone m b) (R : Laws L)
    (prev : ∀ j ≥ (m-6)*(b-2)+1, Regular L (m-5) j)
    (oz : z%2=1) (lo : (b-3)*m+4 ≤ z) (up : z ≤ (b-2)*m-2*b+3)
    (lag : E L (m-2) (z+m-2)) :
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
  let base := (m-3)*(b-2)
  have eq : base=m*b-2*m-3*b+6 := by
    unfold base
    rw [Nat.sub_mul,Nat.mul_sub]
    omega
  have be : base%2=0 := by unfold base;rw [Nat.mul_mod,show (b-2)%2=0 by omega,Nat.mul_zero]
  have g0 (u : Nat) (l : base ≤ u) (h : u ≤ z-1) :
      u/(m-3)%2=0 := by
    apply q0 (b:=b-2) (by omega)
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
      omega
    rw [show b-2+1=b-1 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
    omega
  have g (u : Nat) (l : base ≤ u) (l' : z-3 ≤ u) (h : u ≤ z-1) (eu : u%2=0) :
      D L (m-3) u := by
    have nd := (dOff R (by omega : 2 ≤ m-3) (by omega : 2*(m-3)<u-1)
      ((f (u-1) (by omega) (by omega)).mpr (by omega))).1
    exact (R.right (by omega) (by omega)).mpr
      ⟨fun d => (by omega : ¬u%2=1) ((f u (by omega) h).mp d),nd,
        switchOff R (by omega) (by omega) (g0 u (by omega) h)⟩
  have a1 := dOff R (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<z-1)
    (g (z-1) (by omega) (by omega) (by omega) (by omega))
  have open1 : (z-1)/(m-1)%2=1 := by
    apply q1 (b:=b-3) (by omega)
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
      omega
    rw [show b-3+1=b-2 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
    omega
  intro bad
  have off : H L (m-1) (z-2) := by
    apply Classical.byContradiction
    intro no
    exact noPrevious R (by omega) (by omega) open1 a1.1 a1.2 no (by omega) bad
  have root := (f (z-2) (by omega) (by omega)).mpr (by omega)
  by_cases far : base ≤ z-3
  · have a3 := dOff R (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<z-3)
      (g (z-3) far (by omega) (by omega) (by omega))
    have noG := (dOff R (by omega : 2 ≤ m-3) (by omega : 2*(m-3)<z-2) root).1
    exact hOff R (by omega : 3 ≤ m-1) (by omega : 2*(m-1)<z-2) noG a3.1 off
  have near : z=base+1 := by omega
  have hot : (z-2)/(m-2)%2=1 := by
    apply q1 (b:=b-3) (by omega)
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega
    rw [show b-3+1=b-2 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega
  let u := z+(m-3)-1
  have entry : u=(m-3)*(b-1) := by
    unfold u;rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega
  have ueq : u=m*b-m-3*b+3 := by omega
  have ua : u/(m-3)%2=1 := by
    rw [entry,Nat.mul_div_cancel_left _ (by omega : 0<m-3)];omega
  have ub : (u-1)/(m-3)%2=0 := by
    apply q0 (b:=b-2) (by omega)
    · exact (show base ≤ u-1 by omega)
    rw [show b-2+1=b-1 by omega];omega
  have uc : (u-1)/(m-4)%2=1 := by
    apply q1 (b:=b-1) (by omega)
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega
    rw [show b-1+1=b by omega,Nat.sub_mul];omega
  have cold : u/(m-2)%2=0 := by
    apply q0 (b:=b-2) (by omega)
    · rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega
    rw [show b-2+1=b-1 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega
  have ue : u%2=0 := by rw [entry,Nat.mul_mod,show (m-3)%2=0 by omega];simp
  have north := corner R (by omega : 6≤m-3) (by omega : 3*(m-3)+2≤u)
    (by omega) ue ua ub uc (fun j hj => pin _ (by
      rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega))
  rw [show u+1=z+(m-3) by omega] at north
  have no := protrusion R (by omega : 6≤m-3) (by omega : 3*(m-3)+2≤z)
  rw [show m-3+1=m-2 by omega,show m-3+2=m-1 by omega,
      show z+(m-3)+1=z+m-2 by omega] at no
  exact no root hot off north cold lag

#print axioms Zone.early
end BCert.Advance.Fast
