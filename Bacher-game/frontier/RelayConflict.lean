import RelayPair

namespace BCert.CrossLag
open Row12
variable {L : Set Pos} {k r k' : ℕ}

def distance (r : ℕ) := r * (2*(r-2)+1)

theorem factor (hr : 3 ≤ r) :
    distance r + 1 = (r-1)*(2*(r-1)+1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [distance,show 3+s-2=1+s by omega,show 3+s-1=2+s by omega]
  ring

theorem gate (hr : 3 ≤ r) (ev : k/r%2=0) :
    (2*(k+distance r))/(2*r)%2=1 := by
  rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 2),distance,
      Nat.add_mul_div_left _ _ (by omega)]
  omega

theorem crossed (law : IsPSet L) (hr : 3 ≤ r) (h : far k r) (ev : k/r%2=0)
    (a : init L (k-2) (r+1)) (b : init L (k-1) r) (c : init L k (r-1))
    (d : ¬init L k r) (e : init L (k+distance r) (r-1)) :
    ¬init L (k+distance r+1) r := by
  obtain ⟨_,neg,next⟩ := firstGroup law hr h a b c
  have yes : E L (2*r) (2*k) := by
    by_contra bad
    exact d (next.mpr bad)
  have far' : far (k+distance r) r := by unfold far at *;omega
  have high : T (2*r) ≤ 2*k :=
    le_trans (smallBound (by omega : (2*r+4)%2=0) (by omega)) (by unfold far at h;omega)
  have lower : T (2*(r-1)) ≤ 2*k :=
    le_trans (smallBound (by omega : (2*r+4)%2=0) (by omega)) (by unfold far at h;omega)
  have z : ¬E L (2*r) (2*(k+distance r)) := by
    rw [show 2*(k+distance r)=2*k+2*r*(2*(r-2)+1) by unfold distance;ring,
        backwards law (by omega) (by omega) (by omega) high]
    exact fun no => no yes
  have w : E L (2*(r-1)) (2*(k+distance r+1)) := by
    rw [show 2*(k+distance r+1)=2*k+2*(r-1)*(2*(r-1)+1) by
      rw [Nat.add_assoc k (distance r) 1,factor hr];ring,
      backwards law (by omega) (by omega) (by omega) lower]
    exact neg
  have g := mixedAt law (by omega) (by omega) (by omega)
    (by omega : T (2*r) ≤ 2*(k+distance r)) (gate hr ev) z
  exact fun lit => secondGroup law hr far' e lit g w

#print axioms factor
#print axioms gate
#print axioms crossed
end BCert.CrossLag
