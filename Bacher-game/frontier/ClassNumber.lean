import ClassSimultaneous
import ThirdGame

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Quantitative use of a small error rate. The denominator is chosen
before the common modulus and before the label or interval. -/
open Window Row12 Row12.Progression Row12.Warm

def accuracy (H T : ℕ) := ((3*H+1)*(6*H+1)*2)*T

theorem lose_two {H T n V e m : ℕ} (p : 0<H)
    (bound : 2*H*n ≤ (6*H+1)*(V+2*e)) (few : accuracy H T * e < m)
    (length : m ≤ T*n) : H*n ≤ (3*H+1)*V := by
  have q := lt_of_lt_of_le few length
  unfold accuracy at q
  rw [Nat.mul_comm _ T,Nat.mul_assoc] at q
  have tiny := Nat.lt_of_mul_lt_mul_left q
  by_contra neg
  have le : (3*H+1)*V ≤ H*n := by omega
  have vv : (6*H+1)*(H*n)+H*n < (6*H+1)*(H*n)+H*n := by
    calc
      _ = (3*H+1)*(2*H*n) := by ring
      _ ≤ (3*H+1)*((6*H+1)*(V+2*e)) := Nat.mul_le_mul_left _ bound
      _ = (6*H+1)*((3*H+1)*V)+((3*H+1)*(6*H+1)*2)*e := by ring
      _ < _ := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ le)
        (lt_of_lt_of_le tiny (Nat.le_mul_of_pos_left _ p))
  exact (lt_irrefl _ vv)

theorem long_enough {p j T n : ℕ} (scale : 0<T) (gt : T<p) (pj : 0<j)
    (fit : p^(j*3+1) ≤ T*n) : p^(j+2) ≤ n := by
  have h : T*p^(j+2) ≤ T*n := by
    calc
      _ ≤ p*p^(j+2) := Nat.mul_le_mul_right _ gt.le
      _ = p^(j+2+1) := by rw [pow_succ p (j+2),Nat.mul_comm]
      _ ≤ p^(j*3+1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := fit
  exact Nat.le_of_mul_le_mul_left h scale

#print axioms lose_two
#print axioms long_enough
end
end BCert.Cylinder
