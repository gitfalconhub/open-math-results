import Mathlib

/-!
Arithmetic for the equally spaced second-difference windows.
The common width is chosen by integer division. The last endpoint
remains strictly below j*a even though each step includes an extra 1.
-/

namespace BCert.Chain

def windowN (a k : ℕ) := a/(2*k)

def windowA (a k j : ℕ) := (j-1)*a+1+(j-2)*(1+2*windowN a k)

theorem window_fit {a k j : ℕ} (hk : 2≤k) (hj : 2≤j) (le : j≤k)
    (big : 2*k*(2*k+1)≤a) :
    0 < windowN a k ∧ a ≤ (2*k+1)*windowN a k ∧
    (j-1)*a < windowA a k j ∧
    windowA a k j+1+2*windowN a k < j*a ∧
    windowA a k j+1+2*windowN a k+a = windowA a k (j+1) := by
  have pk : 0 < 2*k := by omega
  have nlo : 2*k+1 ≤ windowN a k := by
    unfold windowN
    apply (Nat.le_div_iff_mul_le pk).mpr
    rwa [Nat.mul_comm]
  have div : 2*k*windowN a k + a%(2*k) = a := Nat.div_add_mod a (2*k)
  have rem := Nat.mod_lt a pk
  have cover : a ≤ (2*k+1)*windowN a k := by
    rw [Nat.add_mul,one_mul]
    omega
  have last : (k-1)*(1+2*windowN a k)+1+2*windowN a k =
      2*k*windowN a k+k := by
    calc
      _ = ((k-1)+1)*(1+2*windowN a k) := by ring
      _ = _ := by rw [show k-1+1=k by omega]; ring
  have span : (j-1)*(1+2*windowN a k)+1 < a := by
    have mono := Nat.mul_le_mul_right (1+2*windowN a k) (show j-1 ≤ k-1 by omega)
    omega
  have right : windowA a k j+1+2*windowN a k =
      (j-1)*a+((j-1)*(1+2*windowN a k)+1) := by
    unfold windowA
    rw [show j-1=j-2+1 by omega]
    ring
  have split : (j-1)*a+a = j*a := by
    rw [← Nat.succ_mul,show (j-1).succ=j by omega]
  refine ⟨by omega,cover,?_,?_,?_⟩
  · unfold windowA
    omega
  · rw [right,← split]
    exact Nat.add_lt_add_left span _
  rw [right]
  unfold windowA
  rw [show j+1-1=j by omega,show j+1-2=j-1 by omega]
  omega

theorem window_bounds {a k j s : ℕ} (hk : 2≤k) (hj : 2≤j) (le : j≤k)
    (big : 2*k*(2*k+1)≤a) (small : k*k*k*(2*k+1)*(2*k+1)<s)
    (high : 6*s≤a*a) :
    6*(s*a-1) ≤ windowA a k j*windowA a k j*windowA a k j ∧
    (windowA a k j+1)*(windowA a k j+1+windowN a k)*
      (windowA a k j+1+2*windowN a k) ≤ (s*a-1)*windowN a k*windowN a k := by
  obtain ⟨_,cover,left,right,_⟩ := window_fit hk hj le big
  have pa : 0 < a := lt_of_lt_of_le
    (Nat.mul_pos (by omega : 0 < 2*k) (by omega : 0 < 2*k+1)) big
  have lo : a ≤ windowA a k j := by
    have h := Nat.mul_le_mul_right a (show 1 ≤ j-1 by omega)
    omega
  have hi : windowA a k j+1+2*windowN a k ≤ k*a :=
    le_trans right.le (Nat.mul_le_mul_right a le)
  have coeff : k*k*k*(2*k+1)*(2*k+1)*a ≤ s*a-1 := by
    have h := Nat.mul_lt_mul_of_pos_right small pa
    omega
  constructor
  · calc
      6*(s*a-1) ≤ 6*(s*a) := Nat.mul_le_mul_left 6 (Nat.sub_le _ _)
      _ = 6*s*a := (Nat.mul_assoc _ _ _).symm
      _ ≤ a*a*a := Nat.mul_le_mul_right a high
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul lo lo) lo
  calc
    _ ≤ k*a*(k*a)*(k*a) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hi
    _ = k*k*k*a*a*a := by ring
    _ ≤ k*k*k*a*((2*k+1)*windowN a k)*((2*k+1)*windowN a k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ cover) cover
    _ = k*k*k*(2*k+1)*(2*k+1)*a*windowN a k*windowN a k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ coeff)

#print axioms window_fit
#print axioms window_bounds

end BCert.Chain
