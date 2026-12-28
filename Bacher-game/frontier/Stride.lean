import Mathlib

/-!
Elementary size estimates for a block of reciprocal differences.
W controls the relative width. D is the constant at the preceding power.
-/
namespace BCert.Chain.Poly

def stepSize (W D T r : ℕ) := T * 3^(r+2) * D * 2 * W

def factor (r h : ℕ) := (r+1).factorial * h^(r+1)

def newBound (W D T r : ℕ) :=
  let h := stepSize W D T r
  D*((2*W+(r+2))*h) + T*factor r h + 1

theorem large_step {W D T : ℕ} (pw : 0 < W) (pd : 0 < D) (pt : 0 < T) (r : ℕ) :
    0 < stepSize W D T r := by
  unfold stepSize
  positivity

theorem quantitative {W D T r C x : ℕ}
    (pw : 0 < W) (pd : 0 < D) (pt : 0 < T) (pr : 1 ≤ r)
    (low : x^(r+1) < D*C)
    (high : newBound W D T r*C ≤ x^(r+2)) :
    let h := stepSize W D T r
    let N := x/(W*h)
    N*h*W ≤ x ∧
    (N+(r+2))*h ≤ 2*x ∧
    T*(C*factor r h) ≤ x^(r+2) ∧
    T*(3*x)^(r+2) ≤ N*(C*factor r h) := by
  let h := stepSize W D T r
  let N := x/(W*h)
  have ph : 0 < h := large_step pw pd pt r
  have wh := Nat.mul_pos pw ph
  have fit : (2*W+(r+2))*h ≤ x := by
    have c : 0 < D*C := lt_of_le_of_lt (Nat.zero_le _) low
    apply Nat.le_of_mul_le_mul_left _ c
    calc
      D*C*((2*W+(r+2))*h) = D*((2*W+(r+2))*h)*C := by ring
      _ ≤ newBound W D T r*C := by
        apply Nat.mul_le_mul_right
        unfold newBound h
        dsimp only
        omega
      _ ≤ x^(r+2) := high
      _ = x^(r+1)*x := pow_succ x (r+1)
      _ ≤ D*C*x := Nat.mul_le_mul_right _ low.le
  have size : W*h ≤ x := le_trans (Nat.mul_le_mul_right h (by omega)) fit
  have cap : N*(W*h) ≤ x := Nat.div_mul_le_self _ _
  have lower : x ≤ 2*W*N*h := by
    have p : 1 ≤ N := (Nat.le_div_iff_mul_le wh).mpr (by simpa using size)
    have m : W*h ≤ N*(W*h) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (W*h) p
    have bound : x < (N+1)*(W*h) := by
      rw [mul_comm (N+1)]
      exact Nat.lt_mul_div_succ _ wh
    rw [Nat.succ_mul] at bound
    rw [show 2*W*N*h=2*(N*(W*h)) by ring]
    omega
  have short : N*h*W ≤ x := by rwa [show N*h*W=N*(W*h) by ring]
  have right : (N+(r+2))*h ≤ 2*x := by
    have p : N*h ≤ N*h*W := by
      simpa only [mul_one] using Nat.mul_le_mul_left (N*h) (show 1 ≤ W from pw)
    have q : (r+2)*h ≤ x := le_trans (Nat.mul_le_mul_right _ (by omega)) fit
    rw [Nat.add_mul]
    omega
  have upper : T*(C*factor r h) ≤ x^(r+2) := by
    rw [show T*(C*factor r h)=T*factor r h*C by ring]
    apply le_trans _ high
    apply Nat.mul_le_mul_right
    unfold newBound h
    dsimp only
    omega
  have square : h*h ≤ factor r h := by
    have p : h^2 ≤ h^(r+1) := Nat.pow_le_pow_right ph (by omega)
    rw [sq] at p
    exact le_trans p (by
      simpa only [one_mul,factor] using Nat.mul_le_mul_right (h^(r+1))
        (show 1 ≤ (r+1).factorial from Nat.factorial_pos _))
  refine ⟨short,right,upper,?_⟩
  calc
    T*(3*x)^(r+2) = T*3^(r+2)*(x^(r+1)*x) := by
      rw [mul_pow,←pow_succ x (r+1),mul_assoc]
    _ ≤ T*3^(r+2)*(D*C*(2*W*N*h)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul low.le lower)
    _ = N*(C*(h*h)) := by unfold h stepSize;ring
    _ ≤ N*(C*factor r h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ square)

#print axioms quantitative
end BCert.Chain.Poly
