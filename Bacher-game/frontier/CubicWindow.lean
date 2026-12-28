import EightParity
import Majorant

/-!
Apply eight_parity to C/(y+12i) for i = 0,...,7.
A second difference at z is 288 C / (z (z+12) (z+24)).
-/
namespace BCert.Chain

private def values (C y i : ℕ) : ℚ := (C : ℚ) / ↑(y+12*i)

private theorem sample_round (C y i : ℕ) (py : 0 < y) :
    ((C/(y+12*i) : ℕ) : ℚ) ≤ values C y i ∧
    values C y i < ((C/(y+12*i) : ℕ) : ℚ) + 1 := by
  have pos : 0 < ((y+12*i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < y+12*i)
  unfold values
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self _ _
  apply (div_lt_iff₀ pos).mpr
  rw [mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ _ (by omega : 0 < y+12*i)

private theorem sample_eq (C y i : ℕ) (py : 0 < y) :
    values C y i + values C y (i+2) - 2*values C y (i+1) =
    288 * (C : ℚ) /
      (↑(y+12*i) * ↑(y+12*(i+1)) * ↑(y+12*(i+2))) := by
  have pos (h : ℕ) : 0 < ((y+12*h : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < y+12*h)
  have h₀ := pos i
  have h₁ := pos (i+1)
  have h₂ := pos (i+2)
  unfold values
  field_simp
  push_cast
  ring

theorem cubic_window {C x n : ℕ} (pos : 6000 ≤ x)
    (width : x ≤ 36*n) (fast : x*x*x ≤ 6*C)
    (slow : 1200000*C ≤ x*x*x*x) :
    ∃ q : ℕ, x ≤ q ∧ q ≤ x+1+2*n ∧ (C/q)%2=0 := by
  obtain ⟨y,b,xy,top,lo,hi⟩ := isolate_level pos width fast slow
  have py : 0 < y := by omega
  have bend (i : ℕ) (small : i ≤ 5) :
      2*(b : ℚ)+1/4 ≤ values C y i + values C y (i+2)-2*values C y (i+1) ∧
      values C y i + values C y (i+2)-2*values C y (i+1) ≤ 2*(b : ℚ)+1/3 := by
    have left : y*y*y ≤ (y+12*i)*(y+12*(i+1))*(y+12*(i+2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have right : (y+12*i)*(y+12*(i+1))*(y+12*(i+2)) ≤ (y+84)*(y+84)*(y+84) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [sample_eq _ _ _ py]
    unfold majorant at lo hi
    constructor
    · apply le_trans lo
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [pow_succ,sq]
      exact_mod_cast right
    · apply le_trans _ hi
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [pow_succ,sq]
      exact_mod_cast left
  obtain ⟨i,small,even⟩ := eight_parity (values C y) (fun i => C/(y+12*i))
    (fun i _ => sample_round _ _ i py) bend
  exact ⟨y+12*i,by omega,by omega,even⟩

#print axioms cubic_window
end BCert.Chain
