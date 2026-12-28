import Mathlib

namespace BCert.Chain

/-- Write the first positive offset as z + 1 = ceil(a / (s - 2)). -/
private theorem first_choice {a s : ℕ} (lo : 7 ≤ s) (large : s - 1 ≤ 2 * a) :
    ∃ z : ℕ, 5 * z < a ∧
      (s - 3) * (a + (z + 1)) < (s - 1) * a ∧
      (s - 1) * a ≤ (s - 3) * (a + (z + 1)) + (a + (z + 1)) := by
  let z := (a - 1) / (s - 2)
  have lower : (s - 2) * z < a := by
    have h : (s - 2) * z ≤ a - 1 := Nat.mul_div_le _ _
    omega
  have upper : a ≤ (s - 2) * (z + 1) := by
    have h : a - 1 < (s - 2) * (z + 1) :=
      Nat.lt_mul_div_succ _ (by omega : 0 < s - 2)
    omega
  have small : 5 * z < a :=
    lt_of_le_of_lt (Nat.mul_le_mul_right z (by omega : 5 ≤ s - 2)) lower
  have strict : (s - 3) * (z + 1) < 2 * a := by
    by_cases zero : z = 0
    · rw [zero, Nat.zero_add, Nat.mul_one]
      omega
    calc
      _ ≤ (s - 2) * (2 * z) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * ((s - 2) * z) := Nat.mul_left_comm _ _ _
      _ < 2 * a := by omega
  refine ⟨z, small, ?_, ?_⟩
  · calc
      _ = (s - 3) * a + (s - 3) * (z + 1) := Nat.mul_add _ _ _
      _ < (s - 3) * a + 2 * a := Nat.add_lt_add_left strict _
      _ = (s - 1) * a := by rw [← Nat.add_mul, show s - 3 + 2 = s - 1 by omega]
  calc
    _ = (s - 2) * a + a := by
      rw [← Nat.succ_mul, show (s - 2).succ = s - 1 by omega]
    _ ≤ (s - 2) * a + (s - 2) * (z + 1) := Nat.add_le_add_left upper _
    _ = (s - 3) * (a + (z + 1)) + (a + (z + 1)) := by
      rw [← Nat.mul_add, ← Nat.succ_mul, show (s - 3).succ = s - 2 by omega]

/-- The nearest even index to s/3 gives one rule for all three odd
    residue classes modulo six. The natural subtraction in δ truncates
    to zero when s = 6r + 1. -/
private theorem second_choice {a s z : ℕ} (hs : s % 2 = 1) (lo : 7 ≤ s)
    (skip : s ≠ 9) (large : s - 1 ≤ 2 * a) (small : 5 * z < a) :
    ∃ j b : ℕ, j % 2 = 0 ∧ a + (z + 1) + a ≤ b ∧ b < 3 * a ∧
      j * b < s * a ∧ s * a ≤ j * b + b := by
  let j := 2 * ((s + 3) / 6)
  let δ := 3 * j - s
  have jp : 0 < j := by unfold j; omega
  have ja : j ≤ a := by unfold j; omega
  have je : j % 2 = 0 := by unfold j; omega
  have slope : 2 * δ ≤ j := by unfold δ j; omega
  have left : 3 * j ≤ s + δ := by unfold δ; omega
  have right : s + δ ≤ 3 * j + 1 := by unfold δ j; omega
  let y := δ * a / j
  let v := y + 1
  have low : j * y ≤ δ * a := Nat.mul_div_le _ _
  have high : δ * a < j * v := Nat.lt_mul_div_succ _ jp
  have half : 2 * y ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ jp
    calc
      _ = 2 * (j * y) := Nat.mul_left_comm _ _ _
      _ ≤ 2 * (δ * a) := Nat.mul_le_mul_left _ low
      _ = 2 * δ * a := (Nat.mul_assoc _ _ _).symm
      _ ≤ j * a := Nat.mul_le_mul_right a slope
  have fit : (z + 1) + v ≤ a := by unfold v; omega
  let b := 3 * a - v
  have bv : b + v = 3 * a := by unfold b; omega
  have sum : j * b + j * v = 3 * j * a := by
    rw [← Nat.mul_add, bv, Nat.mul_left_comm j 3, ← Nat.mul_assoc]
  have extra : j * v = j * y + j := Nat.mul_succ _ _
  have L := Nat.mul_le_mul_right a left
  have U := Nat.mul_le_mul_right a right
  rw [Nat.add_mul] at L
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at U
  exact ⟨j, b, je, by omega, by unfold v at bv; omega, by omega, by omega⟩

private theorem double_gap {a b r i : ℕ} (left : i * b < r * a)
    (right : r * a ≤ i * b + b) :
    i * (2 * b) < r * (2 * a) - 1 ∧
      r * (2 * a) - 1 < i * (2 * b) + 2 * b := by
  rw [Nat.mul_left_comm i 2 b, Nat.mul_left_comm r 2 a]
  omega

theorem offsets {x s : ℕ} (hx : x % 2 = 0) (hs : s % 2 = 1)
    (lo : 7 ≤ s) (skip : s ≠ 9) (large : s - 1 ≤ x) :
    ∃ p q i j : ℕ, p % 2 = 0 ∧ q % 2 = 0 ∧ x < p ∧ p < 2 * x ∧
      p + x ≤ q ∧ q < 3 * x ∧ i % 2 = 0 ∧ j % 2 = 0 ∧
      i * p < (s - 1) * x - 1 ∧ (s - 1) * x - 1 < i * p + p ∧
      j * q < s * x - 1 ∧ s * x - 1 < j * q + q := by
  let a := x / 2
  have xa : x = 2 * a := by unfold a; omega
  rw [xa] at large ⊢
  obtain ⟨z, small, l₁, r₁⟩ := first_choice lo large
  obtain ⟨j, b, je, sep, top, l₂, r₂⟩ := second_choice hs lo skip large small
  have first := double_gap l₁ r₁
  exact ⟨2 * (a + (z + 1)), 2 * b, s - 3, j, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, je, first.1, first.2, double_gap l₂ r₂⟩

#print axioms offsets
end BCert.Chain
