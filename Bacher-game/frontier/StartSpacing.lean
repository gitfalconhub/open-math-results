import Windows

/-! Count marks from a bounded displacement of their positions.
The endpoints here are ordinary, with no cyclic adjacency. -/
namespace BCert.Window.Spacing

variable {pay move : Nat → Nat} {a n width slack : Nat}

/-- Each paid site r is shifted to r + move r before measuring separation.
Only pairs less than width + slack apart need to be checked. -/
structure Shift (pay move : Nat → Nat) (a n width slack : Nat) : Prop where
  each : ∀ r, a ≤ r → r < a+n → 0 < pay r → pay r = 1 ∧ move r ≤ slack
  sep : ∀ r s, a ≤ r → r < s → s < a+n → s < r+width+slack →
    0 < pay r → 0 < pay s → r+move r+width ≤ s+move s

theorem last (h : Shift pay move a n width slack) {i : Nat} (hi : i ≤ n) :
    total pay a i = 0 ∨ ∃ r, a ≤ r ∧ r < a+i ∧ 0 < pay r ∧
      a + width * total pay a i ≤ r + move r + width := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [total]
    by_cases flag : 0 < pay (a+i)
    · have unit := (h.each _ (by omega) (by omega) flag).1
      right
      refine ⟨a+i, by omega, by omega, flag, ?_⟩
      rw [unit,Nat.mul_add,Nat.mul_one]
      rcases ih (by omega) with off | ⟨r,lo,up,hit,bound⟩
      · rw [off,Nat.mul_zero]; omega
      have limit := (h.each r lo (by omega) hit).2
      by_cases near : a+i < r+width+slack
      · have sep := h.sep r (a+i) lo up (by omega) near hit flag
        omega
      omega
    rw [show pay (a+i) = 0 by omega, Nat.add_zero]
    rcases ih (by omega) with off | ⟨r,lo,up,hit,bound⟩
    · exact .inl off
    exact .inr ⟨r,lo,by omega,hit,bound⟩

theorem count (h : Shift pay move a n width slack) (pos : 0 < width) :
    width * total pay a n + 1 ≤ n + slack + width := by
  rcases last h (Nat.le_refl n) with off | ⟨r,lo,up,hit,bound⟩
  · rw [off,Nat.mul_zero]; omega
  have limit := (h.each _ lo up hit).2
  omega

end BCert.Window.Spacing
#print axioms BCert.Window.Spacing.last
#print axioms BCert.Window.Spacing.count
