import Mathlib

namespace BCert.Chain

/- Search only proposes values. The last candidate is returned even if
   its quotient is odd. The separate test below checks every candidate
   against the required inequalities and parity. -/
private def seek (numerator : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel+1, r =>
    if (numerator / r) % 2 = 0 then r else seek numerator fuel (r+1)

/-- Continue at the preceding offset by adding a to the preceding
    denominator. Each call can advance at most 75 more places. -/
private def proposal (a k s : ℕ) : ℕ → ℕ :=
  let x := seek ((s-k+2)*a-1) 75 (a+1)
  let y := seek ((s-k+3)*a-1) 75 (x+a)
  let z := if k = 4 then seek ((s-k+4)*a-1) 75 (y+a) else 0
  fun j => if j = 2 then x else if j = 3 then y else z

private def passes (a k s : ℕ) (q : ℕ → ℕ) : Bool :=
  (List.range' 2 (k-1)).all fun j =>
    decide ((j-1)*a < q j ∧ q j < j*a ∧ ((s-k+j)*a-1) / q j % 2 = 0 ∧
      (j < k → q j + a ≤ q (j+1)))

private def band (k : ℕ) : Bool :=
  (List.range (k*k*k*(2*k+1)*(2*k+1)+k)).all fun s =>
    if (k = 3 ∧ s % 2 = 1 ∧ 7 ≤ s) ∨ (k = 4 ∧ s % 8 = 0 ∧ 8 ≤ s) then
      (List.range (s/2)).all fun a =>
        if 0 < a ∧ 2*a+2 < s ∧ 6*s ≤ a*a then
          passes a k s (proposal a k s)
        else true
    else true

private theorem band_sound {a k s : ℕ} (pa : 0 < a)
    (kind : (k = 3 ∧ s % 2 = 1 ∧ 7 ≤ s) ∨ (k = 4 ∧ s % 8 = 0 ∧ 8 ≤ s))
    («over» : 2*a+2 < s) (small : s < k*k*k*(2*k+1)*(2*k+1)+k)
    (slow : 6*s ≤ a*a) (checked : band k = true) :
    ∃ q : ℕ → ℕ, (∀ j, 2 ≤ j → j ≤ k →
      (j-1)*a < q j ∧ q j < j*a ∧ ((s-k+j)*a-1) / q j % 2 = 0) ∧
      (∀ j, 2 ≤ j → j < k → q j + a ≤ q (j+1)) := by
  unfold band at checked
  have row := List.all_eq_true.mp checked s (List.mem_range.mpr small)
  rw [if_pos kind] at row
  have hit := List.all_eq_true.mp row a (List.mem_range.mpr (by omega : a < s/2))
  rw [if_pos (show 0 < a ∧ 2*a+2 < s ∧ 6*s ≤ a*a from ⟨pa, «over», slow⟩)] at hit
  simp only [passes, List.all_eq_true, decide_eq_true_eq] at hit
  have index (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ k) : j ∈ List.range' 2 (k-1) :=
    List.mem_range'.mpr ⟨j-2, by omega, by omega⟩
  refine ⟨proposal a k s, ?_, ?_⟩
  · intro j lo hi
    obtain ⟨left, right, parity, _⟩ := hit j (index j lo hi)
    exact ⟨left, right, parity⟩
  intro j lo hi
  exact (hit j (index j lo hi.le)).2.2.2 hi

/-- The only compiler-trusted step. Each band filters the admissible s
    before enumerating a, and skips ineligible a before searching. -/
private theorem short_data : (band 3 && band 4) = true := by
  native_decide

theorem short_offsets {a k s : ℕ} (pa : 0 < a)
    (kind : (k = 3 ∧ s % 2 = 1 ∧ 7 ≤ s) ∨ (k = 4 ∧ s % 8 = 0 ∧ 8 ≤ s))
    («over» : 2*a+2 < s) (small : s < k*k*k*(2*k+1)*(2*k+1)+k)
    (slow : 6*s ≤ a*a) :
    ∃ q : ℕ → ℕ, (∀ j, 2 ≤ j → j ≤ k →
      (j-1)*a < q j ∧ q j < j*a ∧ ((s-k+j)*a-1) / q j % 2 = 0) ∧
      (∀ j, 2 ≤ j → j < k → q j + a ≤ q (j+1)) := by
  apply band_sound pa kind «over» small slow
  have both : band 3 = true ∧ band 4 = true := by
    simpa only [Bool.and_eq_true] using short_data
  rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact both.1
  exact both.2

#print axioms band_sound
#print axioms short_data
#print axioms short_offsets
end BCert.Chain
