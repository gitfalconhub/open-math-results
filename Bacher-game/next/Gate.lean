import Mathlib.Data.Nat.Basic

/- The game-specific computations are separate. This file checks the
   reduction of all additions to finite tests once the two periods hold. -/
namespace BacherGate

def tail (x : ℕ) : Prop :=
  x % 144 = 4 ∨ x % 144 = 12 ∨ x % 144 = 16 ∨
  x % 144 = 56 ∨ x % 144 = 68 ∨ x % 144 = 100

theorem incompatible {x : ℕ} (h : 24 ∣ x) : ¬tail x := by
  unfold tail
  omega

def PeriodAfter (P : ℕ → Prop) (T q : ℕ) : Prop :=
  ∀ x ≥ T, P (x+q) ↔ P x

theorem unique
    (first second full : ℕ → Prop)
    (p : PeriodAfter first 19 24)
    (q : PeriodAfter second 410 144)
    (f : ∀ x, 19 ≤ x → x < 43 → 4 ∣ x → first x → 24 ∣ x)
    (g : ∀ x, 410 ≤ x → x < 554 → 4 ∣ x → second x → tail x)
    (need : ∀ x, full x → 4 ∣ x ∧ first x ∧ second x)
    (small : ∀ x < 410, full x ↔ x = 96) :
    ∀ x, full x ↔ x = 96 := by
  have a : ∀ x ≥ 19, 4 ∣ x → first x → 24 ∣ x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx hd hf
      by_cases lt : x < 43
      · exact f x hx lt hd hf
      have hs := (p (x-24) (by omega)).mp (by rwa [Nat.sub_add_cancel (by omega)])
      have := ih (x-24) (by omega) (by omega) (by omega) hs
      omega
  have b : ∀ x ≥ 410, 4 ∣ x → second x → tail x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx hd hf
      by_cases lt : x < 554
      · exact g x hx lt hd hf
      have hs := (q (x-144) (by omega)).mp (by rwa [Nat.sub_add_cancel (by omega)])
      have := ih (x-144) (by omega) (by omega) (by omega) hs
      unfold tail at *
      omega
  intro x
  by_cases lt : x < 410
  · exact small x lt
  refine iff_of_false (fun h => ?_) (by omega)
  obtain ⟨hd,hl,hr⟩ := need x h
  exact incompatible (a x (by omega) hd hl) (b x (by omega) hd hr)

theorem bound (S : Set ℕ) (h : ∀ x ∈ S, x = 1 ∨ x = 2 ∨ x = 12 ∨ x = 72 ∨ x = 96) :
    ∀ x ∈ S, x ≤ 96 := by
  intro x hx
  have := h x hx
  omega

#print axioms incompatible
#print axioms unique
end BacherGate
