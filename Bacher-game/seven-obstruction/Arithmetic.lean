import Mathlib.Data.Nat.Basic

/- The interval computations are external. This file proves the arithmetic
   after those tests, including the two different lifts under halving. -/
namespace BacherExtension
def Good (x : ℕ) : Prop :=
  x % 2882880 = 1382656 ∨ x % 2882880 = 1469056 ∨
  x % 2882880 = 1490176 ∨ x % 2882880 = 1772416 ∨
  x % 2882880 = 1954688 ∨ x % 2882880 = 2080640

def Ambiguous (x : ℕ) : Prop :=
  x % 2882880 = 1437824 ∨ x % 2882880 = 1888064 ∨
  x % 2882880 = 1954688 ∨ x % 2882880 = 329024

theorem lifts {x : ℕ} (a : Ambiguous x) :
    ((x / 2) % 6720 = 2944 ∨ (x / 2) % 6720 = 6304) ∧ x % 2882880 = 1954688 ∨
    ((x / 2) % 6720 = 6592 ∨ (x / 2) % 6720 = 3232) ∧ x % 2882880 ≠ 1954688 := by
  have h := Nat.mod_add_div x 2882880
  have l := Nat.mod_add_div (x / 2882880) 2
  have p : x / 2882880 % 2 = 0 ∨ x / 2882880 % 2 = 1 := by omega
  unfold Ambiguous at a
  rcases a with a|a|a|a <;> rcases p with p|p <;> omega

theorem settle {x : ℕ} (a : Ambiguous x) (half : ℕ → Prop)
    (yes : ∀ t, t % 6720 = 2944 ∨ t % 6720 = 6304 → half t)
    (no : ∀ t, t % 6720 = 6592 ∨ t % 6720 = 3232 → ¬half t)
    (rest : Prop) (keep : x % 2882880 = 1954688 → rest) :
    (rest ∧ half (x / 2)) ↔ Good x := by
  rcases lifts a with ⟨u,v⟩|⟨u,v⟩
  · exact iff_of_true ⟨keep v, yes _ u⟩ (by unfold Good; omega)
  · exact iff_of_false (fun h => no _ u h.2) (by unfold Ambiguous at a; unfold Good; omega)

def Classified (x : ℕ) : Prop := x = 247808 ∨ Good x

theorem infinitely_many (B : ℕ) : ∃ x > B, Classified x := by
  refine ⟨2882880 * (B+1) + 1382656, by omega, Or.inr (Or.inl ?_)⟩
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]


/-- Any period, even after discarding an arbitrary finite prefix,
is a multiple of 2882880. -/
theorem period_dvd (p B : ℕ) (repeatAfter : ∀ x ≥ B, Classified x → Classified (x + p)) :
    2882880 ∣ p := by
  let a := 1382656 + 2882880 * (B + 1)
  let b := 2080640 + 2882880 * (B + 1)
  have ha : a % 2882880 = 1382656 := by
    dsimp [a]
    rw [Nat.add_mul_mod_self_left]
  have hb : b % 2882880 = 2080640 := by
    dsimp [b]
    rw [Nat.add_mul_mod_self_left]
  have goodA := repeatAfter a (by dsimp [a]; omega) (Or.inr (by unfold Good; omega))
  have goodB := repeatAfter b (by dsimp [b]; omega) (Or.inr (by unfold Good; omega))
  have bound : ∀ x > 247808, Classified x →
      1382656 ≤ x % 2882880 ∧ x % 2882880 ≤ 2080640 := by
    intro x hx h
    unfold Classified Good at h
    omega
  have A := bound (a+p) (by dsimp [a]; omega) goodA
  have D := bound (b+p) (by dsimp [b]; omega) goodB
  rw [Nat.add_mod, ha] at A
  rw [Nat.add_mod, hb] at D
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem period_works (x : ℕ) (h : x > 247808) :
    Classified (x + 2882880) ↔ Classified x := by
  unfold Classified Good
  rw [Nat.add_mod_right]
  omega

#print axioms period_dvd
#print axioms period_works

#print axioms lifts
#print axioms settle
#print axioms infinitely_many
end BacherExtension
