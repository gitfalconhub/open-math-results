import PhaseCatalog

/- The new progression supplies individual choices. Divisibility puts
   a further restriction on using more than one of them at once. -/
namespace BCert.Phase
open Seventy
variable {S : Set ℕ} {x y : ℕ}

theorem odd_antichain (good : Good S) (a : x ∈ S) (b : y ∈ S)
    (ox : x%2=1) (oy : y%2=1) (ne : x ≠ y) : ¬x ∣ y := by
  rintro ⟨q,rfl⟩
  have pos : 0 < x := by omega
  have pq : 0 < q := by
    by_contra! h
    simp [show q=0 by omega] at oy
  obtain ⟨L,law⟩ := exists_game
  have pp := good L law {x,x*q} (by simp) (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simp [ne]),Finset.singleton_val,Nat.mul_comm x q] at pp
  have even := (PairWindow.scaled_pair law pos pq).mp pp
  rw [Nat.mul_mod,even] at oy
  simp at oy

theorem outside (f : FamilyAt 4 S) (a : x ∈ S) (off : ¬4 ∣ x) :
    x%1152 = 3 := by
  rcases restriction (by decide) (by decide) f a with ⟨m,e,_⟩|b
  · exact (off ⟨m,e⟩).elim
  exact b.2

/-- The first term and every subsequent term are individually admissible.
    No good superset can contain both. -/
theorem only_three (f : FamilyAt 4 S) (three : 3 ∈ S) (a : x ∈ S)
    (off : ¬4 ∣ x) : x=3 := by
  have m := outside f a off
  by_contra ne
  exact odd_antichain f.1 three a (by decide) (by omega) (Ne.symm ne) (by omega)

theorem tail (f : FamilyAt 4 S) (a : x ∈ S) (hi : 13440 < x) : x%1152=3 := by
  rcases restriction (by decide) (by decide) f a with ⟨m,rfl,h⟩|b
  · unfold Allowed at h
    omega
  exact b.2

#print axioms odd_antichain
#print axioms outside
#print axioms only_three
#print axioms tail
end BCert.Phase
