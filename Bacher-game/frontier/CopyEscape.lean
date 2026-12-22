import CopyTower
namespace BCert.Copies
open Residues
variable {S T A : Set ℕ} {k : ℕ}

theorem infinite_of_scales (a : k ∈ A) (pk : 0 < k)
    (big : ∀ b : ℕ, ∃ u ∈ Occurs A T, b < u) : T.Infinite := by
  intro fin
  obtain ⟨b,bound⟩ := fin.bddAbove
  obtain ⟨u,m,lt⟩ := big b
  have le : u*k ≤ b := bound (m.2 k a)
  have low : u ≤ u*k := by simpa using Nat.mul_le_mul_left u pk
  omega

def Fresh (A : Set ℕ) (b : ℕ) : Prop :=
  ∃ d > b, Rough b d ∧
   ∃ T : Set ℕ, Good T ∧ T.Infinite ∧ d ∈ Occurs A T ∧
    ∀ t : ℕ, ∃ v ∈ Occurs A T, t < v ∧ d.Coprime v

/-- This applies even when the pattern contains no small integral ratio. -/
theorem fresh (trapped : Stops A) (good : Good S) (inf : (Occurs A S).Infinite)
    (pk : 0 < k) (a : k ∈ A) (b : ℕ) : Fresh A b := by
  obtain ⟨x,g,h,F⟩ := frame inf
  obtain ⟨i,H⟩ := F.clean b
  obtain ⟨T,G,m,C⟩ := escape good F i
  have I := infinite_of_scales a pk (T:=T) (fun t => by
    obtain ⟨v,mv,lt,_⟩ := C t
    exact ⟨v,mv,lt⟩)
  have ne : h i ≠ 1 := by
    intro e
    have fin := trapped T G (by
      intro t mt
      have hit := m.2 t mt
      rwa [e,one_mul] at hit)
    obtain ⟨B,H⟩ := fin.bddAbove
    obtain ⟨v,mv,lt,_⟩ := C B
    exact lt.not_ge (H mv)
  have one : 1 < h i := by have := F.hp i;omega
  have line := H i le_rfl
  have lt : b < h i := lt_of_not_ge (fun le => line _ one le dvd_rfl)
  exact ⟨h i,lt,line,T,G,I,m,C⟩

theorem finite_of_rough (trapped : Stops A) (good : Good S) (pk : 0 < k)
    (a : k ∈ A) (b : ℕ)
    (rule : ∀ d > b, Rough b d → ∀ T, Good T → d ∈ Occurs A T → T.Finite) :
    (Occurs A S).Finite := by
  by_contra i
  obtain ⟨d,lt,h,T,G,I,m,_⟩ := fresh trapped good i pk a b
  exact I (rule d lt h T G m)

#print axioms infinite_of_scales
#print axioms fresh
#print axioms finite_of_rough
end BCert.Copies
