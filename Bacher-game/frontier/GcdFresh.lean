import GcdFrame

namespace BCert.Residues

/-- The nontrivial divisors of n are all greater than b. -/
def Rough (b n : ℕ) : Prop := ∀ d : ℕ, 1 < d → d ≤ b → ¬ d ∣ n

namespace Frame
variable {S : Set ℕ} {x g h : ℕ → ℕ} {i j : ℕ} (F : Frame S x g h)
include F

/-- The same divisor of a multiplier controls every later pair. -/
theorem cross (ij : i < j) (k : ℕ) : x i ∣ k*x j ↔ h i ∣ k := by
  have E : x j = g i * (g j / g i * h j) := by
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (F.tower ij),F.split]
  rw [← F.split i,E,mul_left_comm k (g i),Nat.mul_dvd_mul_iff_left (F.gp i)]
  exact ⟨(F.quot ij).dvd_of_dvd_mul_right,fun d => dvd_mul_of_dvd_left d _⟩

theorem clean (b : ℕ) : ∃ N, ∀ i ≥ N, Rough b (h i) := by
  induction b with
  | zero => exact ⟨0,fun _ _ _ _ _ => by omega⟩
  | succ b ih =>
    obtain ⟨N,H⟩ := ih
    by_cases bad : ∃ j, 1 < b+1 ∧ b+1 ∣ h j
    · obtain ⟨j,_,q⟩ := bad
      refine ⟨N+j+1,?_⟩
      intro i hi d hd le dvd
      by_cases k : d ≤ b
      · exact H i (by omega) d hd k dvd
      have eq : d = b+1 := by omega
      subst d
      have a := ((F.free (show j < i by omega)).of_dvd_left q).eq_one_of_dvd dvd
      omega
    refine ⟨N,?_⟩
    intro i hi d hd le dvd
    by_cases k : d ≤ b
    · exact H i hi d hd k dvd
    have eq : d = b+1 := by omega
    subst d
    exact bad ⟨i,hd,dvd⟩

theorem even (G : Good S) (ij : i < j) (one : h i = 1) : 2*x i ∣ x j := by
  obtain ⟨L,law⟩ := exists_game
  have xi := F.pos i
  have xj := F.pos j
  have ne := (F.grows ij).ne
  have P := G L law {x i,x j} (by simp) (by
    intro t ht
    change t ∈ ({x i,x j} : Finset ℕ) at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> exact F.inside _)
  rw [Finset.insert_val_of_notMem (by simpa using ne),Finset.singleton_val] at P
  have dvd : x i ∣ x j := by simpa using (F.cross ij 1).mpr (by rw [one])
  obtain ⟨r,E⟩ := dvd
  rw [mul_comm] at E
  have pr : 0 < r := Nat.pos_of_ne_zero (fun no => by rw [no,zero_mul] at E;omega)
  rw [E] at P
  have er := (PairWindow.scaled_pair law xi pr).mp P
  rw [E]
  exact mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero er) _

/-- No value 2 can occur even once in the residual factors of a good set. -/
theorem not_two (G : Good S) (i : ℕ) : h i ≠ 2 := by
  intro e
  obtain ⟨m,H⟩ := Two.anchor G (F.pos i) (F.inside i)
  let j := i + m + 1
  have ij : i < j := by dsimp [j];omega
  have mj : m ≤ x j := le_trans (show m ≤ j by dsimp [j]; omega) (F.grows.id_le _)
  have d := (H _ mj (F.inside j)).mp ((F.cross ij 2).mpr (by rw [e]))
  have q : x i ∣ 1*x j := by rw [one_mul]; exact dvd_trans (dvd_mul_left _ _) d
  have o := (F.cross ij 1).mp q
  rw [e] at o
  exact (by decide : ¬ 2 ∣ 1) o

end Frame

#print axioms Frame.cross
#print axioms Frame.clean
#print axioms Frame.even
#print axioms Frame.not_two
end BCert.Residues
