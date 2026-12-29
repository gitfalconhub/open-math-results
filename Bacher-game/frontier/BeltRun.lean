import BeltPower

namespace BCert.Late
open Window Row12 Row12.Progression
variable {L : Set Pos}

theorem uniform {u : Word} {a n : ℕ}
    (fixed : ∀ j, j ≤ n → (u (a+j) ↔ u a)) : changes u a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := (fixed n (by omega)).trans (fixed (n+1) le_rfl).symm
    change u (a+n) ↔ u (a+n+1) at h
    unfold changes at *
    rw [total,ih (fun j hj => fixed j (by omega)),delta, if_pos h]

/-- One constant interval on one of the earlier readings suffices. -/
theorem from_constant (law : IsPSet L) (c : ℕ) {D : ℕ} (wide : 2≤D)
    (flat : ∀ m, 0 < m → ∀ p, c < p → p.Prime → p%6=1 →
      ∃ t, 0<t ∧ let k := p^(m*t+1);
        let u := Travel.sample L k (k/3-1)
        ∃ a n, k/3+2 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧
          ∀ j, j ≤ n → (u (a+j) ↔ u a)) : Family := by
  apply from_interval law c wide
  intro m hm
  refine ⟨1, by decide, ?_⟩
  intro p hp prime res
  obtain ⟨t,ht,a,n,lo,fit,size,fixed⟩ := flat m hm p hp prime res
  refine ⟨t,ht,a,n,lo,fit,size,?_⟩
  rw [uniform fixed]
  omega

#print axioms uniform
#print axioms from_constant
end BCert.Late
