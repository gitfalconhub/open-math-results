import QuadRows
import ShapeBits

namespace BCert.Fourfold

variable {L : Set Pos} {p z : ℕ}

private theorem follow (law : IsPSet L) (hp : 0<p) (hz : 4*p<z) (k : ℕ) :
    run k (atColumn L p z) = atColumn L p (z+k*p) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run,ih,Nat.succ_mul,← Nat.add_assoc,tick law hp (by omega)]

private theorem reduce_column (law : IsPSet L) (hp : 0<p) (hz : 13*p<z) (t : ℕ) :
    row L p (4*p) (z+t*p) ↔ row L p (4*p) (z+t%8*p) := by
  have aux : ∀ a b : ℕ, row L p (4*p) (z+(a+8*b)*p) ↔ row L p (4*p) (z+a*p) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_mul (a+8*b),← Nat.add_assoc,
        quadruple_row law hp (by omega)]
      exact ih
  have h := aux (t%8) (t/8)
  rw [Nat.mod_add_div] at h
  exact h

/-- Above 13p the fourth row along a stride-p progression always has
one of two masks. Bit zero is read first after a cyclic shift of j. -/
theorem shape4 (law : IsPSet L) (hp : 0<p) (hz : 13*p<z) :
    ∃ j : ℕ, j<8 ∧ ∃ m : ℕ, (m=5 ∨ m=37) ∧ ∀ n : ℕ,
      code (row L p (4*p) (z+(j+n)*p)) = m.testBit (n%8) := by
  obtain ⟨j,hj,m,hm,H⟩ := shape_bits (atColumn L p (z-9*p))
  refine ⟨j,hj,m,hm,?_⟩
  intro n
  have h := H (n%8) (by omega)
  rw [Nat.add_mod_mod,follow law hp (by omega)] at h
  change code (row L p (4*p) (z-9*p+(10+(j+n)%8)*p-p)) = _ at h
  rw [Nat.add_mul,show z-9*p+(10*p+(j+n)%8*p)-p = z+(j+n)%8*p by omega] at h
  rw [reduce_column law hp hz (j+n)]
  exact h

#print axioms shape4

end BCert.Fourfold
