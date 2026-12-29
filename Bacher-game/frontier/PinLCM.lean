import Mathlib.NumberTheory.Chebyshev

/-! A single exponential bound on the cost of aligning all
denominators that are coprime to a fixed modulus. -/
namespace BCert.Row12.Falling.Grid
variable {a b d n r k M R D m i : ℕ}

open Finset

def pool (M n : ℕ) := (Icc 1 n).filter (fun x => x.Coprime M)
def joint (M n : ℕ) := (pool M n).lcm id

theorem eligible (lo : 1≤r) (hi : r≤n) (h : r.Coprime M) :
    r ∣ joint M n :=
  dvd_lcm (f:=id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,h⟩)

theorem unit (M n : ℕ) : (joint M n).Coprime M := by
  apply Nat.Coprime.of_dvd_left (lcm_dvd_prod (pool M n) id)
  exact Nat.Coprime.prod_left (fun _ h => (mem_filter.mp h).2)

theorem divides (M n : ℕ) : joint M n ∣ Nat.lcmUpto n := by
  apply Finset.lcm_dvd
  intro b h
  exact dvd_lcm (f:=id) (mem_filter.mp h).1

theorem positive (M n : ℕ) : 0<joint M n :=
  Nat.pos_of_dvd_of_pos (divides M n) (Nat.lcmUpto_pos n)

/-- Chebyshev's upper bound on the logarithm of the full LCM. -/
theorem uniform : ∃ C : ℕ, 2≤C ∧ ∀ M n, joint M n ≤ C^n := by
  let x := Real.log 4 + 4
  let C := ⌈Real.exp x⌉₊+2
  refine ⟨C,by unfold C;omega,?_⟩
  intro M n
  apply le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos n) (divides M n))
  have h : Real.log (Nat.lcmUpto n : ℝ) ≤ (n : ℝ) * x := by
    rw [←Chebyshev.psi_eq_log_lcmUpto,mul_comm (n : ℝ)]
    exact Chebyshev.psi_le_const_mul_self (by positivity)
  have v := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n),Real.exp_nat_mul] at v
  have bound : Real.exp x ≤ (C : ℝ) := by
    exact le_trans (Nat.le_ceil _) (by unfold C; norm_cast;omega)
  have big := le_trans v (pow_le_pow_left₀ (Real.exp_pos x).le bound n)
  exact_mod_cast big

#print axioms eligible
#print axioms unit
#print axioms positive
#print axioms uniform

end BCert.Row12.Falling.Grid
