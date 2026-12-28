import SlideMass

namespace BCert.Box
open Finset
open scoped Classical

/-- At any fixed digit sum a common translation is injective. A lower
bound on the mass of the prescribed pattern therefore counts actual gaps. -/
theorem gapMass {p d : ℕ} (hp : 0 < p) (A L : ℕ) (s z : Finset ℕ) (v : ℕ → ℕ)
    (good : ℕ → ℕ → Prop)
    (lower : ∀ r ∈ s, (A:ℝ)/((A+1)*2^L) ≤ pool p d (fun t => if good r t then (1:ℝ) else 0))
    (hit : ∀ t, t≤d*p → ∀ r ∈ s, good r t → r+v t ∈ z) :
    A*s.card ≤ (A+1)*2^L*z.card := by
  let f := fun r t => if good r t then (1:ℝ) else 0
  have small (t : ℕ) (ht : t ≤ d*p) : ∑ r ∈ s, f r t ≤ (z.card : ℝ) := by
    simp only [f, sum_boole]
    have q : (s.filter fun r => good r t).card ≤ z.card := by
      apply card_le_card_of_injOn (fun r => r+v t)
      · intro r h
        exact hit t ht r (mem_filter.mp h).1 (mem_filter.mp h).2
      · intro x _ y _ h
        exact Nat.add_right_cancel h
    exact_mod_cast q
  have main : (s.card : ℝ)*((A:ℝ)/((A+1)*2^L)) ≤ (z.card : ℝ) := by
    calc
      _ = ∑ _r ∈ s, (A:ℝ)/((A+1)*2^L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ s, pool p d (f r) := sum_le_sum lower
      _ = _ := sum_pool hp s f
      _ ≤ pool p d (fun _ => (z.card : ℝ)) := upper d small
      _ = _ := fixed hp _ _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm, mul_comm (z.card : ℝ)] at main
  exact_mod_cast main

/-- Combine the two losses by cancelling the positive factor 2A+1. -/
theorem massLoss {A g n s z : ℕ}
    (wide : (2*A+1)*n ≤ (2*A+1+1)*s)
    (hits : 2*A*s ≤ (2*A+1)*2^(2*g+2)*z) :
    A*n ≤ (A+1)*4^(g+1)*z := by
  rw [show 2*g+2 = 2*(g+1) by omega, pow_mul, show (2:ℕ)^2 = 4 by decide] at hits
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2*A+1 by omega)
  calc
    _ = A*((2*A+1)*n) := by ring
    _ ≤ A*((2*A+1+1)*s) := Nat.mul_le_mul_left _ wide
    _ = (A+1)*(2*A*s) := by ring
    _ ≤ (A+1)*((2*A+1)*4^(g+1)*z) := Nat.mul_le_mul_left _ hits
    _ = _ := by ring

#print axioms gapMass
#print axioms massLoss
end BCert.Box
