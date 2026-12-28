import SlideMass
import WideBases

/-! Mixed phase estimates, translated counts and inverse hits with
variable bounds on the frequencies and on the error. -/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section

variable {p j d r : ℕ} {a b : ℤ}

theorem pairRange [NeZero p] (hp : p.Prime) (odd : p%2=1) (hj : 0 < j)
    (lo : 0 < d) (hi : d < p) {K : ℕ} (hK : 0 < K) (large : barrier d K < p)
    (ok : ¬p ∣ r) (ok' : ¬p ∣ (r+1))
    (e : (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0) :
    ‖pool p d (fun t => angleAt p j d r t ^ a * angleAt p j d (r+1) t ^ b)‖ ≤
      (1:ℝ)/K := by
  let k := p^(j*d+1)
  obtain ⟨z,nz,kill,grade⟩ := mixedGrade hp odd hj ok ok' e
  have units : Units k p := fun x y => unitStep hp x y
  simp only [angle_formula]
  exact smallMean units lo hi grade nz kill hK large

theorem numericMass {p d : ℕ} (hp : 0 < p) (A : ℕ) (s z : Finset ℕ) (v : ℕ → ℕ)
    (good : ℕ → ℕ → Prop)
    (lower : ∀ r ∈ s, (A:ℝ)/(4*A+1) ≤ pool p d (fun t => if good r t then (1:ℝ) else 0))
    (hit : ∀ t, t≤d*p → ∀ r ∈ s, good r t → r+v t ∈ z) :
    A*s.card ≤ (4*A+1)*z.card := by
  let f := fun r t => if good r t then (1:ℝ) else 0
  have small (t : ℕ) (ht : t ≤ d*p) : ∑ r ∈ s, f r t ≤ (z.card : ℝ) := by
    simp only [f,sum_boole]
    have q : (s.filter fun r => good r t).card ≤ z.card := by
      apply card_le_card_of_injOn (fun r => r+v t)
      · intro r h
        exact hit t ht r (mem_filter.mp h).1 (mem_filter.mp h).2
      · intro x _ y _ h
        exact Nat.add_right_cancel h
    exact_mod_cast q
  have main : (s.card : ℝ)*(A/(4*A+1)) ≤ (z.card : ℝ) := by
    calc
      _ = ∑ _r ∈ s, (A:ℝ)/(4*A+1) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ r ∈ s, pool p d (f r) := sum_le_sum lower
      _ = _ := sum_pool hp s f
      _ ≤ pool p d (fun _ => (z.card : ℝ)) := upper d small
      _ = _ := fixed hp _ _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm, mul_comm (z.card : ℝ)] at main
  exact_mod_cast main

theorem dualRange [NeZero p] (hp : p.Prime) (gt : 2 < p) (hj : 0 < j)
    {r H t : ℕ} (safe : SafeRange p d r H) (h : dual p j d r t) :
    EvenInverse (p^(j*d+1)) (r+2*p^j*t) ∧ EvenInverse (p^(j*d+1)) (r+2*p^j*t+1) :=
  ⟨singleHit hp gt hj safe.1 h.1,by
    rw [Nat.add_right_comm]
    exact singleHit hp gt hj safe.2.1 h.2⟩

#print axioms pairRange
#print axioms numericMass
#print axioms dualRange
end
end BCert.Box
