import ThirdCore

namespace PairWindow.Fibers
variable {L : Set Pos} {a x p : ℕ}

theorem index_three (pa : 0<a) (d : 2*a ∣ 3*p) (miss : ¬2*a ∣ p) :
    ∃ w, 0<w ∧ a=w*3 ∧ Nat.gcd p (2*a)=2*w := by
  have t : 3 ∣ a := by
    by_contra h
    have cop : Nat.Coprime (2*a) 3 :=
      (by decide : Nat.Coprime 2 3).mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr h).symm
    exact miss (cop.dvd_of_dvd_mul_left d)
  obtain ⟨w,rfl⟩ := t
  have step : 2*w ∣ p := by
    rw [Nat.mul_left_comm 2 3] at d
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp d
  obtain ⟨k,hk⟩ := step
  have ok : ¬3 ∣ k := by
    intro q
    apply miss
    rw [hk,Nat.mul_comm 3 w,←Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ q
  have c := (Nat.prime_three.coprime_iff_not_dvd.mpr ok).symm
  refine ⟨w,by omega,by omega,?_⟩
  rw [hk,Nat.mul_comm 3 w,←Nat.mul_assoc 2 w 3,Nat.gcd_mul_left,c.gcd_eq_one,Nat.mul_one]

/-- If a passing progression omits a factor of three from its step,
    every hit has a large reduced denominator prime to three. -/
theorem restriction (law : IsPSet L) (pa : 0<a) (px : 0<x)
    (hits : ∀ k : ℕ, pair a (x+p*k) ∈ L) (miss : ¬2*a ∣ p) :
    ∃ w, a=w*3 ∧ 5 ≤ w / Nat.gcd x w ∧ ¬3 ∣ w / Nat.gcd x w := by
  have pp : 0<p := Nat.pos_of_ne_zero (by intro e;exact miss (by rw [e];simp))
  have all : ∀ k : ℕ, pair a (x+p*k) ∈ L ↔ True := fun k => iff_true_intro (hits k)
  obtain ⟨w,pw,eq,gcd⟩ := index_three pa (progression law pa px all) miss
  refine ⟨w,eq,core law pw ?_⟩
  intro y py e
  rw [←eq]
  rw [←gcd] at e
  exact (transfer law pa px pp all y py e).mpr trivial

/-- In particular the starting pile must have a divisor of size
    at least five coprime to three, and every power of three dividing
    that pile divides three times every success in the progression. -/
theorem consequences (law : IsPSet L) (pa : 0<a) (px : 0<x)
    (hits : ∀ k : ℕ, pair a (x+p*k) ∈ L) (miss : ¬2*a ∣ p) :
    (∃ d, d ∣ a ∧ 5 ≤ d ∧ ¬3 ∣ d) ∧ (∀ j : ℕ, 3^j ∣ a → 3^j ∣ 3*x) := by
  obtain ⟨w,e,big,c⟩ := restriction law pa px hits miss
  let d := w / Nat.gcd x w
  have eq : Nat.gcd x w*d=w := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have full : a=(3*Nat.gcd x w)*d := by rw [Nat.mul_assoc,eq,e,Nat.mul_comm]
  refine ⟨⟨d,by rw [full];exact dvd_mul_left _ _,big,c⟩,?_⟩
  intro j dv
  have cp : Nat.Coprime (3^j) d := (Nat.prime_three.coprime_iff_not_dvd.mpr c).pow_left j
  rw [full] at dv
  exact dvd_trans (cp.dvd_of_dvd_mul_right dv) (Nat.mul_dvd_mul_left 3 (Nat.gcd_dvd_left x w))

#print axioms index_three
#print axioms restriction
#print axioms consequences
end PairWindow.Fibers
