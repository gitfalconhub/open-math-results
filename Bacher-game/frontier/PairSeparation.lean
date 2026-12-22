import ChainObstruction

/-! The phase with component 0 at 2 and -1 at every odd prime
supports a pairwise P sequence but no even-quotient chain.
Only the even-ratio pair rule and two-step periodicity are needed. -/

namespace BCert.Residues.ModSeven
open PairWindow (pair)
variable {m n x y z a t : ℕ} {L : Set Pos}

/-- Congruences against the specified phase reduce to prime powers. -/
private theorem matches_phase (pm : 0 < m)
    (even : ∀ k : ℕ, 2^k ∣ m → 2^k ∣ z)
    (odd : ∀ p k : ℕ, p.Prime → p ≠ 2 → p^k ∣ m → p^k ∣ z+1) :
    z ≡ negative.val m [MOD m] := by
  have h : z + m ≡ z [MOD m] := by simp [Nat.ModEq]
  have b : negative.val m ≤ z+m := by have := negative.small _ pm; omega
  apply h.symm.trans
  symm
  apply (Nat.modEq_iff_dvd' b).mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp d
  have pp : 0 < p^k := Nat.pow_pos hp.pos
  have C : z ≡ negative.val (p^k) [MOD p^k] := by
    by_cases eq : p=2
    · subst p
      exact (even k d).modEq_zero_nat.trans (Nat.modEq_zero_iff_dvd.mpr (neg_zero k)).symm
    cases k with
    | zero => simp [Nat.ModEq,Nat.mod_one]
    | succ k =>
      rw [neg_odd hp eq k]
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel pp]
      exact (odd _ _ hp eq d).modEq_zero_nat.trans (dvd_refl _).modEq_zero_nat.symm
  exact (Nat.modEq_iff_dvd' b).mp
    ((negative.compat _ _ pp pm d).trans (C.symm.trans (h.of_dvd d).symm))

/-- For an odd prime power dividing m, the power of two with factorial
exponent is 1 modulo that prime power. -/
private theorem odd_unit {p k : ℕ} (pm : 0 < m) (hp : p.Prime) (ne : p ≠ 2)
    (d : p^k ∣ m) : 2^(Nat.factorial m) ≡ 1 [MOD p^k] := by
  have c := ((Nat.coprime_primes Nat.prime_two hp).mpr ne.symm).pow_right k
  have h := Nat.ModEq.pow_totient c
  obtain ⟨r,e⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr (Nat.pow_pos hp.pos))
    ((Nat.totient_le _).trans (Nat.le_of_dvd pm d))
  rw [e,Nat.pow_mul]
  simpa using h.pow r

private theorem first_heap (pm : 0 < m) (dt : m ∣ t+2) :
    2^(Nat.factorial m) * (2^(Nat.factorial m) * t + 1) ≡ negative.val m [MOD m] := by
  apply matches_phase pm
  · intro k d
    have small := Nat.le_of_dvd pm d
    have le : k ≤ m := Nat.lt_two_pow_self.le.trans small
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (le.trans (Nat.self_le_factorial _))) _
  intro p k hp ne d
  have c := odd_unit pm hp ne d
  have a := (c.mul ((c.mul_right t).add_right 1)).add_right 1
  apply Nat.modEq_zero_iff_dvd.mp
  apply a.trans
  rw [one_mul,one_mul,add_assoc]
  exact (dvd_trans d dt).modEq_zero_nat

private theorem second_heap (n : ℕ) (et : 2 ∣ t) :
    2^n*t ≡ negative.val (2*(2^n*(2^n*t+1))) [MOD 2*(2^n*(2^n*t+1))] := by
  have po : 0 < 2^n := Nat.pow_pos (by decide)
  have ev : 2 ∣ 2^n*t := dvd_mul_of_dvd_right et _
  have h := Nat.mul_pos po (show 0 < 2^n*t+1 by omega)
  apply matches_phase (by omega)
  · intro k d
    rw [← Nat.mul_assoc] at d
    have cop : (2^k).Coprime (2^n*t+1) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left k
    have D := cop.dvd_of_dvd_mul_right d
    rw [Nat.mul_comm 2] at D
    exact dvd_trans D (Nat.mul_dvd_mul_left _ et)
  intro p k hp ne d
  rw [← Nat.mul_assoc,← Nat.pow_succ'] at d
  have cop := (((Nat.coprime_primes hp Nat.prime_two).mpr ne).pow_left k).pow_right (n+1)
  exact cop.dvd_of_dvd_mul_left d

/-- Repeated subtraction takes an even number of moves from the first
heap to a plain even-ratio pair. -/
private theorem first_pair (law : IsPSet L) (pa : 0 < a) (pt : 0 < t) (ea : 2 ∣ a)
    (et : 2 ∣ t) : pair (a*(a*t+1)) (a*t) ∈ L := by
  have py := Nat.mul_pos pa pt
  have px := Nat.mul_pos pa (show 0 < a*t+1 by omega)
  have C : a*(a*t+1) ≡ a [MOD 2*(a*t)] := by
    rw [Nat.mul_add,Nat.mul_one]
    have d := Nat.mul_dvd_mul_right ea (a*t)
    simpa only [zero_add] using d.modEq_zero_nat.add_right a
  exact (PairWindow.pair_same law py px pa C).mpr
    (BacherTriple.even_ratio_pair law pa pt (Nat.dvd_iff_mod_eq_zero.mp et))

/-- The negative odd-component phase passes the pair-level Near test. -/
theorem neg_pair_near : Near negative (PairHit negative) := by
  intro m pm B
  let a := 2^(Nat.factorial m)
  let t := 2*(m*(B+2)-1)
  have pa : 0 < a := Nat.pow_pos (by decide)
  have ea : 2 ∣ a := dvd_pow_self 2 (Nat.factorial_pos m).ne'
  have pt : B<t := by
    have h : B+2 ≤ m*(B+2) := by simpa using Nat.mul_le_mul_right (B+2) pm
    unfold t
    omega
  have et : 2 ∣ t := dvd_mul_right _ _
  have dt : m ∣ t+2 := by
    have h := Nat.mul_pos pm (show 0 < B+2 by omega)
    exact ⟨(B+2)*2,by unfold t; rw [← Nat.mul_assoc];omega⟩
  have py := Nat.mul_pos pa (show 0 < t by omega)
  have large : B<a*(a*t+1) := by
    have h : t ≤ a*t := by simpa using Nat.mul_le_mul_right t pa
    have g : a*t+1 ≤ a*(a*t+1) := by simpa using Nat.mul_le_mul_right (a*t+1) pa
    omega
  refine ⟨a*(a*t+1),large,first_heap pm dt,?_⟩
  intro L law
  exact (pair_test law (show 0 < a*(a*t+1) by omega) py (second_heap (Nat.factorial m) et)).mp
    (first_pair law pa (show 0 < t by omega) ea et)

theorem neg_pair_family :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends negative f ∧
      ∀ i j : ℕ, i<j → ∀ L : Set Pos, IsPSet L → pair (f i) (f j) ∈ L :=
  (pair_limit_iff negative).mp neg_pair_near

theorem strict_separation :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends negative f ∧
      ∀ i j : ℕ, i<j → ∀ L : Set Pos, IsPSet L → pair (f i) (f j) ∈ L) ∧
    ¬ ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends negative f ∧ EvenChain f :=
  ⟨neg_pair_family,neg_no_chain⟩

#print axioms neg_pair_near
#print axioms neg_pair_family
#print axioms strict_separation
end BCert.Residues.ModSeven
