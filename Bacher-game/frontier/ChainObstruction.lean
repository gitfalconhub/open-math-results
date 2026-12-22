import IdempotentLimit

/-! A pair of explicit compatible phases with identical vanishing primes
and opposite answers to the even-quotient chain test. This concerns
chain limits only. -/

namespace BCert.Residues.ModSeven

variable {m n x p : ℕ} {ξ : Residues}

private theorem sum_zero (ξ : Residues) (pm : 0 < m) :
    (m - ξ.val m) % m + ξ.val m ≡ 0 [MOD m] := by
  apply ((Nat.mod_modEq (m - ξ.val m) m).add_right (ξ.val m)).trans
  rw [Nat.sub_add_cancel (ξ.small _ pm).le]
  exact (dvd_refl _).modEq_zero_nat

/-- Coordinatewise negation. -/
def opposite (ξ : Residues) : Residues where
  val m := (m - ξ.val m) % m
  small _ h := Nat.mod_lt _ h
  compat m n pm pn d := by
    have s := ((sum_zero ξ pn).of_dvd d).trans (sum_zero ξ pm).symm
    exact Nat.ModEq.add_right_cancel (ξ.compat m n pm pn d) s

/-- If a phase is a unit at every odd prime, its positive ordinary
divisors are powers of two. This implication does not require NullTwo. -/
theorem power_of_divisor (unit : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ Divides ξ p)
    (px : 0<x) (d : Divides ξ x) : ∃ k : ℕ, x = 2^k := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x=1
    · exact ⟨0,by simp [e]⟩
    obtain ⟨p,hp,hx⟩ := Nat.exists_prime_and_dvd e
    have eq : p=2 := by
      by_contra ne
      exact unit p hp ne (d.restrict hp.pos px hx)
    subst p
    obtain ⟨y,rfl⟩ := hx
    have py : 0<y := by omega
    obtain ⟨k,rfl⟩ := ih y (by omega) py (d.restrict py px (dvd_mul_left _ _))
    exact ⟨k+1,by rw [Nat.pow_succ']⟩

private theorem cycle (k : ℕ) :
    2^k%7=1 ∨ 2^k%7=2 ∨ 2^k%7=4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_mod]
    rcases ih with h|h|h <;> rw [h] <;> decide

theorem residue (unit : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ Divides ξ p)
    (near : Near ξ (Divides ξ)) : ξ.val 7=1 ∨ ξ.val 7=2 ∨ ξ.val 7=4 := by
  obtain ⟨x,px,c,d⟩ := near 7 (by decide) 0
  obtain ⟨k,rfl⟩ := power_of_divisor unit px d
  change 2^k%7=ξ.val 7%7 at c
  rw [Nat.mod_eq_of_lt (ξ.small _ (by decide))] at c
  rw [← c]
  exact cycle k

noncomputable def positive : Residues := Idempotent.phase {2} (by simp)
noncomputable def negative : Residues := opposite positive

theorem pos_tends : Tends positive (Idempotent.heap {2}) :=
  Idempotent.tends {2} (by simp)

theorem neg_zero : NullTwo negative := by
  intro k
  have c : positive.val (2^k) ≡ 0 [MOD 2^k] := by
    simpa only [positive,if_pos (show 2 ∈ ({2} : Set ℕ) by simp)] using
      Idempotent.at_prime_power {2} (by simp) Nat.prime_two k
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  change positive.val (2^k) % (2^k) = 0 % (2^k) at c
  rw [Nat.mod_eq_of_lt (positive.small _ pos),Nat.zero_mod] at c
  change 2^k ∣ (2^k - positive.val (2^k)) % 2^k
  simp [c]

theorem neg_odd (hp : p.Prime) (odd : p ≠ 2) (k : ℕ) :
    negative.val (p^(k+1)) = p^(k+1)-1 := by
  have pp : 1 < p^(k+1) := lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd (Nat.pow_pos hp.pos) (dvd_pow_self p (by omega)))
  have c : positive.val (p^(k+1)) ≡ 1 [MOD p^(k+1)] := by
    simpa only [positive,if_neg (show p ∉ ({2} : Set ℕ) by simpa using odd)] using
      Idempotent.at_prime_power {2} (by simp) hp (k+1)
  change positive.val (p^(k+1)) % (p^(k+1)) = 1 % (p^(k+1)) at c
  rw [Nat.mod_eq_of_lt (positive.small _ (by omega)),Nat.mod_eq_of_lt pp] at c
  change (p^(k+1)-positive.val (p^(k+1))) % p^(k+1) = p^(k+1)-1
  rw [c,Nat.mod_eq_of_lt (by omega)]

theorem neg_prime (hp : p.Prime) (odd : p ≠ 2) : negative.val p = p-1 := by
  have h := neg_odd hp odd 0
  rw [zero_add,pow_one] at h
  exact h

theorem neg_unit (hp : p.Prime) (odd : p ≠ 2) : ¬ Divides negative p := by
  have h := neg_prime hp odd
  intro d
  have le := Nat.le_of_dvd (show 0<negative.val p by have := hp.one_lt;omega)
    (show p ∣ negative.val p from d)
  exact (negative.small _ hp.pos).not_ge le

private theorem impossible {x : ℕ} (r : x=1 ∨ x=2 ∨ x=4) (h : x=6) : False := by omega

theorem neg_no_chain :
    ¬ ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends negative f ∧ EvenChain f := by
  intro h
  have r := residue (fun _ hp ne => neg_unit hp ne) ((divisor_chain_iff negative).mp h).2
  exact impossible r (neg_prime (show Nat.Prime 7 by decide) (by decide))

theorem pos_has_chain :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends positive f ∧ EvenChain f :=
  ⟨Idempotent.heap {2},Idempotent.increasing {2} (by simp),Idempotent.heap_pos {2},
    pos_tends,Idempotent.chain {2} (by simp)⟩

theorem same_support : positive.support=negative.support := by
  ext p
  constructor
  · rintro ⟨hp,k,hk⟩
    have odd : p≠2 := by
      intro e
      subst p
      have c := ((Idempotent.support {2} (by simp) Nat.prime_two).mp ⟨hp,k,hk⟩)
      exact c (by simp)
    exact ⟨hp,1,by rw [pow_one]; exact neg_unit hp odd⟩
  rintro ⟨hp,k,hk⟩
  apply (Idempotent.support {2} (by simp) hp).mpr
  intro h
  obtain rfl := Set.mem_singleton_iff.mp h
  exact hk (neg_zero k)

#print axioms residue
#print axioms neg_odd
#print axioms neg_zero
#print axioms neg_no_chain
#print axioms pos_has_chain
#print axioms same_support
end BCert.Residues.ModSeven
