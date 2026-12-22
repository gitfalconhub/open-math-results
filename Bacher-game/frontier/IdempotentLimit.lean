import DivisorLimit
import Mathlib.NumberTheory.PowModTotient

/-! For every set Z of primes containing 2, an explicit even-quotient
chain tending to the phase 0 on Z and 1 on the other primes.
Membership of composite numbers in Z is ignored. -/

namespace BCert.Residues.Idempotent
open scoped Classical
noncomputable section

variable (Z : Set ℕ) {p n k i j : ℕ}

/-- Selected primes up to n+2. -/
def primes (n : ℕ) : Finset ℕ :=
  (Finset.range (n+3)).filter (fun p => p.Prime ∧ p ∈ Z)

def base (n : ℕ) : ℕ := ∏ p ∈ primes Z n, p

/-- Raise the product of selected primes to the factorial exponent. -/
def heap (n : ℕ) : ℕ := base Z n ^ Nat.factorial (n+2)

private theorem mem : p ∈ primes Z n ↔ p ≤ n+2 ∧ p.Prime ∧ p ∈ Z := by
  simp only [primes,Finset.mem_filter,Finset.mem_range]
  exact and_congr_left' (by omega)

private theorem divides_base (hp : p.Prime) (pz : p ∈ Z) (le : p ≤ n+2) :
    p ∣ base Z n := by
  exact Finset.dvd_prod_of_mem id ((mem Z).mpr ⟨le,hp,pz⟩)

private theorem base_pos (n : ℕ) : 0 < base Z n := by
  apply Finset.prod_pos
  intro p h
  exact ((mem Z).mp h).2.1.pos

theorem heap_pos (n : ℕ) : 0 < heap Z n := Nat.pow_pos (base_pos Z n)

private theorem base_dvd (le : i ≤ j) : base Z i ∣ base Z j := by
  apply Finset.prod_dvd_prod_of_subset
  intro p h
  obtain ⟨b,hp,pz⟩ := (mem Z).mp h
  exact (mem Z).mpr ⟨by omega,hp,pz⟩

private theorem coprime (hp : p.Prime) (pz : p ∉ Z) :
    (base Z n).Coprime p := by
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨_,prime,z⟩ := (mem Z).mp hq
  exact (Nat.coprime_primes prime hp).mpr (fun e => pz (e ▸ z))

private theorem power_div {a b : ℕ} (h : a ∣ b) (k : ℕ) : a^k ∣ b^k := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨m^k,Nat.mul_pow _ _ _⟩

theorem chain (two : 2 ∈ Z) : EvenChain (heap Z) := by
  intro i j lt
  have dl := divides_base Z Nat.prime_two two (show 2 ≤ j+2 by omega)
  have dd := power_div (base_dvd Z lt.le) (Nat.factorial (i+2))
  have d := Nat.mul_dvd_mul dl dd
  rw [← Nat.pow_succ'] at d
  exact dvd_trans d (Nat.pow_dvd_pow _
    (Nat.factorial_lt_of_lt (by omega) (by omega)))

theorem increasing (two : 2 ∈ Z) : StrictMono (heap Z) := by
  intro i j lt
  have h := Nat.le_of_dvd (heap_pos Z j) (chain Z two i j lt)
  have := heap_pos Z i
  omega

private theorem prime_power (hp : p.Prime) (small : p^k ≤ n+2) :
    heap Z n ≡ (if p ∈ Z then 0 else 1) [MOD p^k] := by
  by_cases zero : k=0
  · simp [zero,Nat.ModEq,Nat.mod_one]
  have pp : 0 < p^k := Nat.pow_pos hp.pos
  by_cases hz : p ∈ Z
  · rw [if_pos hz]
    apply Nat.modEq_zero_iff_dvd.mpr
    have le : p ≤ p^k := Nat.le_of_dvd pp (dvd_pow_self p zero)
    have kl : k ≤ n+2 := le_trans (Nat.lt_pow_self hp.one_lt).le small
    have d := power_div (divides_base Z hp hz (le.trans small)) k
    exact dvd_trans d (Nat.pow_dvd_pow _ (kl.trans (Nat.self_le_factorial _)))
  rw [if_neg hz]
  have c : (base Z n).Coprime (p^k) := (coprime Z hp hz).pow_right k
  have h := Nat.ModEq.pow_totient c
  obtain ⟨l,hl⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr pp)
    ((Nat.totient_le _).trans small)
  unfold heap
  rw [hl,Nat.pow_mul]
  simpa using h.pow l

private theorem steady (two : 2 ∈ Z) (pi : 0 < i) (le : i ≤ j) :
    heap Z j ≡ heap Z i [MOD i] := by
  have h := (increasing Z two).monotone le
  symm
  apply (Nat.modEq_iff_dvd' h).mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp d
  have small := Nat.le_of_dvd pi d
  exact (Nat.modEq_iff_dvd' h).mp
    ((prime_power Z hp (by omega)).trans (prime_power Z hp (by omega)).symm)

/-- The stable residues of the explicit chain. -/
def phase (two : 2 ∈ Z) : Residues where
  val m := heap Z m % m
  small _ h := Nat.mod_lt _ h
  compat m n pm pn d :=
    ((Nat.mod_modEq _ n).of_dvd d).trans
      ((steady Z two pm (Nat.le_of_dvd pn d)).trans (Nat.mod_modEq _ m).symm)

theorem tends (two : 2 ∈ Z) : Tends (phase Z two) (heap Z) := by
  intro m pm
  exact ⟨m,fun j hj => (steady Z two pm hj).trans (Nat.mod_modEq _ m).symm⟩

theorem at_prime_power (two : 2 ∈ Z) (hp : p.Prime) (k : ℕ) :
    (phase Z two).val (p^k) ≡ (if p ∈ Z then 0 else 1) [MOD p^k] :=
  (Nat.mod_modEq _ _).trans (prime_power Z hp (by omega))

theorem support (two : 2 ∈ Z) (hp : p.Prime) : p ∈ (phase Z two).support ↔ p ∉ Z := by
  constructor
  · rintro ⟨_,k,bad⟩ inz
    have h := at_prime_power Z two hp k
    rw [if_pos inz] at h
    exact bad (Nat.modEq_zero_iff_dvd.mp h)
  intro out
  refine ⟨hp,1,?_⟩
  have h := at_prime_power Z two hp 1
  rw [if_neg out] at h
  intro d
  have dp := Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  rw [pow_one] at dp
  exact hp.one_lt.not_ge (Nat.le_of_dvd (by decide) dp)

/-- Realize any specified set of vanishing primes containing 2. -/
theorem realize (two : 2 ∈ Z) :
    ∃ ξ : Residues, StrictMono (heap Z) ∧ (∀ i, 0<heap Z i) ∧ Tends ξ (heap Z) ∧
      EvenChain (heap Z) ∧ (∀ p : ℕ, p.Prime → (p ∈ ξ.support ↔ p ∉ Z)) :=
  ⟨phase Z two,increasing Z two,heap_pos Z,tends Z two,chain Z two,
    fun _ hp => support Z two hp⟩

#print axioms at_prime_power
#print axioms realize
end
end BCert.Residues.Idempotent
