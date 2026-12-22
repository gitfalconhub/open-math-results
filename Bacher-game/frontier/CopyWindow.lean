import DilationTest
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic

/- A periodic condition can be tested at arbitrarily high powers of p
   using just the permitted multiples in one period. -/
namespace BCert.Copies
variable {p P D R a x y : ℕ} {F : ℕ → Prop}

def Frequent (p : ℕ) (F : ℕ → Prop) : Prop :=
  ∀ n m : ℕ, ∃ v > m, p^n ∣ v ∧ F v

theorem same (step : ∀ x ≥ a, F (x+P) ↔ F x) (low : a ≤ x) (le : x ≤ y)
    (e : x ≡ y [MOD P]) : F y ↔ F x := by
  obtain ⟨t,rfl⟩ := (Nat.modEq_iff_exists_eq_add le).mp e
  exact repeatPeriod step x low t

/-- D is the part of the period supported on primes of p.
    The integers p and D need not themselves be prime. -/
theorem frequent_iff (hp : 0 < p) (period : 0 < P) (factor : P=D*R)
    (cop : p.Coprime R) (pow : ∃ k : ℕ, D ∣ p^k)
    (step : ∀ x ≥ a, F (x+P) ↔ F x) :
    Frequent p F ↔ ∃ y ≥ a, y < a+P ∧ D ∣ y ∧ F y := by
  have dp : 0 < D := Nat.pos_of_ne_zero (fun z => by simp [z] at factor;omega)
  have rp : 0 < R := Nat.pos_of_ne_zero (fun z => by simp [z] at factor;omega)
  constructor
  · intro H
    obtain ⟨k,dv⟩ := pow
    obtain ⟨x,hx,d,h⟩ := H k a
    let y := a+(x-a)%P
    have low : a ≤ y := Nat.le_add_right _ _
    have high : y < a+P := Nat.add_lt_add_left (Nat.mod_lt _ period) _
    have le : y ≤ x := by unfold y;have := Nat.mod_le (x-a) P;omega
    have e : y ≡ x [MOD P] := by
      have E := (Nat.mod_modEq (x-a) P).add_left a
      rwa [Nat.add_sub_of_le hx.le] at E
    have dvd : D ∣ P := ⟨R,factor⟩
    exact ⟨y,low,high,Nat.modEq_zero_iff_dvd.mp
      ((e.of_dvd dvd).trans (dvd_trans dv d).modEq_zero_nat),(same step low le e).mp h⟩
  rintro ⟨y,lo,_,⟨t,rfl⟩,ok⟩ n m
  obtain ⟨w,h₀,h₁⟩ := Nat.chineseRemainder (cop.pow_left n) 0 t
  let q := p^n*R*(m+t+1)+w
  have huge : m+t+1 ≤ q := by
    have pos : 1 ≤ p^n*R := Nat.mul_pos (Nat.pow_pos hp) rp
    have l := Nat.mul_le_mul_right (m+t+1) pos
    rw [Nat.one_mul] at l
    exact l.trans (Nat.le_add_right _ _)
  have eq : q ≡ w [MOD p^n*R] := Nat.ModEq.modulus_mul_add
  have d := Nat.modEq_zero_iff_dvd.mp
    ((eq.of_dvd (dvd_mul_right _ _)).trans h₀)
  have r : q ≡ t [MOD R] := (eq.of_dvd (dvd_mul_left _ _)).trans h₁
  have c : D*t ≡ D*q [MOD P] := by rw [factor];exact r.symm.mul_left' D
  have le : q ≤ D*q := by simpa using Nat.mul_le_mul_right q dp
  exact ⟨D*q,by omega,dvd_mul_of_dvd_right d D,
    (same step lo (Nat.mul_le_mul_left D (by omega)) c).mpr ok⟩

/-- A finite form of the test for a prime p and any positive period. -/
theorem prime_window (prime : p.Prime) (period : 0 < P)
    (step : ∀ x ≥ a, F (x+P) ↔ F x) :
    ∃ e R : ℕ, P=p^e*R ∧ p.Coprime R ∧
      (Frequent p F ↔ ∃ y ≥ a, y < a+P ∧ p^e ∣ y ∧ F y) := by
  obtain ⟨e,R,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd period.ne' p prime.ne_one
  have cp := prime.coprime_iff_not_dvd.mpr nd
  exact ⟨e,R,eq,cp,frequent_iff prime.pos period eq cp ⟨e,dvd_refl _⟩ step⟩

#print axioms same
#print axioms frequent_iff
#print axioms prime_window
end BCert.Copies
