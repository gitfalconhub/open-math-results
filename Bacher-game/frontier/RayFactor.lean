import LiftSeeds
import RayBarrier

namespace BCert.RayProjection
open Single
variable {a b p u : ℕ}

/-- The larger pile contributes its entire odd part. The smaller
    pile can lose at most a factor of three. -/
theorem forced (h : Ray a b) (g : Good (members [b,a])) (many : Unbounded [b,a])
    (per : Period a b p) : b ∣ p ∧ 2*a*b ∣ 3*p := by
  have ha := h.ha
  obtain ⟨L,law⟩ := exists_game
  have da : 2*a ∣ 3*p := member_dvd many (by omega) (by simp) per
  have db : b ∣ p := dvd_trans (dvd_mul_left b 2) ((period_test law h g many).mp per).1
  have cp : Nat.Coprime (2*a) b :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h.odd)).mul_left h.cop
  exact ⟨db,cp.mul_dvd_of_dvd_of_dvd da (dvd_mul_of_dvd_right db _)⟩

theorem sharp_coprime (h : Ray a b) (g : Good (members [b,a])) (many : Unbounded [b,a])
    (no : ¬3∣a) : Period a b p ↔ 2*a*b ∣ p := by
  obtain ⟨L,law⟩ := exists_game
  refine ⟨?_,fun d => (period_hit law h g).mpr (full_step law h d)⟩
  intro per
  obtain ⟨⟨k,e⟩,large⟩ := forced h g many per
  have lt := h.lt
  have cp : Nat.Coprime (2*a) 3 :=
    (by decide : Nat.Coprime 2 3).mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr no).symm
  rw [e,Nat.mul_comm b k,←Nat.mul_assoc] at large
  have d := cp.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_right (by omega : 0<b)).mp large)
  rw [e,Nat.mul_comm b k]
  exact Nat.mul_dvd_mul_right d b

theorem Period.mul (per : Period a b p) (j : ℕ) : Period a b (p*j) := by
  obtain ⟨M,f⟩ := per
  exact ⟨M,fun x hx => repeatPeriod f x hx j⟩

theorem Period.cancel (per : Period a b (p+u)) (old : Period a b u) : Period a b p := by
  obtain ⟨M,f⟩ := per
  obtain ⟨N,g⟩ := old
  refine ⟨M+N,?_⟩
  intro x big
  have z := f x (by omega)
  rwa [←Nat.add_assoc,g _ (by omega)] at z

#print axioms forced
#print axioms sharp_coprime
#print axioms Period.mul
#print axioms Period.cancel
end BCert.RayProjection
