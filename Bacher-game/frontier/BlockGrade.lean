import BlockForm

/-!
Clear the denominators of all leading coefficients at once. The safe
block hypothesis is exactly the nonvanishing of the resulting form
modulo p. Its lift is a unit modulo the prime power.
-/
namespace BCert.Box
open Finset

variable {p j d r L : ℕ} {a : Fin L → ℤ}

private theorem zeroGrade (R : Type) [CommRing R] (d : ℕ) :
    Grade (fun _ => (0 : R)) d 0 := by
  induction d with
  | zero => rw [Grade]; exact fun _ => rfl
  | succ n ih =>
    rw [Grade]
    intro x y
    simp only [sub_zero, zero_mul]
    exact ih

private theorem grades {R : Type} [CommRing R] {f : Fin L → ℕ → R}
    {z : Fin L → R} (s : Finset (Fin L)) (h : ∀ i, Grade (f i) d (z i)) :
    Grade (fun t => ∑ i ∈ s, f i t) d (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact zeroGrade R d
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact together (h i) ih

private theorem clearFactors {R : Type} [CommRing R] (b f z : Fin L → R)
    (c : R) (hc : ∀ i, z i * f i = c) :
    (∑ i, b i * z i) * (∏ i, f i) =
      c * ∑ i, b i * ∏ q ∈ univ.erase i, f q := by
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase _ f hi, ← hc i]
  ring1

private theorem formUnit (hp : p.Prime) (e : leadingForm p d r a ≠ 0) (m : ℕ) :
    IsUnit (∑ i, (a i : ZMod (p^(m+1))) *
      ∏ q ∈ univ.erase i, (↑(r+q.val) : ZMod (p^(m+1)))^(d+1)) := by
  have h := liftUnit (e := m)
    (x := ∑ i, a i * ∏ q ∈ univ.erase i, (↑(r+q.val) : ℤ)^(d+1)) hp
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast] at h
  exact h e

theorem blockLeading (hp : p.Prime) (odd : p%2=1) (e : leadingForm p d r a ≠ 0)
    (z : Fin L → ZMod (p^(j*d+1)))
    (h : ∀ i, z i * (↑(r+i.val) : ZMod (p^(j*d+1)))^(d+1) =
      (p : ZMod (p^(j*d+1)))^(j*d) * (-2)^d * (2 : ZMod (p^(j*d+1)))⁻¹) :
    (∑ i, (a i : ZMod (p^(j*d+1))) * z i) ≠ 0 := by
  let k := p^(j*d+1)
  let _ : NeZero k := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have h2 := hp.two_le
  have two : IsUnit (2 : ZMod k) := by
    rw [← Nat.cast_ofNat]
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2)
        (by omega))).symm.pow_right _)
  have inv : IsUnit (2 : ZMod k)⁻¹ := by
    obtain ⟨u,hu⟩ := two
    rw [← hu, ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have nn : (p : ZMod k)^(j*d) ≠ 0 := by
    rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hp.pos)
      (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _))
  have eq := (clearFactors (fun i => (a i : ZMod k))
    (fun i => (↑(r+i.val) : ZMod k)^(d+1)) z _ h).symm
  intro bad
  rw [bad, zero_mul, (formUnit hp e (j*d)).mul_left_eq_zero,
    inv.mul_left_eq_zero, (two.neg.pow d).mul_left_eq_zero] at eq
  exact nn eq

/-- The sum of reciprocal phases has a nonzero leading coefficient
annihilated by p whenever its cleared form is nonzero modulo p. -/
theorem blockGrade (hp : p.Prime) (odd : p%2=1) (hj : 0 < j)
    (ok : ∀ i : Fin L, ¬p ∣ r+i.val) (e : leadingForm p d r a ≠ 0) :
    let k := p^(j*d+1)
    ∃ z : ZMod k, z ≠ 0 ∧ (p : ZMod k)*z = 0 ∧
      Grade (fun t => ∑ i, (a i : ZMod k) * recip p j d (r+i.val) t) d z := by
  let k := p^(j*d+1)
  choose z hz using fun i : Fin L => ramp hp odd hj (ok i) d
  refine ⟨_, blockLeading hp odd e z (fun i => (hz i).1), ?_, ?_⟩
  · rw [mul_sum]
    apply sum_eq_zero
    intro i _
    rw [mul_left_comm _ (a i : ZMod k), (hz i).2.1, mul_zero]
  · exact grades (f := fun i t => (a i : ZMod k) * recip p j d (r+i.val) t)
      (z := fun i => (a i : ZMod k) * z i) univ (fun i => scale _ (hz i).2.2)

#print axioms blockLeading
#print axioms blockGrade
end BCert.Box
