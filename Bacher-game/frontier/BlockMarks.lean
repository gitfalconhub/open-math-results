import SlideMass
import BlockForm

/-! A negative imaginary part excludes an even canonical inverse. -/
namespace BCert.Box
open scoped Real

private theorem negativeHalf {k : ℕ} [NeZero k] {a : ZMod k}
    (h : (ZMod.stdAddChar a).im < 0) : k < 2 * a.val := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
  by_contra bad
  have bound : 2 * (a.val : ℝ) ≤ k := by exact_mod_cast (not_lt.mp bad)
  have kpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have le : 2 * ((a.val : ℝ) / k) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ kpos, one_mul]
    exact bound
  exact (not_lt_of_ge (Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by nlinarith [Real.pi_pos]))) h

theorem negativeHit {p j d r t : ℕ} [NeZero p] (hp : p.Prime) (gt : 2 < p)
    (hj : 0 < j) (nd : ¬p ∣ r) (h : (angleAt p j d r t).im < 0) :
    ¬ EvenInverse (p^(j*d+1)) (r+2*p^j*t) := by
  let k := p^(j*d+1)
  let s := r+2*p^j*t
  have dv : p ∣ 2*p^j*t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p hj.ne') 2) t
  have ns : ¬ p ∣ s := mt (Nat.dvd_add_iff_left dv).mpr nd
  have unit : IsUnit (↑(2*s : ℕ) : ZMod k) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd, hp.dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) gt, ns⟩
  have hi : k < 2 * ((↑(2*s : ℕ) : ZMod k)⁻¹).val :=
    negativeHalf (a := recip p j d r t) h
  rintro ⟨_, b, even, _, lt, hb⟩
  have eq : (↑(2*s : ℕ) : ZMod k)⁻¹ = ↑(b/2 : ℕ) := by
    apply unit.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ unit, ← Nat.cast_mul,
      show 2*s*(b/2) = b*s by rw [Nat.mul_right_comm, show 2*(b/2) = b by omega]]
    rw [← Nat.cast_one (R := ZMod k), eq_comm, ZMod.natCast_eq_natCast_iff]
    exact hb
  rw [eq, ZMod.val_natCast_of_lt (show b/2 < k by omega)] at hi
  omega

#print axioms negativeHit
end BCert.Box
