import PolyGrade

/-!
The reciprocal progression modulo a prime power has a top coefficient
with additive order exactly p. Distinct shifts from the first p residues
have invertible differences, also at exponent zero.
-/
namespace BCert.Box

private theorem castUnit {p e n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p^e)) :=
  (ZMod.isUnit_iff_coprime n (p^e)).mpr ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right e)

theorem unitStep {p e : ℕ} (hp : p.Prime) (x y : ℕ) (hx : x<p) (hy : y<p)
    (ne : x≠y) : IsUnit ((x : ZMod (p^e)) - (y : ZMod (p^e))) := by
  rcases lt_or_gt_of_ne ne with h | h
  · rw [← neg_sub, ← Nat.cast_sub h.le]
    exact (castUnit hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).neg
  · rw [← Nat.cast_sub h.le]
    exact castUnit hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

theorem top {p j d r : ℕ} (hp : p.Prime) (odd : p%2=1) (hj : 0<j) (hd : 0<d)
    (hr : ¬ p ∣ r) :
    let k := p^(j*d+1)
    ∃ z : ZMod k, z ≠ 0 ∧ (p : ZMod k)*z = 0 ∧
      Grade (fun t : ℕ => ((↑(2*(r+2*p^j*t) : ℕ) : ZMod k))⁻¹) d z := by
  let k := p^(j*d+1)
  let _ : NeZero k := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have p2 := hp.two_le
  have two : IsUnit (2 : ZMod k) := by
    rw [← Nat.cast_ofNat]
    exact castUnit hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have four : IsUnit (4 : ZMod k) := by
    rw [show (4 : ZMod k) = 2 * 2 by ring1]
    exact two.mul two
  obtain ⟨u, hu⟩ := two.mul (castUnit (e:=j*d+1) hp hr)
  let b : ZMod k := (u⁻¹ : (ZMod k)ˣ)
  have hb : IsUnit b := (u⁻¹).isUnit
  have hab : (2 : ZMod k) * r * b = 1 := by
    rw [← hu]
    exact u.mul_inv
  have hz : (p : ZMod k)^(j*d+1) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self k
  have hn : (p : ZMod k)^(j*d) ≠ 0 := by
    rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
    have lo : p^0 < p^(j*d) := Nat.pow_lt_pow_right hp.one_lt (Nat.mul_pos hj hd)
    exact Nat.not_dvd_of_pos_of_lt ((Nat.pow_pos hp.pos).trans lo)
      (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _))
  let c : ZMod k := 4 * (p : ZMod k)^j
  have hc : c^(d+1) = 0 := by
    have le : j*d+1 ≤ j*(d+1) := by rw [Nat.mul_succ]; omega
    dsimp only [c]
    rw [mul_pow, ← pow_mul, pow_eq_zero_of_le le hz, mul_zero]
  let v := (-(4 : ZMod k)*b)^d*b
  have hv : IsUnit v := ((four.neg.mul hb).pow d).mul hb
  have heq : (-c*b)^d*b = (p : ZMod k)^(j*d)*v := by
    rw [show -c*b = (p : ZMod k)^j * (-(4 : ZMod k)*b) by dsimp only [c]; ring1,
      mul_pow, pow_mul, mul_assoc]
  refine ⟨(-c*b)^d*b, ?_, ?_, ?_⟩
  · rw [heq, ne_eq, hv.mul_left_eq_zero]
    exact hn
  · rw [heq, ← mul_assoc, ← pow_succ', hz, zero_mul]
  · have fun_eq :
        (fun t : ℕ => ((↑(2*(r+2*p^j*t) : ℕ) : ZMod k))⁻¹) =
        (fun t : ℕ => ((2 : ZMod k)*r + c*(t : ZMod k))⁻¹) := by
      funext t
      simp only [c, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      ring1
    rw [fun_eq]
    exact reciprocal d _ b c hab hc

#print axioms unitStep
#print axioms top

end BCert.Box
