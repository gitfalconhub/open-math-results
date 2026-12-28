import BoxOrder

/-!
Two consecutive starts. A mixed coefficient retains additive order p
whenever a two-term polynomial does not vanish modulo p.
-/
namespace BCert.Box
variable {p j d r : ℕ} {a b : ℤ}

theorem together {R : Type} [CommRing R] {f g : ℕ → R} {z v : R}
    (h : Grade f d z) (k : Grade g d v) :
    Grade (fun t => f t + g t) d (z+v) := by
  induction d generalizing f g z v with
  | zero =>
    rw [Grade] at h k ⊢
    intro n
    rw [h,k]
  | succ d ih =>
    rw [Grade] at h k ⊢
    intro x y
    have e := ih (h x y) (k x y)
    rw [show (fun n => f (n+x)+g (n+x)-(f (n+y)+g (n+y))) =
      fun n => (f (n+x)-f (n+y))+(g (n+x)-g (n+y)) by funext n;ring1]
    rw [add_mul, add_mul]
    exact e

theorem liftUnit {e : ℕ} {x : ℤ} (hp : p.Prime)
    (nz : (x : ZMod p) ≠ 0) : IsUnit (x : ZMod (p^(e+1))) := by
  let k := p^(e+1)
  let _ : NeZero k := ⟨(Nat.pow_pos hp.pos).ne'⟩
  let f : ZMod k →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) _
  let y : ZMod k := x
  have py : ¬ p ∣ y.val := by
    intro h
    have s := (ZMod.natCast_eq_zero_iff y.val p).mpr h
    have z : f y = 0 := by rw [← ZMod.natCast_zmod_val y, map_natCast]; exact s
    exact nz (by simpa only [y,map_intCast] using z)
  have u : IsUnit (↑y.val : ZMod k) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr py).symm.pow_right _)
  rwa [ZMod.natCast_zmod_val] at u

theorem ramp {s : ℕ} (hp : p.Prime) (odd : p%2=1) (hj : 0 < j) (ok : ¬p ∣ s)
    (d : ℕ) :
    let k := p^(j*d+1)
    ∃ z : ZMod k, z * (s : ZMod k)^(d+1) =
      (p : ZMod k)^(j*d) * (-2 : ZMod k)^d * (2 : ZMod k)⁻¹ ∧
      (p : ZMod k)*z = 0 ∧
      Grade (fun t : ℕ => ((↑(2*(s+2*p^j*t) : ℕ) : ZMod k))⁻¹) d z := by
  let k := p^(j*d+1)
  let _ : NeZero k := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have h2 := hp.two_le
  have two : IsUnit (2 : ZMod k) := by
    rw [← Nat.cast_ofNat]
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) (by omega))).symm.pow_right _)
  have hs : IsUnit (s : ZMod k) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr ok).symm.pow_right _)
  let u := (2 : ZMod k) * s
  let v := u⁻¹
  have inv : u*v=1 := ZMod.mul_inv_of_unit _ (two.mul hs)
  have ve : v * (s : ZMod k) = (2 : ZMod k)⁻¹ := by
    apply Eq.symm
    apply ZMod.inv_eq_of_mul_eq_one
    rw [show (2 : ZMod k)*(v*s)=u*v by unfold u;ring1,inv]
  have hz : (p : ZMod k)^(j*d+1) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self k
  let c := 4 * (p : ZMod k)^j
  have hc : c^(d+1) = 0 := by
    have le : j*d+1 ≤ j*(d+1) := by rw [Nat.mul_succ]; omega
    dsimp only [c]
    rw [mul_pow, ← pow_mul, pow_eq_zero_of_le le hz, mul_zero]
  refine ⟨(-c*v)^d*v,?_,?_,?_⟩
  · have f : -c*v*s = (p : ZMod k)^j*(-2) := by
      calc
        _ = ((p : ZMod k)^j*(-2))*(u*v) := by dsimp only [c,u];ring1
        _ = _ := by rw [inv,mul_one]
    rw [show (-c*v)^d*v*s^(d+1) = (-c*v*s)^d*(v*s) by rw [mul_pow,pow_succ];ring1,
      f,ve,mul_pow,← pow_mul]
  · rw [show -c*v = (p : ZMod k)^j*(-4*v) by unfold c;ring1,mul_pow,← pow_mul,
      ← mul_assoc,← mul_assoc,← pow_succ',hz,zero_mul,zero_mul]
  · have eq : (fun t : ℕ => ((↑(2*(s+2*p^j*t) : ℕ) : ZMod k))⁻¹) =
        (fun t : ℕ => (u+c*(t : ZMod k))⁻¹) := by
      funext t
      simp only [c,u,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
      congr 1
      ring1
    rw [eq]
    exact reciprocal d _ v c inv hc


theorem leading {x y : ZMod (p^(j*d+1))}
    (hp : p.Prime) (odd : p%2=1)
    (e : (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0)
    (hx : x * (r : ZMod (p^(j*d+1)))^(d+1) = (p : ZMod (p^(j*d+1)))^(j*d)*(-2)^d * (2 : ZMod (p^(j*d+1)))⁻¹)
    (hy : y * ((r : ZMod (p^(j*d+1)))+1)^(d+1) = (p : ZMod (p^(j*d+1)))^(j*d)*(-2)^d * (2 : ZMod (p^(j*d+1)))⁻¹) :
    a*x + b*y ≠ 0 := by
  let k := p^(j*d+1)
  let _ : NeZero k := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have h2 := hp.two_le
  have two : IsUnit (2 : ZMod k) := by
    rw [← Nat.cast_ofNat]
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) (by omega))).symm.pow_right _)
  have inv : IsUnit (2 : ZMod k)⁻¹ := by
    obtain ⟨u,hu⟩ := two
    rw [← hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  let s := (r : ZMod k)^(d+1)
  let t := ((r : ZMod k)+1)^(d+1)
  have ok : IsUnit ((a : ZMod k)*t+(b : ZMod k)*s) := by
    have z := liftUnit (e:=j*d) (x:=a*((r : ℤ)+1)^(d+1)+b*(r : ℤ)^(d+1)) hp
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_mul, Int.cast_pow] at z
    exact z e
  have nn : (p : ZMod k)^(j*d) ≠ 0 := by
    rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hp.pos)
      (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _))
  let u := (p : ZMod k)^(j*d)*(-2)^d * (2 : ZMod k)⁻¹
  change x*s=u at hx
  change y*t=u at hy
  intro h
  have eq : u*((a : ZMod k)*t+(b : ZMod k)*s) = 0 := by
    calc
      _ = (a : ZMod k)*t*(x*s)+(b : ZMod k)*s*(y*t) := by rw [hx,hy];ring1
      _ = (a*x+b*y)*s*t := by ring1
      _ = 0 := by rw [h,zero_mul,zero_mul]
  unfold u at eq
  rw [ok.mul_left_eq_zero,inv.mul_left_eq_zero,(two.neg.pow d).mul_left_eq_zero] at eq
  exact nn eq

def recip (p j d r t : ℕ) : ZMod (p^(j*d+1)) :=
  ((↑(2*(r+2*p^j*t) : ℕ) : ZMod (p^(j*d+1))))⁻¹

theorem mixedGrade (hp : p.Prime) (odd : p%2=1) (hj : 0 < j)
    (ok : ¬p ∣ r) (ok' : ¬p ∣ (r+1))
    (e : (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0) :
    let k := p^(j*d+1)
    ∃ z : ZMod k, z≠0 ∧ (p : ZMod k)*z=0 ∧
      Grade (fun t => a * recip p j d r t + b * recip p j d (r+1) t) d z := by
  obtain ⟨x,hx,px,gx⟩ := ramp hp odd hj ok d
  obtain ⟨y,hy,py,gy⟩ := ramp hp odd hj ok' d
  rw [Nat.cast_add,Nat.cast_one] at hy
  refine ⟨_,leading hp odd e hx hy,?_,together (scale _ gx) (scale _ gy)⟩
  rw [mul_add,mul_left_comm _ (a : ZMod (p^(j*d+1))),px,mul_zero,
    mul_left_comm _ (b : ZMod (p^(j*d+1))),py,mul_zero,zero_add]

#print axioms together
#print axioms liftUnit
#print axioms leading
#print axioms mixedGrade

#print axioms ramp
end BCert.Box
