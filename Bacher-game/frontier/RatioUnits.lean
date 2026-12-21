import RatioBound

/- Elementary arithmetic for constructing P blocks in Roland Bacher's game. -/
namespace PairWindow
variable {r a m n : ℕ}

private theorem squares_descend (g : m.Coprime n)
    (h : ∀ w : ℕ, w.Coprime (m*n) → w*w ≡ 1 [MOD m*n])
    (c : a.Coprime m) : a*a ≡ 1 [MOD m] := by
  obtain ⟨w,wa,wo⟩ := Nat.chineseRemainder g a 1
  have cm : w.Coprime m := wa.gcd_eq.trans c.gcd_eq_one
  have cn : w.Coprime n := wo.gcd_eq.trans (Nat.gcd_one_left n)
  exact ((wa.mul wa).symm.trans ((h w (cm.mul_right cn)).of_mul_right n))

/-- If every unit squares to one then the modulus divides 24. The odd part
    must divide 2²−1 and the power of two must divide 3²−1. -/
theorem unit_obstruction (hr : 0<r) (big : ¬r∣12) :
    ∃ a : ℕ, a.Coprime (2*r) ∧ ¬(a*a ≡ 1 [MOD 2*r]) := by
  by_contra hz
  have h : ∀ w : ℕ, w.Coprime (2*r) → w*w ≡ 1 [MOD 2*r] :=
    fun w c => by_contra fun z => hz ⟨w,c,z⟩
  obtain ⟨j,t,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show 2*r ≠ 0 by omega)
  rw [eq] at h
  have ct := Nat.coprime_two_left.mpr odd
  have g := ct.pow_left j
  have m := squares_descend g h ((by decide : Nat.Coprime 3 2).pow_right j)
  rw [Nat.mul_comm (2^j)] at h
  have n := squares_descend g.symm h ct
  have p : 2^j ∣ 8 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3*3)).mp m.symm
  have q : t ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2*2)).mp n.symm
  apply big
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
  rw [eq]
  exact (show 2^j*t ∣ 8*3 from mul_dvd_mul p q)

theorem get_inverse (c : a.Coprime m) : ∃ z : ℕ, a*z ≡ 1 [MOD m] := by
  obtain ⟨x,hx,k⟩ := Nat.chineseRemainder c 0 1
  obtain ⟨z,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hx
  exact ⟨z,k⟩

/-- Choose the two even lifts of complementary modular inverses. -/
theorem lift_pair_parameters {b : ℕ} (hr : 0<r) (er : r%2=0) (ca : a.Coprime (2*r)) (cb : b.Coprime (2*r))
    (bad : ¬(a*b ≡ 1 [MOD 2*r])) :
    ∃ s t : ℕ, s+2≤r ∧ t+2≤r ∧ s%2=0 ∧ t%2=0 ∧
      (1 + (1+s+t)*(a*b)) ≡ 0 [MOD 2*r] := by
  obtain ⟨z,hb⟩ := get_inverse (ca.mul_left cb)
  let q := z%(2*r)
  have lq : q<2*r := Nat.mod_lt _ (by omega)
  have hq : q*(a*b) ≡ 1 [MOD 2*r] := by
    rw [Nat.mul_comm q]
    exact ((Nat.mod_modEq z (2*r)).mul_left _).trans hb
  have ne : q≠1 := by
    intro eq
    rw [eq,one_mul] at hq
    exact bad hq
  have cq := Nat.coprime_of_mul_modEq_one _ hq
  have oq := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) cq))
  let s := r+1-q
  let t := 2*r-1-q-s
  have eq : q + (1+s+t)=2*r := by unfold t s;omega
  refine ⟨s,t,by unfold s;omega,by unfold t s;omega,by unfold s;omega,by unfold t s;omega,?_⟩
  apply (hq.symm.add_right _).trans
  rw [← Nat.add_mul,eq]
  exact (dvd_mul_right _ _).modEq_zero_nat

theorem lift_parameters (hr : 0<r) (er : r%2=0) (ca : a.Coprime (2*r))
    (bad : ¬(a*a ≡ 1 [MOD 2*r])) :
    ∃ s t : ℕ, s+2≤r ∧ t+2≤r ∧ s%2=0 ∧ t%2=0 ∧
      (1 + (1+s+t)*(a*a)) ≡ 0 [MOD 2*r] :=
  lift_pair_parameters hr er ca ca bad

/-- We may fix the first inverse e for the entire recursive construction. -/
theorem fixed_inverse {s : ℕ} (hr : 0<r) (ca : a.Coprime (2*r)) (hs : s+2≤r) (es : s%2=0)
    (er : r%2=0) :
    ∃ e : ℕ, 0<e ∧ e%2=0 ∧ a.Coprime (2*r*e) ∧ e+s*a ≡ r [MOD 2*r] := by
  let e := r+a*(2*r-s)
  have eq : e+s*a = r + 2*r*a := by
    unfold e
    rw [Nat.add_assoc,Nat.mul_comm s a,←Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_comm a]
  have ev : e%2=0 := by
    unfold e
    rw [Nat.add_mod,Nat.mul_mod,show (2*r-s)%2=0 by omega,er]
    simp
  have h : e ≡ r [MOD a] := Nat.modEq_add_modulus_mul_iff.mp Nat.ModEq.rfl
  have gc : r.Coprime a := (Nat.Coprime.of_dvd_right (dvd_mul_left r 2) ca).symm
  have ce : e.Coprime a := h.gcd_eq.trans gc.gcd_eq_one
  exact ⟨e,by unfold e;omega,ev,ca.mul_right ce.symm,by rw [eq];exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
#print axioms unit_obstruction
#print axioms lift_parameters
#print axioms fixed_inverse
end PairWindow
