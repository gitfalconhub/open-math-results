import BoxBound
import BoxOrder

/-!
In a short interval of residues modulo certain prime powers,
an even canonical inverse occurs on each parity of input.
-/
namespace BCert.Box
variable {p j d r a e k : ℕ}

theorem start (hp : 2 < p) (a : ℕ) (par : e < 2) :
    ∃ r, a≤r ∧ r≤a+3 ∧ r%2=e ∧ ¬p ∣ r := by
  obtain ⟨b,lb,ub,eq⟩ : ∃ b, a≤b ∧ b≤a+1 ∧ b%2=e := by
    by_cases h : a%2=e
    · exact ⟨a,by omega,by omega,h⟩
    exact ⟨a+1,by omega,by omega,by omega⟩
  by_cases h : p ∣ b
  · refine ⟨b+2,by omega,by omega,by omega,?_⟩
    rw [Nat.dvd_add_right h]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  exact ⟨b,lb,by omega,eq,h⟩

theorem within (hp : 2*d+4<p) (r3 : r≤a+3) {t : ℕ} (ht : t≤d*p) (j : ℕ) :
    r + 2*p^j*t < a+p^(j+2) := by
  have h₁ := Nat.mul_le_mul_right p (show 2*d+4≤p by omega)
  have h₂ := Nat.mul_le_mul_left (p^j) h₁
  have h₃ := Nat.mul_le_mul_left (2*p^j) ht
  have h₄ : 1 ≤ p^j*p := Nat.mul_pos (Nat.pow_pos (by omega : 0<p)) (by omega)
  rw [pow_add]
  ring_nf at h₂ h₃ h₄ ⊢
  omega

theorem invert (hp : p.Prime) (big : 2<p) (hr : ¬p∣r) {n : ℕ} (hn : 0<n)
    (half : 2*((↑(2*r : ℕ) : ZMod (p^n))⁻¹).val < p^n) :
    r.Coprime (p^n) ∧ ∃ b, b%2=0 ∧ 0<b ∧ b<p^n ∧ b*r ≡ 1 [MOD p^n] := by
  have nz : NeZero (p^n) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have uc : (2*r).Coprime (p^n) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd,hp.dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) big,hr⟩
  let b := 2*((↑(2*r : ℕ) : ZMod (p^n))⁻¹).val
  have eq : b*r ≡ 1 [MOD p^n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have m := ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr uc)
    unfold b
    rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one,
      mul_comm (↑(2:ℕ) : ZMod (p^n)),mul_assoc,← Nat.cast_mul]
    exact m
  have pos : 0<b := by
    by_contra h
    rw [show b=0 by omega,Nat.zero_mul] at eq
    have pk : 1<p^n := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow hn.ne' p)
    change 0%(p^n)=1%(p^n) at eq
    rw [Nat.zero_mod,Nat.mod_eq_of_lt pk] at eq
    omega
  exact ⟨(hp.coprime_iff_not_dvd.mpr hr).symm.pow_right n,b,
    by unfold b;omega,pos,half,eq⟩

theorem every (hp : p.Prime) (odd : p%2=1) (hj : 0<j) (hd : 0<d)
    (big : 2*d+4<p) (size : barrier d 4 < p) (a : ℕ) (par : e<2) :
    let k := p^(j*d+1)
    ∃ r, a≤r ∧ r<a+p^(j+2) ∧ r%2=e ∧ r.Coprime k ∧
      ∃ b, b%2=0 ∧ 0<b ∧ b<k ∧ b*r ≡ 1 [MOD k] := by
  have gt : 2<p := by omega
  obtain ⟨c,lo,hi,ce,nd⟩ := start gt a par
  let k := p^(j*d+1)
  let _ : NeZero k := ⟨(Nat.pow_pos hp.pos).ne'⟩
  obtain ⟨z,nz,kill,grade⟩ := top hp odd hj hd nd
  have units : Units k p := fun x y => unitStep hp x y
  obtain ⟨t,ht,half⟩ := hitHalf units gt hd (by omega) grade nz kill size
  have d₁ : p ∣ 2*p^j*t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p hj.ne') 2) t
  have u := mt (Nat.dvd_add_iff_left d₁).mpr nd
  refine ⟨c+2*p^j*t,by omega,within big hi ht j,?_,invert hp gt u (by omega) half⟩
  rw [mul_assoc]
  omega

#print axioms invert
#print axioms every
end BCert.Box
