import PinLCM

/-! A bounded wait for a row that agrees with the selected residue
and aligns all the test positions. -/
namespace BCert.Row12.Falling.Grid
variable {a b d n r k M R D m i : ℕ}


theorem bounded_crt (pos : 0<M) (bp : 0<b) (co : M.Coprime b) (a X : ℕ) :
    ∃ k, X<k ∧ k≤X+2*(M*b) ∧ k ≡ a [MOD M] ∧ b ∣ k+1 := by
  let z := Nat.chineseRemainder co a (b-1)
  have lo : z.val<M*b := Nat.chineseRemainder_lt_mul co a (b-1) pos.ne' bp.ne'
  let k := z.val+M*b*(X/(M*b)+1)
  have h : k ≡ z.val [MOD M*b] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have bound := Nat.mod_add_div X (M*b)
  have sm := Nat.mod_lt X (Nat.mul_pos pos bp)
  have v : k+1 ≡ b-1+1 [MOD b] := ((h.of_mul_left _).trans z.property.2).add_right _
  rw [Nat.sub_add_cancel bp] at v
  have w : b ∣ k+1 := Nat.modEq_zero_iff_dvd.mp
    (v.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  refine ⟨k,?_,?_,(h.of_mul_right _).trans z.property.1,w⟩ <;>
    unfold k <;> rw [Nat.mul_add,Nat.mul_one] <;> omega

theorem align_crt (odd : M%2=1) (dv : 15 ∣ M) (eq : a ≡ 14 [MOD 15])
    (n X : ℕ) :
    ∃ k, X<k ∧ k≤X+4*M*joint M n ∧ k%2=1 ∧ k ≡ a [MOD M] ∧
      30*joint M n ∣ k+1 := by
  have co := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).mul_left (unit M n)
  obtain ⟨k,l,h,e,d⟩ := bounded_crt (by omega) (by have := positive M n;omega) co.symm a X
  have t : 15 ∣ k+1 := by
    have w := ((e.of_dvd dv).trans eq).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (w.trans (by decide))
  have u := (Nat.Coprime.of_dvd_left dv co.symm).mul_dvd_of_dvd_of_dvd t d
  have p := dvd_trans (dvd_mul_right 2 _) d
  rw [show 15*(2*joint M n)=30*joint M n by ring] at u
  rw [show 2*(M*(2*joint M n))=4*M*joint M n by ring] at h
  exact ⟨k,l,h,by omega,e,u⟩

#print axioms bounded_crt
#print axioms align_crt

end BCert.Row12.Falling.Grid
