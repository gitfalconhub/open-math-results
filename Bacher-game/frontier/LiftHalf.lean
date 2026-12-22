import RatioPass
import Reflect

/- Ho2ru, Left to Solve mo-401753, note 2625942. Use the determinant
   rule for the sign. Later files reduce to a prime order or order nine. -/
namespace PairWindow.Fibers
variable {L : Set Pos} {a k x e j : ℕ}

theorem sign (law : IsPSet L) (hk : 0<k) (ha : 1<a) (px : 0<x)
    (he : 0<e) (le : e<a) (hj : j<2) (inv : (e+j*a)*x ≡ 1 [MOD 2*a]) :
    pair (k*a) (k*x) ∈ L ↔ a%2=j := by
  have cv := Nat.coprime_of_mul_modEq_one (e+j*a) (show x*(e+j*a) ≡ 1 [MOD 2*a] by
    rw [Nat.mul_comm x];exact inv)
  have ce := Nat.coprime_of_mul_modEq_one _ inv
  have ox := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (cv.of_dvd_right (dvd_mul_right 2 a)))
  have oe := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (ce.of_dvd_right (dvd_mul_right 2 a)))
  have cp := (cv.of_dvd_right (dvd_mul_left a 2)).symm
  have prim : primitive a x := by
    intro d da dx
    have := Nat.dvd_gcd da dx
    rw [cp.gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one this
  obtain ⟨c,d,lc,_,det,bit⟩ := certificate law k hk a x (by omega) px prim
  have eq : c ≡ e+j*a [MOD a] := by
    apply Nat.ModEq.cancel_right_of_coprime cp.gcd_eq_one
    apply Nat.ModEq.trans _ (inv.of_dvd (dvd_mul_left _ _)).symm
    rw [det,Nat.mul_comm d a]
    exact Nat.ModEq.modulus_mul_add
  have exactE : c=e := by
    change c%a = (e+j*a)%a at eq
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt le] at eq
    rcases lc.eq_or_lt with h|h
    · rw [h,Nat.mod_self] at eq
      omega
    rwa [Nat.mod_eq_of_lt h] at eq
  subst c
  have even : (d+j*x)%2=0 := by
    have rel : (d+j*x)*a ≡ 0 [MOD 2*a] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.zero_add,show (d+j*x)*a+1=(e+j*a)*x by
        rw [Nat.add_mul e,det];ring]
      exact inv
    have dv := Nat.modEq_zero_iff_dvd.mp rel
    exact Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul_iff_right (by omega : 0<a)).mp dv)
  rw [Nat.add_mod,Nat.mul_mod, ox] at even
  rw [Nat.add_mod,Nat.mul_mod] at oe
  rw [bit,flag]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    rcases (show a%2=0 ∨ a%2=1 by omega) with r|r <;>
    simp [r,ox] at oe even ⊢ <;> omega

#print axioms sign
end PairWindow.Fibers
