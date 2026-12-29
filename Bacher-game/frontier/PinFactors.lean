import PinCRT

/-! The four consecutive test sites, stripped of one factor 3
or 5 where needed, are units modulo the progression modulus. -/
namespace BCert.Row12.Falling.Grid
variable {a b d n r k M R D m i : ℕ}


theorem carries (x c v : ℕ) (base : v.Coprime M)
    (res : x ≡ v [MOD M]) (px : 0<x) (sm : x≤n) (hc : c ∣ 15)
    (al : 30*joint M n ∣ k+1) : 2*(c*x) ∣ k+1 := by
  have co : x.Coprime M := res.gcd_eq.trans base
  have z := Nat.mul_dvd_mul hc (eligible px sm co)
  have q := Nat.mul_dvd_mul_left 2 z
  rw [←Nat.mul_assoc 2 15] at q
  exact dvd_trans q al

theorem four_sites (odd : M%2=1) (lo : 2≤r) (ev : r%2=0)
    (res : r/2+1 ≡ 2 [MOD 15*M]) (fit : r+3≤n)
    (al : 30*joint M n ∣ k+1) (i : ℕ) (hi : i<4) : 2*(r+i) ∣ k+1 := by
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2≤r/2+1)).mp res.symm
  have eq : r=2+30*(M*q) := by rw [Nat.mul_assoc] at hq;omega
  have add (v x : ℕ) : v+M*x ≡ v [MOD M] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have z := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
  interval_cases i
  · rw [show r+0=1*(2+M*(30*q)) by rw [eq];ring]
    apply carries _ _ 2 z (add _ _) _ _ (by decide) al <;>
      rw [show M*(30*q)=30*(M*q) by ring] <;> omega
  · rw [show r+1=3*(1+M*(10*q)) by rw [eq];ring]
    apply carries _ _ 1 (Nat.coprime_one_left M) (add _ _) _ _ (by decide) al <;>
      rw [show M*(10*q)=10*(M*q) by ring] <;> omega
  · rw [show r+2=1*(4+M*(30*q)) by rw [eq];ring]
    apply carries _ _ 4 (z.mul_left z) (add _ _) _ _ (by decide) al <;>
      rw [show M*(30*q)=30*(M*q) by ring] <;> omega
  · rw [show r+3=5*(1+M*(6*q)) by rw [eq];ring]
    apply carries _ _ 1 (Nat.coprime_one_left M) (add _ _) _ _ (by decide) al <;>
      rw [show M*(6*q)=6*(M*q) by ring] <;> omega

#print axioms carries
#print axioms four_sites

end BCert.Row12.Falling.Grid
