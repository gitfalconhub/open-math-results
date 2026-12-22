import LiftClass

namespace PairWindow.Fibers
variable {L : Set Pos} {q s t r k w : ℕ} {Z : Prop}

theorem Thin.odd (small : Thin q) : q%2=1 := by
  rcases small.2 with p|e
  · exact Nat.odd_iff.mp (p.odd_of_ne_two (by have := small.1;omega))
  omega

private theorem mixed (law : IsPSet L) (hk : 0<k) (small : Thin q) (ps : 0<s)
    (cop : t.Coprime (2*s))
    (same : ∀ y > 0, y ≡ t [MOD 2*s] → (pair (k*(s*q)) (k*y) ∈ L ↔ Z)) : False := by
  obtain ⟨u,pu,eu,su⟩ := force law hk small ps cop (by decide : 0<2)
  obtain ⟨v,pv,ev,sv⟩ := force law hk small ps cop (by decide : 1<2)
  have eq := su.symm.trans ((same u pu eu).trans ((same v pv ev).symm.trans sv))
  omega

theorem normalized (law : IsPSet L) (hk : 0<k) (small : Thin q) (ps : 0<s)
    (cop : t.Coprime s)
    (same : ∀ y > 0, y ≡ t [MOD 2*s] → (pair (k*(s*q)) (k*y) ∈ L ↔ Z)) : False := by
  by_cases odd : t%2=1
  · exact mixed law hk small ps ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).mul_right cop) same
  have os : s%2=1 := by
    by_contra h
    have dv := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : t%2=0))
      (Nat.dvd_of_mod_eq_zero (by omega : s%2=0))
    rw [cop.gcd_eq_one] at dv
    omega
  have oq := small.odd
  have o : (t+s*q)%2=1 := by rw [Nat.add_mod,Nat.mul_mod,os,oq];omega
  have cp : (t+s*q).Coprime (2*s) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr o)).mul_right
      ((Nat.coprime_add_mul_left_left _ _ _).mpr cop)
  apply mixed (Z:=¬Z) law hk small ps cp
  intro y py ey
  have eq : y+s*q ≡ t [MOD 2*s] := by
    apply (ey.add_right (s*q)).trans
    change (t+s*q+s*q)%(2*s)=t%(2*s)
    rw [show t+s*q+s*q=t+2*s*q by ring,Nat.add_mul_mod_self_left]
  have eqv := same (y+s*q) (by omega) eq
  have pq := Nat.mul_pos ps (by have := small.1;omega : 0<q)
  rw [Nat.mul_add,swap,subtract law _ _ (Nat.mul_pos hk py) (Nat.mul_pos hk pq),swap] at eqv
  exact (not_not.symm.trans (not_congr eqv))

theorem vary (law : IsPSet L) (small : Thin q) (pw : 0<w)
    (same : ∀ y > 0, y ≡ r [MOD 2*w] → (pair (w*q) y ∈ L ↔ Z)) : False := by
  let k := Nat.gcd r w
  have pk : 0<k := Nat.gcd_pos_of_pos_right r pw
  have ew : k*(w/k)=w := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have er : k*(r/k)=r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ps : 0<w/k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at ew
    omega
  apply normalized (Z:=Z) law pk small ps (Nat.coprime_div_gcd_div_gcd pk)
  intro y py ey
  have e := ey.mul_left' k
  rw [er,Nat.mul_left_comm k 2,ew] at e
  rw [←Nat.mul_assoc,ew]
  exact same _ (Nat.mul_pos pk py) e

/-- A positive odd number not dividing 3 has either a prime divisor
    at least five, or a factor of nine. -/
theorem factor (hq : q%2=1) (fail : ¬q ∣ 3) : ∃ d, Thin d ∧ d ∣ q := by
  have first (p : ℕ) (hp : p.Prime) (d : p ∣ q) : p=3 ∨ 5≤p := by
    have ne : p≠2 := fun e => by subst p;have := Nat.mod_eq_zero_of_dvd d;omega
    have := Nat.odd_iff.mp (hp.odd_of_ne_two ne)
    have := hp.two_le
    omega
  obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd (show q≠1 by intro h;rw [h] at fail;exact fail (one_dvd _))
  rcases first p prime dv with rfl|big
  · obtain ⟨u,hu⟩ := dv
    obtain ⟨z,pr,d⟩ := Nat.exists_prime_and_dvd (show u≠1 by intro h;rw [h] at hu;exact fail (by rw [hu]))
    have dq := dvd_trans d (show u ∣ q by rw [hu];exact dvd_mul_left _ _)
    rcases first z pr dq with rfl|large
    · exact ⟨9,⟨by decide,.inr rfl⟩,by rw [hu];exact Nat.mul_dvd_mul_left 3 d⟩
    exact ⟨z,⟨large,.inl pr⟩,dq⟩
  exact ⟨p,⟨big,.inl prime⟩,dv⟩

#print axioms normalized
#print axioms vary
#print axioms factor
end PairWindow.Fibers
