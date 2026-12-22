import LiftSeeds

/- What the order-three exception requires. If three still divides
   the reduced step after normalization, the two outer lifts are both
   units. The pair outcome therefore cannot be constant. -/
namespace PairWindow.Fibers
variable {L : Set Pos} {s t k j : ℕ} {Z : Prop}

private theorem pick {r : ℕ} (dv : 3 ∣ s) (pr : 0<r) (lo : r<2*s)
    (unit : r.Coprime (2*s)) (hj : j<2) :
    ∃ e, 0 < e ∧ e < s*3 ∧ e+j*(s*3) ≡ r [MOD 2*s] ∧
      (e+j*(s*3)).Coprime (2*(s*3)) := by
  let z := r+2*s*(2*j)
  have c : z.Coprime (2*s) := (Nat.coprime_add_mul_left_left _ _ _).mpr unit
  have c3 : z.Coprime 3 := c.of_dvd_right (dvd_mul_of_dvd_right dv _)
  have eq : z ≡ r [MOD 2*s] := by
    change (r+2*s*(2*j))%(2*s)=r%(2*s)
    rw [Nat.add_mul_mod_self_left]
  have bound : j*(s*3)<z ∧ z<j*(s*3)+s*3 := by
    rcases (show j=0 ∨ j=1 by omega) with h|h <;> simp [z,h] <;> omega
  refine ⟨z-j*(s*3),by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel bound.1.le,←Nat.mul_assoc 2 s 3]
  exact ⟨eq,c.mul_right c3⟩

private theorem third_force (law : IsPSet L) (hk : 0<k) (dv3 : 3 ∣ s) (ps : 0<s)
    (cop : t.Coprime (2*s)) (hj : j<2) :
    ∃ y > 0, y ≡ t [MOD 2*s] ∧ (pair (k*(s*3)) (k*y) ∈ L ↔ (s*3)%2=j) := by
  obtain ⟨z,inv⟩ := get_inverse cop
  let r := z%(2*s)
  have rel : t*r ≡ 1 [MOD 2*s] := ((Nat.mod_modEq _ _).mul_left t).trans inv
  have c := Nat.coprime_of_mul_modEq_one t (show r*t ≡ 1 [MOD 2*s] by rw [Nat.mul_comm r t];exact rel)
  have pr : 0<r := by
    have := Nat.odd_iff.mp (Nat.coprime_two_right.mp (c.of_dvd_right (dvd_mul_right 2 s)))
    omega
  obtain ⟨e,pe,le,eq,cp⟩ := pick dv3 pr (Nat.mod_lt _ (by omega)) c hj
  obtain ⟨y,iy⟩ := get_inverse cp
  have py : 0<y := by
    have c' := Nat.coprime_of_mul_modEq_one _ (show y*(e+j*(s*3)) ≡ 1 [MOD 2*(s*3)] by
      rw [Nat.mul_comm y];exact iy)
    have := Nat.odd_iff.mp (Nat.coprime_two_right.mp (c'.of_dvd_right (dvd_mul_right 2 (s*3))))
    omega
  refine ⟨y,py,?_,sign law hk (by omega) py pe le hj iy⟩
  have dv : 2*s ∣ 2*(s*3) := by rw [←Nat.mul_assoc];exact dvd_mul_right _ _
  apply Nat.ModEq.cancel_left_of_coprime c.symm.gcd_eq_one
  rw [Nat.mul_comm r t]
  exact (eq.symm.mul_right y).trans ((iy.of_dvd dv).trans rel.symm)

private theorem mixed (law : IsPSet L) (hk : 0<k) (dv3 : 3 ∣ s) (ps : 0<s)
    (cop : t.Coprime (2*s))
    (same : ∀ y > 0, y ≡ t [MOD 2*s] → (pair (k*(s*3)) (k*y) ∈ L ↔ Z)) : False := by
  obtain ⟨u,pu,eu,su⟩ := third_force law hk dv3 ps cop (by decide : 0<2)
  obtain ⟨v,pv,ev,sv⟩ := third_force law hk dv3 ps cop (by decide : 1<2)
  have eq := su.symm.trans ((same u pu eu).trans ((same v pv ev).symm.trans sv))
  omega

theorem unit_mixed (law : IsPSet L) (hk : 0<k) (dv3 : 3 ∣ s) (ps : 0<s)
    (cop : t.Coprime s)
    (same : ∀ y > 0, y ≡ t [MOD 2*s] → (pair (k*(s*3)) (k*y) ∈ L ↔ Z)) : False := by
  by_cases odd : t%2=1
  · exact mixed law hk dv3 ps ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).mul_right cop) same
  have os : s%2=1 := by
    by_contra h
    have dv := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : t%2=0))
      (Nat.dvd_of_mod_eq_zero (by omega : s%2=0))
    rw [cop.gcd_eq_one] at dv
    omega
  have oq : 3%2=1 := by decide
  have o : (t+s*3)%2=1 := by rw [Nat.add_mod,Nat.mul_mod,os,oq];omega
  have cp : (t+s*3).Coprime (2*s) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr o)).mul_right
      ((Nat.coprime_add_mul_left_left _ _ _).mpr cop)
  apply mixed (Z:=¬Z) law hk dv3 ps cp
  intro y py ey
  have eq : y+s*3 ≡ t [MOD 2*s] := by
    apply (ey.add_right (s*3)).trans
    change (t+s*3+s*3)%(2*s)=t%(2*s)
    rw [show t+s*3+s*3=t+2*s*3 by ring,Nat.add_mul_mod_self_left]
  have eqv := same (y+s*3) (by omega) eq
  have pq := Nat.mul_pos ps (by decide : 0<3)
  rw [Nat.mul_add,swap,subtract law _ _ (Nat.mul_pos hk py) (Nat.mul_pos hk pq),swap] at eqv
  exact (not_not.symm.trans (not_congr eqv))

#print axioms unit_mixed
end PairWindow.Fibers
