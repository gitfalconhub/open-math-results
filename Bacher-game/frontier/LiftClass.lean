import LiftHalf

namespace PairWindow.Fibers
variable {q s t r k j : ℕ} {L : Set Pos}

def Thin (q : ℕ) := 5 ≤ q ∧ (q.Prime ∨ q=9)

private theorem neighbors (small : Thin q) (unit : t.Coprime (2*s)) :
    t.Coprime q ∨ (t+2*s).Coprime q := by
  have each (p : ℕ) (hp : p.Prime) : t.Coprime p ∨ (t+2*s).Coprime p := by
    by_cases dv : p ∣ t
    · right
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro d
      have g := Nat.dvd_gcd dv ((Nat.dvd_add_right dv).mp d)
      rw [unit.gcd_eq_one] at g
      exact hp.not_dvd_one g
    exact .inl (hp.coprime_iff_not_dvd.mpr dv).symm
  rcases small.2 with h|h
  · exact each q h
  rw [h,show 9=3^2 by decide]
  exact (each 3 (by decide)).imp (fun a => a.pow_right 2) (fun a => a.pow_right 2)

private theorem select (small : Thin q) (pr : 0<r) (lo : r<2*s)
    (unit : r.Coprime (2*s)) (hj : j<2) :
    ∃ e, 0 < e ∧ e < s*q ∧ e + j*(s*q) ≡ r [MOD 2*s] ∧
      (e + j*(s*q)).Coprime (2*(s*q)) := by
  let i := if j=0 then 0 else q-2
  let z := r+2*s*i
  have sz := Nat.mul_le_mul_left s small.1
  have low : j*(s*q)<z ∧ z+2*s<j*(s*q)+s*q := by
    rcases (show j=0 ∨ j=1 by omega) with e|e
    · simp [z,i,e];omega
    have v : 2*s*(q-2)+4*s=2*(s*q) := by
      calc
        _ = 2*s*((q-2)+2) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by have := small.1;omega : 2≤q)];ring
    simp only [z,i,e,if_neg (by decide : ¬(1:ℕ)=0),one_mul]
    omega
  have uz : z.Coprime (2*s) := (Nat.coprime_add_mul_left_left _ _ _).mpr unit
  have ez : z ≡ r [MOD 2*s] := by
    change (r+2*s*i)%(2*s)=r%(2*s)
    rw [Nat.add_mul_mod_self_left]
  have good : ∃ y, j*(s*q)<y ∧ y<j*(s*q)+s*q ∧ y ≡ r [MOD 2*s] ∧
      y.Coprime (2*s) ∧ y.Coprime q := by
    rcases neighbors small uz with left|right
    · exact ⟨z,low.1,by omega,ez,uz,left⟩
    refine ⟨z+2*s,by omega,low.2,?_,?_,right⟩
    · change (z+2*s)%(2*s)=r%(2*s)
      rw [Nat.add_mod_right]
      exact ez
    simpa using (Nat.coprime_add_mul_left_left z (2*s) 1).mpr uz
  obtain ⟨y,l,h,e,c,d⟩ := good
  refine ⟨y-j*(s*q),by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel l.le,←Nat.mul_assoc 2 s q]
  exact ⟨e,c.mul_right d⟩

theorem force (law : IsPSet L) (hk : 0<k) (small : Thin q) (ps : 0<s)
    (cop : t.Coprime (2*s)) (hj : j<2) :
    ∃ y > 0, y ≡ t [MOD 2*s] ∧ (pair (k*(s*q)) (k*y) ∈ L ↔ (s*q)%2=j) := by
  obtain ⟨z,inv⟩ := get_inverse cop
  let r := z%(2*s)
  have rel : t*r ≡ 1 [MOD 2*s] := ((Nat.mod_modEq _ _).mul_left t).trans inv
  have c := Nat.coprime_of_mul_modEq_one t (show r*t ≡ 1 [MOD 2*s] by rw [Nat.mul_comm r t];exact rel)
  have pr : 0<r := by
    have := Nat.odd_iff.mp (Nat.coprime_two_right.mp (c.of_dvd_right (dvd_mul_right 2 s)))
    omega
  obtain ⟨e,pe,le,eq,cp⟩ := select small pr (Nat.mod_lt _ (by omega)) c hj
  obtain ⟨y,iy⟩ := get_inverse cp
  have py : 0<y := by
    have c' := Nat.coprime_of_mul_modEq_one _ (show y*(e+j*(s*q)) ≡ 1 [MOD 2*(s*q)] by
      rw [Nat.mul_comm y];exact iy)
    have := Nat.odd_iff.mp (Nat.coprime_two_right.mp (c'.of_dvd_right (dvd_mul_right 2 (s*q))))
    omega
  refine ⟨y,py,?_,sign law hk (by omega) py pe le hj iy⟩
  have dv : 2*s ∣ 2*(s*q) := by rw [←Nat.mul_assoc];exact dvd_mul_right _ _
  apply Nat.ModEq.cancel_left_of_coprime c.symm.gcd_eq_one
  rw [Nat.mul_comm r t]
  exact (eq.symm.mul_right y).trans ((iy.of_dvd dv).trans rel.symm)

#print axioms force
end PairWindow.Fibers
