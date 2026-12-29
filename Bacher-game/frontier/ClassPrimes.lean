import ClassRate

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Every center class gives a prime-power subsequence for each
individual label, after removing the fixed common divisor. -/

def stride (l : Label) (d a : ℕ) := Nat.gcd (l.row a) (l.slope*d)

theorem power_class {u q : ℕ} (unit : u.Coprime q) (hq : 0<q) (C : ℕ) :
    ∃ p, C<p ∧ Nat.Prime p ∧ ∀ t : ℕ, ∃ z,
        p^(q.totient*t*3+1)=u+q*z ∧ (p^(q.totient*t*3+1)).Coprime q := by
  obtain ⟨p,gt,hp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (C+u) hq.ne' unit
  have up : p.Coprime q := eq.gcd_eq.trans unit
  refine ⟨p,by omega,hp,?_⟩
  intro t
  have e := ((Nat.ModEq.pow_totient up).pow (t*3)).mul_right p
  rw [←pow_mul,one_pow,one_mul,←pow_succ,←Nat.mul_assoc q.totient t] at e
  have g := e.trans eq
  have z : u ≤ p^(q.totient*t*3+1) :=
    le_trans (by omega : u≤p) (Nat.le_self_pow (by omega) p)
  obtain ⟨j,h⟩ := (Nat.modEq_iff_exists_eq_add z).mp g.symm
  exact ⟨j,h,g.gcd_eq.trans unit⟩

theorem subsequence (l : Label) {d : ℕ} (hd : 0<d) (a : ℕ) :
    ∃ D : ℕ, 0<D ∧ ∀ C, ∃ p, C<p ∧ Nat.Prime p ∧ ∀ t : ℕ, ∃ x,
      (cellAt d a).has x ∧ l.row x = stride l d a * p^(D*t*3+1) ∧
      stride l d x = stride l d a := by
  let b := stride l d a
  let u := l.row a/b
  let q := l.slope*d/b
  have h := l.large a
  have hb : 0<b := Nat.gcd_pos_of_pos_left _ (by omega)
  have ini : l.row a = b*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have step : l.slope*d = b*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have unit : u.Coprime q := Nat.coprime_div_gcd_div_gcd hb
  have pd : 0<q := Nat.pos_of_mul_pos_left (step ▸ Nat.mul_pos l.rising hd : 0<b*q)
  refine ⟨q.totient,Nat.totient_pos.mpr pd,?_⟩
  intro C
  obtain ⟨p,g,hp,f⟩ := power_class unit pd C
  refine ⟨p,g,hp,?_⟩
  intro t
  obtain ⟨z,eq,cp⟩ := f t
  have a1 : l.row (a+d*z)=b*p^(q.totient*t*3+1) := by
    rw [show l.row (a+d*z)=l.row a+(l.slope*d)*z by unfold Label.row; ring,
      ini,step,eq]
    ring
  refine ⟨a+d*z,⟨z,rfl⟩,a1,?_⟩
  change Nat.gcd (l.row (a+d*z)) (l.slope*d) = b
  rw [a1,step,Nat.gcd_mul_left,show Nat.gcd _ q=1 from cp,Nat.mul_one]

#print axioms power_class
#print axioms subsequence
end
end BCert.Cylinder
