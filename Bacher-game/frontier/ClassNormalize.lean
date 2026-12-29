import ClassError

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Read one period of the normalized progression. Dividing by b
makes the step even and coprime to m. Every wrong marked bit costs
a distinct successful residue. -/
variable {L : Set Pos} {l : Label} {E d a x b q m u : ℕ}

theorem lift_offer (law : IsPSet L) (hk : 5≤b*m) (odd : m%2=1)
    (row : l.row x=b*m) (step : l.slope*d=b*q) (start : l.row a=b*u)
    (ev : q%2=0) (o : u%2=1) (j : ℕ)
    (w : error L b m ((u+q*j)%m)) : offered L l d a x j := by
  obtain ⟨z,pz,eq,h⟩ := odd_lift law hk odd w
  refine ⟨b*z,?_,by rwa [row]⟩
  have a1 : u+q*j ≡ z [MOD m] := by
    change z%m=((u+q*j)%m)%m at eq
    rw [Nat.mod_mod] at eq
    exact eq.symm
  have a2 : u+q*j ≡ z [MOD 2] := by
    change (u+q*j)%2=z%2
    rw [Nat.add_mod,Nat.mul_mod,ev,o,pz,Nat.zero_mul,Nat.zero_mod,Nat.add_zero]
  have cp : Nat.Coprime 2 m := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).symm
  have v := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨a2,a1⟩
  have y : l.row (a+d*j)=b*(u+q*j) := by
    rw [show l.row (a+d*j)=l.row a+(l.slope*d)*j by unfold Label.row;ring,
        step,start]
    ring
  rw [y,row,show 2*(b*m)=b*(2*m) by ring]
  exact Nat.ModEq.mul_left' b v

theorem normalized (law : IsPSet L) (hx : (cellAt d a).has x)
    (seen : clear L l d a x E) (hk : 5≤b*m)
    (row : l.row x=b*m) (step : l.slope*d=b*q)
    (ev : q%2=0) (unit : m.Coprime q) :
    E*number (error L b m) m < m := by
  obtain ⟨i,h⟩ := hx
  have off : l.row a+(l.slope*d)*i=l.row x := by
    rw [h]; simp only [cellAt,Label.row]; ring
  rw [step,row] at off
  have pb : 0<b := Nat.pos_of_mul_pos_right (show 0<b*m by omega)
  have pm : 0 < m := Nat.pos_of_mul_pos_left (show 0<b*m by omega)
  obtain ⟨u,st⟩ : b ∣ l.row a := by
    have z : b ∣ l.row a+b*q*i := by rw [off];exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp z
  have cp := Nat.Coprime.of_dvd_right (Nat.dvd_of_mod_eq_zero ev) unit
  have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
  have ou : u+q*i=m := by
    rw [st,Nat.mul_assoc,←Nat.mul_add] at off
    exact Nat.eq_of_mul_eq_mul_left pb off
  have o : u%2=1 := by
    have z := congrArg (fun y => y%2) ou
    change (u+q*i)%2=m%2 at z
    rw [Nat.add_mod,Nat.mul_mod,ev,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,odd] at z
    exact z
  have hmul : 2*l.row x ∣ l.slope*d*m := by
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero ev
    rw [step,row,hv]
    exact ⟨v,by ring⟩
  rw [←cycle pm unit u (error L b m)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left E
    (number_mono fun j _ w => lift_offer law hk odd row step st ev o j w))
    (seen m pm hmul)

#print axioms lift_offer
#print axioms normalized
end
end BCert.Cylinder
