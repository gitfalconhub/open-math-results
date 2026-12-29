import FlowRead
namespace BCert.Row12.Neighbors
open Falling
variable {L : Set Pos} {n k r s t c N : ℕ}

/-- A complete finite list of divisibilities on the primitive upper index. -/
structure Align (n N : ℕ) : Prop where
  big : 3*N+100<n
  divides (j : ℕ) : 0<j → j≤3*N+6 → 2*j ∣ n+1

theorem Align.six (a : Align n N) : n%6=5 := by
  have h : 6 ∣ n+1 := a.divides 3 (by decide) (by omega)
  omega

theorem unit_pred (h : r ∣ k+1) : r.Coprime k :=
  Nat.Coprime.of_dvd_left h (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))

theorem Align.lowerMark (a : Align n N) (hr : 2≤r) (fit : r≤N) : Lower n r := by
  have big := a.big
  have d (j) (lo : 0<j) (hi : j≤N) : 2*j ∣ 2*n+1+1 := by
    rw [show 2*n+1+1=2*(n+1) by omega]
    exact dvd_mul_of_dvd_right (a.divides j lo (by omega)) _
  have h := d r (by omega) fit
  have u := unit_pred (dvd_trans (dvd_mul_left _ _) h)
  have w := unit_pred (dvd_trans (dvd_mul_left _ _) (d (r-1) (by omega) (by omega)))
  obtain ⟨m,hm⟩ := h
  have eq : 2*m*r=2*n+1+1 := by rw [hm];ring
  have lo := Nat.mul_le_mul_left (2*m) hr
  have pos : 0<2*m := by
    by_contra no
    rw [show 2*m=0 by omega,Nat.zero_mul] at eq
    omega
  refine ⟨⟨by omega,by omega,u,2*m,by omega,pos,by omega,?_⟩,w⟩
  rw [eq]
  change (2*n+1+1)%(2*n+1)=1%(2*n+1)
  rw [Nat.add_mod_left]

/-- If 3t=2n+c, the small even inverse is 3(n+1)/c. -/
theorem away (rel : 3*t=2*n+c) (small : c≥4) (big : 4<n)
    (div : 2*c ∣ n+1) (extra : 2*c+3 ∣ n+1) (fit : t<n) : Upper n t := by
  have extraUnit := unit_pred extra
  have e : 3*(2*t+1) ≡ 2*c+3 [MOD n] := by
    rw [show 3*(2*t+1)=n*4+(2*c+3) by omega]
    exact Nat.ModEq.modulus_mul_add
  have eu : (2*t+1).Coprime n :=
    Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (e.gcd_eq.trans extraUnit)
  obtain ⟨m,hm⟩ := div
  have pc : 2*m*c=n+1 := by rw [hm];ring
  have pos : 0 < 2*m := by
    by_contra no
    rw [show 2*m=0 by omega,Nat.zero_mul] at pc
    omega
  have short := Nat.mul_le_mul_left (2*m) small
  have det : 6*m*t ≡ 1 [MOD n] := by
    rw [show 6*m*t=2*m*(3*t) by ring,rel,Nat.mul_add,pc,
      show 2*m*(2*n)+(n+1)=n*(4*m+1)+1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have unit : (6*m*t).Coprime n := det.gcd_eq.trans (Nat.coprime_one_left _)
  exact ⟨⟨by omega,fit,Nat.Coprime.of_dvd_left (dvd_mul_left _ _) unit,
    6*m,by omega,by omega,by omega,det⟩,eu⟩

theorem Align.upperMark (a : Align n N) (hr : 6≤r) (even : r%2=0) (fit : r≤N) :
    Upper n ((2*n+1)/3+r/2) := by
  have big := a.big
  have six := a.six
  apply away (c:=3*(r/2)-1) (by omega) (by omega) (by omega)
  · exact a.divides _ (by omega) (by omega)
  · exact dvd_trans (dvd_mul_left _ _) (a.divides _ (by omega) (by omega))
  omega

#print axioms Align.lowerMark
#print axioms away
#print axioms Align.upperMark
end BCert.Row12.Neighbors
