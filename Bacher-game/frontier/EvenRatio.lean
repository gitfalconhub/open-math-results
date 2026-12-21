import Doubles
import Mathlib.Data.Nat.ModEq
namespace PairWindow
variable {L : Set Pos} {k r u v : ℕ}

private theorem cop_prim (g : Nat.Coprime u v) : primitive u v := by
  intro n hn hm
  have H := Nat.dvd_gcd hn hm
  rw [g.gcd_eq_one] at H
  exact Nat.eq_one_of_dvd_one H

private theorem lift_even (law : IsPSet L) (hk : 0<k)
    (hr : 0<r) (er : r%2=0) (ou : u%2=1) (ov : v%2=1)
    (g : u.Coprime v) (gc : u.Coprime r)
    (p : pair (k*u) (k*v) ∈ L) (q : pair (k*u) (k*(r*v)) ∈ L) :
    ∃ x c s : ℕ, 0<x ∧ x<u ∧ x*v ≡ 1 [MOD u] ∧
      c%2=1 ∧ r*c=x+u*s ∧ s+2≤r := by
  obtain ⟨x,y,hx,_,A,f⟩ := certificate law k hk u v (by omega) (by omega) (cop_prim g)
  obtain ⟨c,d,hc,_,C,j⟩ := certificate law k hk u (r*v) (by omega)
    (Nat.mul_pos hr (by omega)) (cop_prim (gc.mul_right g))
  have e : x%2=0 := by simpa [flag,ou,ov] using f.mp p
  have o : c%2=1 := by simpa [flag,ou,show (r*v)%2=0 by rw [Nat.mul_mod,er];simp] using j.mp q
  have pos : 0<x := by
    by_contra z
    simp [show x=0 by omega] at A
  have a : x*v ≡ 1 [MOD u] := by
    rw [A, Nat.mul_comm y u]
    exact Nat.ModEq.modulus_mul_add
  have b : r*c*v ≡ 1 [MOD u] := by
    rw [Nat.mul_comm r c, Nat.mul_assoc, C, Nat.mul_comm d u]
    exact Nat.ModEq.modulus_mul_add
  have h := Nat.ModEq.cancel_right_of_coprime g.gcd_eq_one (a.trans b.symm)
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_exists_eq_add (h.le_of_lt_add (by omega))).mp h
  have hlt : s < r := by
    have l := Nat.mul_le_mul_left r hc
    rw [hs,Nat.mul_comm r u] at l
    exact Nat.lt_of_mul_lt_mul_left (show u*s<u*r by omega)
  have es := congrArg (·%2) hs
  rw [Nat.mul_mod, Nat.add_mod x, Nat.mul_mod u, er, ou, e] at es
  simp at es
  exact ⟨x,c,s,pos,by omega,a,o,hs,by omega⟩

private theorem inverse_sum {x y : ℕ} (g : u.Coprime v)
    (hx : 0<x) (ltx : x<u) (a : x*v ≡ 1 [MOD u])
    (hy : 0<y) (lty : y<v) (b : y*u ≡ 1 [MOD v]) :
    x*v+y*u=1+u*v := by
  have h : x*v+y*u ≡ 1 [MOD u*v] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul g).mp
    constructor
    · rw [Nat.add_comm, Nat.mul_comm y u]
      exact Nat.ModEq.modulus_mul_add.trans a
    · rw [Nat.mul_comm x v]
      exact Nat.ModEq.modulus_mul_add.trans b
  have xp := Nat.mul_pos hx (show 0<v by omega)
  have yp := Nat.mul_pos hy (show 0<u by omega)
  have lo := h.symm.add_le_of_lt (by omega)
  have a' := Nat.mul_lt_mul_of_pos_right ltx (show 0<v by omega)
  have b' := Nat.mul_lt_mul_of_pos_right lty (show 0<u by omega)
  rw [Nat.mul_comm v u] at b'
  have h' : x*v+y*u ≡ 1+u*v [MOD u*v] := h.trans (Nat.add_modEq_right.symm)
  exact Nat.le_antisymm (h'.le_of_lt_add (by omega)) lo

theorem even_ratio_test (law : IsPSet L) (hk : 0<k)
    (hr : 0<r) (er : r%2=0) (ou : u%2=1) (ov : v%2=1)
    (g : u.Coprime v) (p : pair (k*u) (k*v) ∈ L)
    (q : pair (k*u) (k*(r*v)) ∈ L) (z : pair (k*v) (k*(r*u)) ∈ L) :
    ¬ (u*v ≡ 1 [MOD 2*r]) := by
  intro bad
  have hu := Nat.Coprime.of_dvd_right (dvd_mul_left r 2) (Nat.coprime_of_mul_modEq_one v bad)
  have hv := Nat.Coprime.of_dvd_right (dvd_mul_left r 2)
    (Nat.coprime_of_mul_modEq_one u (show v*u ≡ 1 [MOD 2*r] by rw [Nat.mul_comm v u]; exact bad))
  obtain ⟨x,c,s,xp,xl,A,oc,E,hs⟩ := lift_even law hk hr er ou ov g hu p q
  obtain ⟨y,d,t,yp,yl,B,od,F,ht⟩ := lift_even law hk hr er ov ou g.symm hv
    (by rw [swap]; exact p) z
  have I := inverse_sum g xp xl A yp yl B
  have sum : r*(c*v+d*u) = 1 + (1+s+t)*(u*v) := by
    calc
      _ = r*c*v+r*d*u := by ring
      _ = (x+u*s)*v+(y+v*t)*u := by rw [E,F]
      _ = (x*v+y*u)+(s+t)*(u*v) := by ring
      _ = _ := by rw [I];ring
  have ev : 2 ∣ c*v+d*u := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mul_mod d, oc, od, ou, ov]
  have zero : 1 + (1+s+t)*(u*v) ≡ 0 [MOD 2*r] := by
    rw [←sum, Nat.mul_comm 2 r]
    exact (mul_dvd_mul_left r ev).modEq_zero_nat
  have nonzero : 1 + (1+s+t)*1 ≡ 0 [MOD 2*r] :=
    ((bad.mul_left (1+s+t)).add_left 1).symm.trans zero
  have := Nat.mod_eq_of_modEq nonzero (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega
#print axioms even_ratio_test
end PairWindow
