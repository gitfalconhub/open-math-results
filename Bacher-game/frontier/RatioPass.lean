import RatioUnits

/- Pair tests for the two blocks in the construction. -/
namespace PairWindow
variable {L : Set Pos} {k r a s t u v e : ℕ}

private theorem prim_of_cop (c : u.Coprime v) : primitive u v := by
  intro d du dv
  have g := Nat.dvd_gcd du dv
  rw [c.gcd_eq_one] at g
  exact Nat.eq_one_of_dvd_one g

theorem scaled_pair (law : IsPSet L) (hk : 0<k) (hr : 0<r) :
    pair k (r*k) ∈ L ↔ r%2=0 := by
  obtain ⟨x,y,hx,_,D,W⟩ := certificate law k hk 1 r (by decide) hr
    (prim_of_cop (Nat.coprime_one_left _))
  have ex : x=1 := by
    by_contra z
    simp [show x=0 by omega] at D
  simpa [flag,ex,Nat.mul_comm k r] using W

theorem pass (law : IsPSet L) (hk : 0<k) (hu : 1<u) (ou : u%2=1) (hv : 0<v)
    (he : e<u) (A : e*v ≡ 1 [MOD u]) (H : if v%2=0 then e%2=1 else e%2=0) :
    pair (k*u) (k*v) ∈ L := by
  have g : u.Coprime v := (Nat.coprime_of_mul_modEq_one e
    (show v*e ≡ 1 [MOD u] by rw [Nat.mul_comm v]; exact A)).symm
  obtain ⟨x,y,hx,_,D,W⟩ := certificate law k hk u v (by omega) hv (prim_of_cop g)
  have h : x*v ≡ 1 [MOD u] := by
    rw [D, Nat.mul_comm y u]
    exact Nat.ModEq.modulus_mul_add
  have hx' := Nat.ModEq.cancel_right_of_coprime g.gcd_eq_one (h.trans A.symm)
  have lt : x<u := by
    by_contra z
    have hu0 : x*v ≡ 0 [MOD u] := by
      rw [show x=u by omega]
      exact (dvd_mul_right _ _).modEq_zero_nat
    have := (hu0.symm.trans h).eq_of_lt_of_lt (by omega) hu
    omega
  exact W.mpr (by simpa [flag,ou,hx'.eq_of_lt_of_lt lt he] using H)

theorem cross_scaled (law : IsPSet L) (hk : 0<k) (hu : 1<u) (ou : u%2=1) (hv : 0<v)
    (hr : 0<r) (er : r%2=0) (he : e<u) (A : e*v ≡ 1 [MOD u])
    (hs : s+2≤r) (R : e+s*u ≡ r [MOD 2*r]) : pair (k*u) (k*(r*v)) ∈ L := by
  obtain ⟨m,h⟩ := (Nat.modEq_iff_exists_eq_add (R.symm.le_of_lt_add (by omega))).mp R.symm
  have hm : r*(1+2*m)=e+s*u := by rw [h]; ring
  have lo : 1+2*m<u := by
    have H := Nat.mul_le_mul_right u (show s+1 ≤ r by omega)
    rw [Nat.add_mul,one_mul] at H
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [hm]
    omega
  have B : (1+2*m)*(r*v) ≡ 1 [MOD u] := by
    rw [← Nat.mul_assoc,Nat.mul_comm _ r,hm,Nat.mul_comm s u]
    exact ((show e+u*s ≡ e [MOD u] from
      Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).mul_right v).trans A
  exact pass law hk hu ou (Nat.mul_pos hr hv) lo B
    (by rw [if_pos (by rw [Nat.mul_mod,er];simp)];omega)

theorem cross_pass (law : IsPSet L) (hu : 1<u) (ou : u%2=1) (hv : 0<v)
    (hr : 0<r) (er : r%2=0) (he : e<u) (A : e*v ≡ 1 [MOD u])
    (hs : s+2≤r) (R : e+s*u ≡ r [MOD 2*r]) : pair u (r*v) ∈ L := by
  simpa using cross_scaled law (by decide : 0<1) hu ou hv hr er he A hs R

private theorem times_odd (r : ℕ) (ou : u%2=1) : r*u ≡ r [MOD 2*r] := by
  rw [Nat.mul_comm 2 r]
  simpa using (show u ≡ 1 [MOD 2] from ou).mul_left' r

/-- The modular lifts and e*v ≡ 1 mod u suffice for all four cross pairs. -/
theorem cross_lifts (law : IsPSet L) (hr : 0<r) (er : r%2=0) (cu : u.Coprime (2*r)) (cv : v.Coprime (2*r))
    (hs : s+2≤r) (ht : t+2≤r) (C : 1+(1+s+t)*(u*v) ≡ 0 [MOD 2*r])
    (pe : 0<e) (ee : e%2=0) (R : e+s*u ≡ r [MOD 2*r])
    (hu : e<u) (hv : e<v)
    (A : e*v ≡ 1 [MOD u]) :
    pair u v ∈ L ∧ pair (r*u) (r*v) ∈ L ∧ pair u (r*v) ∈ L ∧ pair v (r*u) ∈ L := by
  have ou := Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) cu))
  have ov := Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) cv))
  refine ⟨by simpa using pass law (by decide : 0<1) (by omega) ou (by omega) hu A (by simp [ov,ee]),
    pass law hr (by omega) ou (by omega) hu A (by simp [ov,ee]),
    cross_pass law (by omega) ou (by omega) hr er hu A hs R,?_⟩
  have pos := Nat.mul_le_mul_right v (show 1≤e by omega)
  rw [one_mul] at pos
  obtain ⟨b,H⟩ := (Nat.modEq_iff_exists_eq_add (show 1≤e*v by omega)).mp A.symm
  have bv : b<v := by
    have lt := Nat.mul_lt_mul_of_pos_right hu (show 0<v by omega)
    rw [H] at lt
    exact Nat.lt_of_mul_lt_mul_left (show u*b<u*v by omega)
  have bp : 0<b := by
    by_contra z
    rw [show b=0 by omega,mul_zero] at H
    omega
  let y := v-b
  have I : e*v+y*u=1+u*v := by
    rw [H,Nat.mul_comm y u,Nat.add_assoc,←Nat.mul_add,show b+y=v by unfold y;omega]
  have B : y*u ≡ 1 [MOD v] := by
    have h := congrArg (·%v) I
    rw [Nat.mul_comm e v,Nat.mul_comm u v,Nat.mul_add_mod_self_left,Nat.add_mul_mod_self_left] at h
    exact h
  have sum : (e+s*u)*v + (y+t*v)*u ≡ 0 [MOD 2*r] := by
    have eq : (e+s*u)*v + (y+t*v)*u = 1+(1+s+t)*(u*v) := by
      calc
        _ = (e*v+y*u)+(s+t)*(u*v) := by ring
        _ = _ := by rw [I]; ring
    rw [eq]
    exact C
  have zero : r+r ≡ 0 [MOD 2*r] := by
    rw [← two_mul]; exact (dvd_refl _).modEq_zero_nat
  have other := (((R.mul_right v).trans (times_odd r ov)).add (times_odd r ou)).trans zero
  have Y : y+t*v ≡ r [MOD 2*r] :=
    Nat.ModEq.cancel_right_of_coprime cu.symm.gcd_eq_one
      (Nat.ModEq.add_left_cancel' _ (sum.trans other.symm))
  exact cross_pass law (by omega) ov (by omega) hr er (by unfold y;omega) B ht Y

theorem cross_block (law : IsPSet L) (hr : 0<r) (er : r%2=0) (ca : a.Coprime (2*r))
    (hs : s+2≤r) (ht : t+2≤r) (C : 1+(1+s+t)*(a*a) ≡ 0 [MOD 2*r])
    (pe : 0<e) (ee : e%2=0) (E : e+s*a ≡ r [MOD 2*r])
    (hu : e<u) (hv : e<v) (U : u ≡ a [MOD 2*r]) (V : v ≡ a [MOD 2*r])
    (A : e*v ≡ 1 [MOD u]) :
    pair u v ∈ L ∧ pair (r*u) (r*v) ∈ L ∧ pair u (r*v) ∈ L ∧ pair v (r*u) ∈ L := by
  have cu : u.Coprime (2*r) := U.gcd_eq.trans ca.gcd_eq_one
  have cv : v.Coprime (2*r) := V.gcd_eq.trans ca.gcd_eq_one
  exact cross_lifts law hr er cu cv hs ht (((U.mul V).mul_left _).add_left _ |>.trans C)
    pe ee (((U.mul_left s).add_left e).trans E) hu hv A

#print axioms scaled_pair
#print axioms cross_block
end PairWindow
