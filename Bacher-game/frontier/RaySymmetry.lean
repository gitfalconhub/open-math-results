import RayPeriod

namespace BCert.RayProjection
variable {L : Set Pos} {a b u p x : ℕ}

def Active (L : Set Pos) (a b : ℕ) := ∃ u, Window a b u ∧ Column L a b u

theorem no_half (law : IsPSet L) (h : Ray a b) (live : Active L a b)
    (cyc : Cycle L a b p) (k z : ℕ) (eq : p*k=a*(2*z+1)) : False := by
  obtain ⟨M,rule⟩ := cyc
  obtain ⟨u,w,c⟩ := live
  obtain ⟨x,big,hi,e,q,_⟩ := realize law h u M
  have ok : Hit L a b x := ⟨(same law h hi w.1 e).mpr c,q⟩
  have wrong := ((iterate rule big.le k).mpr ok).1.1
  have ha := h.ha
  rw [show x+p*k=x+a+2*a*z by rw [eq];ring,
    PairWindow.shift_pair law (by omega) (by omega),
    PairWindow.subtract law _ _ (by omega) (by omega)] at wrong
  exact wrong ok.1.1

private theorem binary {a p : ℕ} (ban : ∀ k z : ℕ, p*k=a*(2*z+1) → False)
    (j : ℕ) (d : 2^j ∣ a) : 2*2^j ∣ p := by
  induction j generalizing a p with
  | zero =>
    have e : p%2=0 := by
      by_contra h
      apply ban a (p/2)
      rw [Nat.mul_comm p,show 2*(p/2)+1=p by omega]
    simpa using Nat.dvd_of_mod_eq_zero e
  | succ j ih =>
    have ev : p%2=0 := by
      by_contra h
      apply ban a (p/2)
      rw [Nat.mul_comm p,show 2*(p/2)+1=p by omega]
    obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero ev
    rw [pow_succ'] at d ⊢
    obtain ⟨m,rfl⟩ := d
    have next : ∀ k z : ℕ, v*k=2^j*m*(2*z+1) → False := by
      intro k z eq
      apply ban k z
      rw [Nat.mul_assoc,eq]
      ring
    exact Nat.mul_dvd_mul_left 2 (ih next (dvd_mul_right _ _))

theorem divisor (law : IsPSet L) (h : Ray a b) (live : Active L a b)
    (cyc : Cycle L a b p) (j : ℕ) (d : 2^j ∣ a) : 2*2^j*b ∣ p := by
  have small := binary (no_half law h live cyc) j d
  obtain ⟨u,w,c⟩ := live
  have large := large_divides law h w c cyc
  have cp := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h.odd)
  exact (cp.mul_left (cp.pow_left j)).mul_dvd_of_dvd_of_dvd small large

theorem criterion (law : IsPSet L) (h : Ray a b) (live : Active L a b) :
    Cycle L a b p ↔ 2*b ∣ p ∧ Symmetry L a b p := by
  have ha := h.ha
  have lt := h.lt
  have high := h.large
  constructor
  · intro cyc
    have d : 2*b ∣ p := by simpa using divisor law h live cyc 0 (by simp)
    obtain ⟨M,rule⟩ := cyc
    refine ⟨d,?_⟩
    intro u w
    obtain ⟨x,big,hi,e,q,_⟩ := realize law h u M
    have ep : x+p ≡ x [MOD 2*b] := by simpa using d.modEq_zero_nat.add_left x
    have q' := (PairWindow.pair_same law (by omega) (by omega) (by omega) ep).mpr q
    have r := rule x big.le
    rw [Hit,Hit,and_iff_left q',and_iff_left q,
      same law h (by omega) (Nat.le_trans w.1 (Nat.le_add_right u p)) (e.add_right p),
      same law h hi w.1 e] at r
    exact r
  rintro ⟨d,perm⟩
  refine ⟨start a b,?_⟩
  intro x big
  obtain ⟨u,w,e⟩ := h.reduce x
  have ep : x+p ≡ x [MOD 2*b] := by simpa using d.modEq_zero_nat.add_left x
  exact and_congr (((same law h (Nat.le_trans w.1 (Nat.le_add_right u p))
      (by omega) (e.add_right p)).symm.trans (perm u w)).trans (same law h w.1 big e))
    (PairWindow.pair_same law (by omega) (by omega) (by omega) ep)

theorem full_step (law : IsPSet L) (h : Ray a b) (d : 2*a*b ∣ p) :
    Cycle L a b p := by
  obtain ⟨k,rfl⟩ := d
  have ha := h.ha
  have lt := h.lt
  have da : 2*a ∣ 2*a*b*k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have db : 2*b ∣ 2*a*b*k := by rw [Nat.mul_right_comm 2 a b]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨start a b,?_⟩
  intro x big
  have high := h.large
  exact and_congr (same law h (by omega) big (by simpa using da.modEq_zero_nat.add_left x))
    (PairWindow.pair_same law (by omega) (by omega) (by omega)
      (by simpa using db.modEq_zero_nat.add_left x))

theorem sharp (law : IsPSet L) (h : Ray a b) (live : Active L a b) {j : ℕ}
    (power : a=2^j) : Cycle L a b p ↔ 2*a*b ∣ p := by
  refine ⟨?_,full_step law h⟩
  intro cyc
  rw [power]
  exact divisor law h live cyc j (by rw [power])

#print axioms no_half
#print axioms divisor
#print axioms criterion
#print axioms full_step
#print axioms sharp
end BCert.RayProjection
