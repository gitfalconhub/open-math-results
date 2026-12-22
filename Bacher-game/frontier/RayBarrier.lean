import RayChoices

namespace BCert.RayProjection
open Single
open PairWindow (pair)
variable {L : Set Pos} {a b u p x : ℕ}

/-- Of the pair successes, only one possible residue violates the
    divisibility condition at an even pile. -/
theorem unsafe_iff (law : IsPSet L) (ha : 2 ≤ a) (even : a%2=0)
    (pos : 0 < x) (yes : pair x a ∈ L) :
    ¬Safe a x ↔ x ≡ a/2 [MOD 2*a] := by
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have pd : 0 < d := by omega
  rw [show 2*d/2=d by omega]
  have pdv : pair d (2*d) ∈ L :=
    (PairWindow.scaled_pair law pd (by decide : 0<2)).mpr rfl
  constructor
  · intro fail
    have dv : 2*d ∣ 2*x := by by_contra h; exact fail (fun q => (h q).elim)
    obtain ⟨k,eq⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp dv
    have e (j : ℕ) (r : k%4=j%4) : x ≡ d*j [MOD 2*(2*d)] := by
      rw [eq,show 2*(2*d)=d*4 by omega]
      exact Nat.ModEq.mul_left' d r
    have ev : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
    rcases ev with r|r|r|r
    · have z := e 0 r
      rw [Nat.mul_zero] at z
      exact (fail (fun _ => Nat.modEq_zero_iff_dvd.mp z)).elim
    · simpa using e 1 r
    · have y := (PairWindow.pair_same law (by omega) pos (by omega) (e 2 r)).mp yes
      rw [Nat.mul_comm d 2] at y
      exact (PairWindow.diag law _ (by omega) y).elim
    have y := (PairWindow.pair_same law (by omega) pos (by omega) (e 3 r)).mp yes
    rw [show d*3=d+2*d by omega,PairWindow.subtract law _ _ pd (by omega)] at y
    exact (y pdv).elim
  intro e ok
  have dv := ((e.mul_left 2).dvd_iff (dvd_mul_left _ _)).mpr (dvd_refl _)
  have bad := (e.dvd_iff (dvd_refl _)).mp (ok dv)
  have := Nat.le_of_dvd pd bad
  omega

theorem one_column (law : IsPSet L) (h : Ray a b) (g : Good (members [b,a]))
    (many : Unbounded [b,a]) (fail : ¬Both a b) (big : start a b ≤ x) :
    Column L a b x ↔ x ≡ a/2 [MOD 2*a] := by
  have high := h.large
  have force (t : ℕ) (ht : start a b ≤ t) (c : Column L a b t) :
      t ≡ a/2 [MOD 2*a] := by
    apply (unsafe_iff law h.ha h.even (by omega) c.1).mp
    intro safe
    obtain ⟨v,w,e⟩ := h.reduce t
    exact fail ((safe_choices law h g).mpr
      ⟨v,w,(same law h w.1 ht e).mpr c,(safe_same e).mpr safe⟩)
  refine ⟨force x big,?_⟩
  intro ex
  obtain ⟨u,w,c⟩ := (infinite_choices law h g).mp many
  exact (same law h big w.1 (ex.trans (force u w.1 c).symm)).mpr c

theorem exact_tail (law : IsPSet L) (h : Ray a b) (g : Good (members [b,a]))
    (many : Unbounded [b,a]) (fail : ¬Both a b) (big : start a b ≤ x) :
    Extends [b,a] x ↔ x ≡ a/2 [MOD 2*a] ∧ pair x b ∈ L := by
  have high := h.large
  rw [transfer law h g (by omega : b<x),Hit,one_column law h g many fail big]

theorem sharp_if_blocked (h : Ray a b) (g : Good (members [b,a]))
    (many : Unbounded [b,a]) (fail : ¬Both a b) :
    Period a b p ↔ 2*a*b ∣ p := by
  obtain ⟨L,law⟩ := exists_game
  refine ⟨?_,fun d => (period_hit law h g).mpr (full_step law h d)⟩
  intro per
  obtain ⟨d,sym⟩ := (period_test law h g many).mp per
  obtain ⟨u,w,c⟩ := (infinite_choices law h g).mp many
  have r := (one_column law h g many fail w.1).mp c
  have s := (one_column law h g many fail (Nat.le_trans w.1 (Nat.le_add_right u p))).mp
    ((sym u w).mpr c)
  have da : 2*a ∣ p := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' u
    rw [Nat.add_zero]
    exact s.trans r.symm
  have cp : Nat.Coprime (2*a) b :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h.odd)).mul_left h.cop
  exact cp.mul_dvd_of_dvd_of_dvd da (dvd_trans (dvd_mul_left _ _) d)

#print axioms unsafe_iff
#print axioms one_column
#print axioms exact_tail
#print axioms sharp_if_blocked
end BCert.RayProjection
