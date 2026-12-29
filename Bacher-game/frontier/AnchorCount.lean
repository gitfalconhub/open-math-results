import AnchorGame
import AnchorBudget

/-!
An even-count argument for actual changes at each reading.
The retained-edge estimate from ExtraCount still applies.
-/
namespace BCert.Row12.Neighbors.Six.Extra
open Window Progression
variable {L : Set Pos} {k a N m t : ℕ}

theorem Aligned.actual (p : Aligned L k N) (law : IsPSet L) (fit : 45+120*m≤N)
    (ht : k/3-1≤t) : 36*m ≤ changes (Travel.sample L k t) 45 (120*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have prev := ih (by omega)
    have fit' : 45+120*m+120≤N := by omega
    have md : (45+120*m)%120=45 := by omega
    have chunk := Anchor.block36 p.tracks law fit' md (p.block law fit' md)
      (p.middle law fit' md) ht
    unfold changes at *
    rw [Nat.mul_succ,Nat.mul_succ,splitCost (by omega : 120*m≤120*m+120),
      Nat.add_sub_cancel_left]
    exact Nat.add_le_add prev chunk

theorem threeTenths (law : IsPSet L) (none : ¬Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        45+120*m < k ∧ 34*m ≤ total (kept L k) 45 (120*m) ∧
          ∀ t, k/3-1≤t → 36*m ≤ changes (Travel.sample L k t) 45 (120*m) := by
  obtain ⟨d,hd,ps⟩ := alignedPrimes law none (45+120*m)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  refine ⟨p,gt,hp,mod,fun j => ?_⟩
  have h := all j
  exact ⟨by have := h.tracks.high;omega,h.count law le_rfl,fun _ ht => h.actual law le_rfl ht⟩

theorem family_of_less_than_three_tenths (law : IsPSet L) (m u : ℕ)
    (cap : ∀ p, u<p → p.Prime → p%360=359 →
      changes (Travel.sample L p (p/3-1)) 45 (120*m) < 36*m) : Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := threeTenths law none m
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  have h := (all 0).2.2
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  exact (not_lt.mpr (h _ le_rfl)) (cap p gt hp mod)

#print axioms Aligned.actual
#print axioms threeTenths
#print axioms family_of_less_than_three_tenths
end BCert.Row12.Neighbors.Six.Extra
