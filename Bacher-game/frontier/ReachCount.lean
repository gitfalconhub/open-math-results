import ReachBudget

/-!
A uniform estimate for every subinterval of a prescribed finite
prefix. Both the prefix length and the tolerated additive error
are independent of the prime and the exponent.
-/
namespace BCert.Row12.Neighbors.Six.Extra
open Window Progression
variable {L : Set Pos} {k a n N t : ℕ}

private theorem subinterval {v : Word} {b m : ℕ}
    (lo : a≤b) (hi : b+m≤a+n) : changes v b m ≤ changes v a n := by
  unfold changes
  rw [splitCost (by omega : b-a≤n),show a+(b-a)=b by omega]
  exact le_trans (mono (by omega : m≤n-(b-a))) (Nat.le_add_left _ _)

/-- At most 119 edges are discarded at each end. -/
theorem Aligned.anyInterval (h : Aligned L k N) (law : IsPSet L)
    (fit : a+n+16≤N) (ht : k/3-1≤t) :
    7*n ≤ 20*changes (Travel.sample L k t) a n + 1666 := by
  by_cases small : n<119
  · omega
  let b := 51+120*((a+68)/120)
  let m := (a+n-b)/120
  have lo : a≤b := by unfold b; omega
  have high : b≤a+119 := by unfold b; omega
  have hi : b+120*m≤a+n := by unfold m; omega
  have md : b%120=51 := by unfold b; omega
  have cost := h.actual42 law (by omega : b+120*m+16≤N) md ht
  have inside := le_trans cost (subinterval lo hi)
  have len : n≤120*m+238 := by unfold m; omega
  omega

/-- A single prime tower simultaneously serves all subintervals to N. -/
theorem sevenTwentiethsUniform (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        N < k ∧ ∀ t, k/3-1≤t →
          (∀ a m, a%120=51 → a+120*m≤N →
            42*m≤changes (Travel.sample L k t) a (120*m)) ∧
          (∀ a n, a+n≤N → 7*n≤20*changes (Travel.sample L k t) a n + 1666) := by
  obtain ⟨d,hd,ps⟩ := alignedPrimes law none (N+16)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  refine ⟨p,gt,hp,mod,fun j => ?_⟩
  have h := all j
  refine ⟨by have := h.tracks.high;omega,fun t ht => ⟨?_,?_⟩⟩
  · intro a m md fit
    exact h.actual42 law (by omega) md ht
  intro a n fit
  exact h.anyInterval law (by omega) ht

theorem sevenTwentieths (law : IsPSet L) (none : ¬Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        51+120*m < k ∧ ∀ t, k/3-1≤t →
          42*m≤changes (Travel.sample L k t) 51 (120*m) := by
  obtain ⟨d,hd,ps⟩ := sevenTwentiethsUniform law none (51+120*m)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  exact ⟨p,gt,hp,mod,fun j => ⟨(all j).1,fun t ht => ((all j).2 t ht).1 51 m rfl le_rfl⟩⟩

theorem family_of_less_than_seven_twentieths (law : IsPSet L) (m u : ℕ)
    (cap : ∀ p, u<p → p.Prime → p%360=359 → 51+120*m < p →
      changes (Travel.sample L p (p/3-1)) 51 (120*m) < 42*m) : Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := sevenTwentieths law none m
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  have h := all 0
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  exact (not_lt.mpr (h.2 _ le_rfl)) (cap p gt hp mod h.1)

/-- A uniform one-third upper bound plus any fixed additive constant
on the earlier reading would give the two-addition family. -/
theorem family_of_third_plus (law : IsPSet L) (C : ℕ)
    (cap : ∀ m, ∃ u, ∀ p, u<p → p.Prime → p%360=359 → 51+120*m < p →
      changes (Travel.sample L p (p/3-1)) 51 (120*m) ≤ 40*m+C) : Family := by
  obtain ⟨u,h⟩ := cap (C+1)
  apply family_of_less_than_seven_twentieths law (C+1) u
  intro p gt hp md fit
  exact lt_of_le_of_lt (h p gt hp md fit) (by omega)

#print axioms Aligned.anyInterval
#print axioms sevenTwentiethsUniform
#print axioms sevenTwentieths
#print axioms family_of_less_than_seven_twentieths
#print axioms family_of_third_plus
end BCert.Row12.Neighbors.Six.Extra
