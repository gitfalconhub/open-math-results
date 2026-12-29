import PayFront

/-! A 38-change lower bound in a translated 120-edge block.
All formulas refer to the same arithmetic witnesses as ExtraCount.
-/
namespace BCert.Row12.Neighbors.Six.Extra
open Window Progression Pay
variable {L : Set Pos} {k a N t m : ℕ}

theorem Aligned.block38 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120≤N) (md : a%120=27) (ht : k/3-1≤t) :
    38≤changes (Travel.sample L k t) a 120 := by
  obtain ⟨x,shape,cx⟩ := h.center
  have tr := h.tracks
  have f := front h law (by omega : a+40≤N) md ht
  have p := at55 h law (by omega : a+24+24≤N) (by omega) ht
  have first := bonus75 law tr cx shape (by omega : (a+48)%120=75) (by omega)
  rw [show a+48-6=a+24+2+8*2 by omega] at first
  have west := credited (n:=6) tr law (by omega) (by omega) (by omega) ht p
    (by decide : 2+2≤6) first
  have mid := anchor103 law tr cx shape (by omega : (a+76)%120=103) (by omega)
  have z := (mid t ht).2.1
  rw [show a+76-2+1=a+24+48+3 by omega] at z
  have q := slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) z
  have last := bonus115 law tr cx shape (by omega : (a+88)%120=115) (by omega)
  rw [show a+88-6=a+24+48+2+8*1 by omega] at last
  have east := credited (n:=6) tr law (by omega) (by omega) (by omega) ht q
    (by decide : 1+2≤6) last
  exact glue f (glue west east)

theorem Aligned.actual38 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120*m≤N) (md : a%120=27) (ht : k/3-1≤t) :
    38*m≤changes (Travel.sample L k t) a (120*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact glue (ih (by omega)) (h.block38 law (by omega) (by omega) ht)

theorem nineteenSixtieths (law : IsPSet L) (none : ¬Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        27+120*m < k ∧ ∀ t, k/3-1≤t →
          38*m ≤ changes (Travel.sample L k t) 27 (120*m) := by
  obtain ⟨d,hd,ps⟩ := alignedPrimes law none (27+120*m)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  refine ⟨p,gt,hp,mod,fun j => ?_⟩
  have h := all j
  exact ⟨by have := h.tracks.high;omega,fun _ ht => h.actual38 law le_rfl rfl ht⟩

theorem family_of_less_than_nineteen_sixtieths (law : IsPSet L) (m u : ℕ)
    (cap : ∀ p, u<p → p.Prime → p%360=359 →
      changes (Travel.sample L p (p/3-1)) 27 (120*m) < 38*m) : Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := nineteenSixtieths law none m
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  have h := (all 0).2
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  exact (not_lt.mpr (h _ le_rfl)) (cap p gt hp mod)

#print axioms Aligned.block38
#print axioms Aligned.actual38
#print axioms nineteenSixtieths
#print axioms family_of_less_than_nineteen_sixtieths
end BCert.Row12.Neighbors.Six.Extra
