import LeftSixTwin
import PulseCount

/-!
The two prescribed adjacent centers improve the one-quarter estimate.
Count only edges with the same oriented change for every t≥k/3-1.
-/
namespace BCert.Row12.Neighbors.Six
open Window Progression
variable {L : Set Pos} {k N a m : ℕ}

theorem Twin.block (p : Twin L k N) (law : IsPSet L)
    (fit : a+120≤N) (md : a%120=29) : 32 ≤ total (kept L k) a 120 := by
  have h := p.forced (a-3) (by omega) (by omega)
  rw [show a-3+3=a by omega,show a-3+7=a+4 by omega] at h
  have x := retained.cost h.1
  have y := retained.cost h.2.1
  rw [show a+4+1=a+5 by omega] at y
  have front : 4 ≤ total (kept L k) a 8 := by
    simp only [total,Nat.add_zero]
    omega
  have back := p.tracks.persistent (m:=13) law (by omega : 21≤a+8) (by omega) (by omega)
  have high := mono (c:=kept L k) (a:=a+8) (by decide : 8*13+6≤120-8)
  rw [splitCost (by decide : 8≤120)]
  omega

theorem Twin.count (p : Twin L k N) (law : IsPSet L) (fit : 29+120*m≤N) :
    32*m ≤ total (kept L k) 29 (120*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have prev := ih (by omega)
    have chunk := p.block law (by omega : 29+120*m+120≤N) (by omega)
    rw [Nat.mul_succ,Nat.mul_succ,splitCost (by omega : 120*m≤120*m+120),
      Nat.add_sub_cancel_left]
    exact Nat.add_le_add prev chunk

theorem fourFifteenths (law : IsPSet L) (none : ¬Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        29+120*m < k ∧ 32*m ≤ total (kept L k) 29 (120*m) ∧
          ∀ t, k/3-1≤t → 32*m ≤ changes (Travel.sample L k t) 29 (120*m) := by
  obtain ⟨d,hd,ps⟩ := twinPrimes law none (29+120*m)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  refine ⟨p,gt,hp,mod,fun j => ?_⟩
  have h := all j
  have held := h.count law (m:=m) le_rfl
  exact ⟨by have := h.tracks.high;omega,held,fun t ht => le_trans held (kept_le _ _ _ _ ht)⟩

theorem family_of_small (law : IsPSet L) (m u : ℕ)
    (cap : ∀ p, u<p → p.Prime → p%360=359 →
      changes (Travel.sample L p (p/3-1)) 29 (120*m) < 32*m) : Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := fourFifteenths law none m
  obtain ⟨p,gt,hp,mod,all⟩ := ps u
  have h := (all 0).2.2
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  exact (not_lt.mpr (h _ le_rfl)) (cap p gt hp mod)

#print axioms Twin.block
#print axioms Twin.count
#print axioms fourFifteenths
#print axioms family_of_small
end BCert.Row12.Neighbors.Six
