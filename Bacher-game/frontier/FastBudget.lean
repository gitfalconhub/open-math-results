import FastProject
import TwoSources
import PackingGame

/-! Counting on any window and a criterion using only the suffix. -/
namespace BCert.Row12.Powers
open BCert.Window BCert.Window.Directed BCert.Window.Runs
open BCert.Row12.Warm Travel Progression

variable {L : Set Pos} {k a n : ℕ}

theorem transfer_cost (law : IsPSet L) (hk : 12≤k) (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) + bit (Ends.atHeap L k a) ≤
      2*(drops (Travel.sample L k (k/3)) a n +
        drops (carried L k) (a-1) (n+1)) + bit (Ends.atHeap L k (a+n)) := by
  rw [←sameCount]
  exact two_variation ha fun _ lo hi => drop_transfer law hk (by omega) (by omega)

theorem suffix_cost_exact (law : IsPSet L) (hk : 12≤k)
    (lo : k-2*(k/3)≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) = changes (Travel.sample L k (k/3)) a n := by
  rw [←sameCount]
  exact Packing.same_changes fun _ l h => suffix_agreement law hk (by omega) (by omega)

noncomputable def bandCost (L : Set Pos) (k : ℕ) :=
  changes (Travel.sample L k (k/3)) (k-2*(k/3)) (2*(k/3)-1)

theorem family_from_band (law : IsPSet L) (M x : ℕ)
    (low : ∀ p, x < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        12 ≤ k ∧ (3*M+1)*bandCost L k < M*(2*(k/3)-1)) : Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none 2 M x
  obtain ⟨t,ht,hk,w⟩ := low p g hp o m hm
  let k := p^(m*t+1)
  have high : 12 ≤ k := hk
  have wide : k≤(2*(k/3)-1)^2 := by
    rw [sq]
    have h := Nat.mul_le_mul_right (2*(k/3)-1) (show 3 ≤ 2*(k/3)-1 by omega)
    omega
  have h := bs t ht (k-2*(k/3)) (2*(k/3)-1) (by omega)
    (by change _ < k;omega) wide
  rw [suffix_cost_exact law high (by omega) (by omega)] at h
  exact (not_lt.mpr h) w

#print axioms transfer_cost
#print axioms suffix_cost_exact
#print axioms family_from_band
end BCert.Row12.Powers
