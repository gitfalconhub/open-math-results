import OpenGame

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

open Row12 Row12.Powers Row12.Warm Row12.UnitRows Row12.Progression
variable {L : Set Pos} {k a n s D M : Nat}

theorem pressure (law : IsPSet L) (hk : 5 ≤ k) (high : Third L k D M)
    (ha : 1 ≤ a) (fit : a+n < k) (wide : k ≤ n^D)
    (hs : 1 ≤ s) (hi : s < Early.horizon k) :
    M*n ≤ (3*M+1) * expense L k a s := by
  have z := high a n ha fit wide
  rw [←sameCount] at z
  exact le_trans z (Nat.mul_le_mul_left _ (ordinary law hk ha fit hs hi))

theorem times (hk : 5 ≤ k) : 1 ≤ (k+6)/7 ∧ (k+6)/7 < Early.horizon k := by
  unfold Early.horizon
  omega

theorem criterion (law : IsPSet L) (c : Nat)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        10 * expense L k 1 ((k+6)/7) < 3*(k-2)) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none 2 3 (c+5)
  obtain ⟨t,ht,ok⟩ := low p (by omega) hp o m hm
  let j := p^(m*t+1)
  have hk : 5 ≤ j := le_trans (by omega : 5 ≤ p)
    (Nat.le_self_pow (by omega : m*t+1 ≠ 0) p)
  have h1 : j ≤ (j-2)^2 := by
    rw [sq]
    have u : 2*(j-2) ≤ (j-2)*(j-2) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨ht0,ht1⟩ := times hk
  have e := pressure law hk (bs t ht) (by decide : 1 ≤ 1)
    (by omega : 1+(j-2)<j) h1 ht0 ht1
  exact (not_lt.mpr e) ok

#print axioms pressure
#print axioms criterion
end
end BCert.OpenGaps
