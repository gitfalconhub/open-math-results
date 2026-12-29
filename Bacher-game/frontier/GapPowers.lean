import GapApply

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

open Row12 Row12.Powers Row12.Warm Row12.UnitRows Row12.Progression
variable {L : Set Pos} {k a n x D M : Nat}

theorem required (law : IsPSet L) (hk : 5 ≤ k) (high : Third L k D M)
    (ha : 1 ≤ a) (fit : a+n < k) (wide : k ≤ n^D)
    (hx : 2*(2*k)<x) (le : x ≤ finish k a) :
    M*n ≤ (3*M+1) * budget L k a x := by
  have z := high a n ha fit wide
  rw [←sameCount] at z
  exact le_trans z (Nat.mul_le_mul_left _ (earlier law hk ha fit hx le))

def readAt (k : Nat) := 2*k*(2*((k+6)/7)) + 1

theorem read_bounds (hk : 5 ≤ k) :
    2*(2*k)<readAt k ∧ readAt k ≤ finish k 1 := by
  have h := Nat.mul_le_mul_left (2*k) (show 2 ≤ 2*((k+6)/7) by omega)
  have u := Nat.mul_le_mul_left (2*k)
    (show 2*((k+6)/7) ≤ 2*Early.horizon k by unfold Early.horizon; omega)
  unfold readAt finish Travel.slot
  omega

theorem family (law : IsPSet L) (c : Nat)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        10 * budget L k 1 (readAt k) < 3*(k-2)) :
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
  obtain ⟨small,tall⟩ := read_bounds hk
  have e := required law hk (bs t ht) (by decide : 1 ≤ 1)
    (by omega : 1+(j-2)<j) h1 small tall
  exact (not_lt.mpr e) ok

#print axioms required
#print axioms read_bounds
#print axioms family
end
end BCert.GapCut
