import RiseGame

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! One choice of the earlier cut and its conditional consequence
for the two-addition family. -/
open Row12 Row12.Powers Row12.Warm Row12.UnitRows Row12.Progression
variable {L : Set Pos} {k a n x D M : Nat}

theorem required (law : IsPSet L) (hk : 5≤k) (high : Third L k D M)
    (ha : 1≤a) (fit : a+n<k) (wide : k≤n^D)
    (hx : 2*k+5≤x) (le : x ≤ stop k a) :
    M*n + (3*M+1)*removals (field L) (2*k) x (stop k a-x) ≤
      (3*M+1)*score L k a x := by
  have z := high a n ha fit wide
  rw [←sameCount] at z
  have m := Nat.mul_le_mul_left (3*M+1) (ordinary law hk ha (by omega : n≤k) hx le)
  rw [Nat.mul_add] at m
  omega

def start (k : Nat) := 2*k*(2*((k+6)/7)+1)-1

theorem start_ok (hk : 5≤k) : 2*k+5 ≤ start k ∧ start k ≤ stop k 1 := by
  have h := Nat.mul_le_mul_left (2*k) (show 3≤2*((k+6)/7)+1 by omega)
  have u := Nat.mul_le_mul_left (2*k)
    (show 2*((k+6)/7)+1≤2*Early.horizon k by unfold Early.horizon; omega)
  unfold start stop GapCut.finish Travel.slot
  omega

theorem criterion (law : IsPSet L) (c : Nat)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        10 * score L k 1 (start k) < 3*(k-2)) : Family := by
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
  have e := required law hk (bs t ht) (by decide : 1≤1)
    (by omega : 1+(j-2)<j) h1 (start_ok hk).1 (start_ok hk).2
  change 10 * score L j 1 (start j) < 3*(j-2) at ok
  omega

#print axioms required
#print axioms start_ok
#print axioms criterion
end
end BCert.RiseTransfer
