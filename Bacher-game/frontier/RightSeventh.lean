import RightPower

namespace BCert.RightFlow
open Row12 Row12.Progression Row12.UnitRows
variable {L : Set Pos}

/-- The whole-row test uses a single fixed time for each k.
The other readings in the estimate are all on row 2k−1. -/
def seventh (L : Set Pos) (k : Nat) :=
  7 * estimate L k 1 (k-2) (Early.horizon k) ((k+6)/7) ≤ k-2

theorem sufficient (law : IsPSet L) (c : Nat)
    (test7 : ∀ p : Nat, c < p → p.Prime → p%6=1 →
      ∀ m : Nat, 0 < m → ∃ t : Nat, 0 < t ∧ seventh L (p^(m*t+1))) :
    Family := by
  let base : Course := ⟨3,1,0,by decide,by decide,by decide⟩
  apply family_of_estimates law base
  intro s sub
  refine ⟨2,by decide,fun m hm => ⟨1,by decide,fun B => ?_⟩⟩
  obtain ⟨p,gt,hp,mem⟩ := s.primes (B+c+5)
  have h := Course.inheritIndex sub mem
  have md : p%3=1 := h.2.2
  have od := mem.2.1
  obtain ⟨t,ht,saved⟩ := test7 p (by omega) hp (by omega) m hm
  refine ⟨p,by omega,hp,mem,t,ht,?_⟩
  let k := p^(m*t+1)
  have large : 5 ≤ k := le_trans (by omega : 5≤p)
    (Nat.le_self_pow (by omega : m*t+1 ≠ 0) p)
  change cheap L k 2 1
  refine ⟨(k+6)/7,1,k-2,by omega,by unfold Early.horizon;omega,
    by decide,by omega,?_,?_⟩
  · rw [sq]
    exact le_trans (by omega : k ≤ 2*(k-2))
      (Nat.mul_le_mul_right (k-2) (by omega : 2 ≤ k-2))
  rw [Nat.one_mul]
  exact saved

#print axioms sufficient
end BCert.RightFlow
