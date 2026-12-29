import RiseGame
import RiseProject

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

open Row12 Row12.Powers Row12.Warm Row12.UnitRows Row12.Progression
variable {L : Set Pos} {k a n x : Nat} {seed : Word}

def priorScore (L : Set Pos) (k x a n : Nat) :=
  project (field L) (2*k) x (GapCut.finish k a+1) (fun _ => True) n

theorem routes (law : IsPSet L) (hk : 5≤k) (ha : 1≤a)
    (hx : 2*k+5≤x) (le : x ≤ stop k a) (s : starts (field L) (2*k) x seed)
    (n : Nat) :
    changes (Ends.atHeap L k) a n ≤
      project (field L) (2*k) x (GapCut.finish k a+1) seed n := by
  have h : phase (field L) (2*k) (GapCut.finish k a+1) := by
    intro z hz
    have u := Nat.mul_le_mul_right (2*Early.horizon k) (show 2*k-1≤2*k by omega)
    have reg := Early.ready law hk (show (2*k-1)*(2*Early.horizon k)≤z by
      unfold GapCut.finish Travel.slot at hz
      omega)
    rw [Phase,if_pos (by omega)] at reg
    exact reg.1
  have ev : (GapCut.finish k a+1)%2=0 := by
    unfold GapCut.finish Travel.slot
    rw [Nat.mul_assoc]
    omega
  rw [GapCut.ending L k ha]
  exact projected (secondLaws law) (by omega) hx (by unfold stop at le; omega)
    h (by omega) ev s n

theorem prior_bound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a)
    (hx : 2*k+5≤x) (le : x ≤ stop k a) (n : Nat) :
    changes (Ends.atHeap L k) a n ≤ priorScore L k x a n :=
  routes law hk ha hx le (fun _ _ _ _ => trivial) n

theorem prior_sufficient (law : IsPSet L) (c : Nat)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        ∃ x a n, 2*k+5≤x ∧ x ≤ stop k a ∧ 1≤a ∧ a+n<k ∧ k≤n^2 ∧
          10 * priorScore L k x a n < 3*n) : Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none 2 3 (c+5)
  obtain ⟨t,ht,x,a,n,hx,le,ha,fit,wide,ok⟩ := low p (by omega) hp o m hm
  have hk : 5 ≤ p^(m*t+1) := le_trans (by omega : 5 ≤ p)
    (Nat.le_self_pow (by omega : m*t+1 ≠ 0) p)
  have h := bs t ht a n ha fit wide
  rw [←sameCount] at h
  exact (not_lt.mpr (le_trans h (Nat.mul_le_mul_left _ (prior_bound law hk ha hx le n)))) ok

#print axioms routes
#print axioms prior_bound
#print axioms prior_sufficient
end
end BCert.RiseTransfer
