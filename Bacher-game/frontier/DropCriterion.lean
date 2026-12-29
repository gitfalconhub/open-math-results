import DropThree
import DropTally
import DropChanges
import ThirdGame

/-! A choice of two upper bounds using the same earlier observation
and the preceding physical row. Either estimate can certify the
strict change condition on the chosen interval. -/
namespace BCert.Row12.Falling
open Travel BCert.Row12.Warm Early Progression BCert.Second
open BCert.Second.Gap (unit)
open scoped Classical
variable {L : Set Pos} {k j a n r s t u v x y : ℕ}

open BCert.Window (changes)
open BCert.Second.Gap (Flow)
noncomputable section

def unionCost (L : Set Pos) (k t a n : ℕ) :=
  2*(downs (Travel.sample L k t) a n).card +
    2*(keys L k t (horizon k) a n).card + 1

def riseCost (L : Set Pos) (k t a n : ℕ) :=
  let b := horizon k - t
  changes (Travel.sample L k t) a n +
    2*(Flow.rect (tariff L k) t b a n + westBill L k t b a + 1)

def estimate (L : Set Pos) (k t a n : ℕ) :=
  min (unionCost L k t a n) (riseCost L k t a n)

theorem variation (law : IsPSet L) (hk : 5 ≤ k)
    (ht : 1 ≤ t) (le : t ≤ horizon k) (ha : 1 ≤ a) (fit : a+n < k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ estimate L k t a n := by
  apply le_min (projected_bound law hk ht le ha fit)
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  have h := upstream_variation (b:=horizon k-t) law hk ht ha fit
  rwa [Nat.add_sub_of_le le] at h

theorem family_from_estimate (law : IsPSet L) (c D M : ℕ)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ u, 0 < u ∧ let k := p^(m*u+1);
        5 ≤ k ∧ ∃ t a n, 1 ≤ t ∧ t ≤ horizon k ∧ 1 ≤ a ∧ a+n<k ∧
          k ≤ n^D ∧ (3*M+1)*estimate L k t a n < M*n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := Powers.nearThird law none D M c
  obtain ⟨u,hu,hk,t,a,n,ht,le,ha,fit,wide,win⟩ := low p g hp o m hm
  have x := bs u hu a n ha fit wide
  have y := Nat.mul_le_mul_left (3*M+1) (variation law hk ht le ha fit)
  exact (not_lt.mpr (le_trans x y)) win

#print axioms variation
#print axioms family_from_estimate
end

end BCert.Row12.Falling
