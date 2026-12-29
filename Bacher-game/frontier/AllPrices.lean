import NearGame

/-! A common last-step bound including the formerly exceptional prefix.
No upper bound on the variation of the earlier sample is assumed. -/
namespace BCert.Row12.Powers
open BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Warm BCert.Row12.Travel Progression
variable {L : Set Pos} {k r a n : ℕ}

open Classical

noncomputable def nearLimit (L : Set Pos) (k : ℕ) : ℕ :=
  if rareTail L k then 2+k/12 else min (2+k/12) (3+earlyHits L k)

theorem near_cost (law : IsPSet L) (hk : 26≤k) (dv : k%3=2)
    (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      changes (Travel.sample L k (k/3)) a n + 2*nearLimit L k := by
  have z := (zone law (by omega : 12≤k)).overlay (Early.laws law)
    (by omega : 2*(1+(k-2))<2*k) ha (by omega : a+n≤1+(k-2))
  rw [fast_read law (by omega),old_read,mixed_read _ _ (by omega)] at z
  rw [←sameCount]
  have := near_runs law hk dv
  unfold nearLimit
  split
  · omega
  rename_i no
  have := rare_runs law hk dv no
  omega

noncomputable def lastPrice (L : Set Pos) (k : ℕ) : ℕ :=
  if k%3=0 then 2*bit (isolatedTest L k)
  else if k%3=1 then 2*runLimit L k else 2*nearLimit L k

theorem price_cap (L : Set Pos) (k : ℕ) : lastPrice L k ≤ 4+2*(k/12) := by
  unfold lastPrice
  split
  · have := bit_le (isolatedTest L k);omega
  split
  · rename_i dv
    have := four_cap L k dv;omega
  unfold nearLimit
  split <;> omega

theorem last_step (law : IsPSet L) (hk : 26≤k) (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      changes (Travel.sample L k (k/3)) a n + lastPrice L k := by
  unfold lastPrice
  split
  · exact one_test_cost law (by omega) (by omega) ha fit
  split
  · exact four_cost law (by omega) (by omega) ha fit
  exact near_cost law hk (by omega) ha fit

theorem uniform_total (law : IsPSet L) (hk : 12≤k) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) ≤
      changes (Travel.sample L k (k/3)) 1 (k-2) + 4 + 2*(k/12) := by
  by_cases large : 26≤k
  · have u := last_step law large (by omega : 1≤1) (by omega : 1+(k-2)<k)
    rw [show 1+(k-2)=k-1 by omega] at u
    have := price_cap L k;omega
  have h := triple_total law hk
  have g := triple_cap L k
  unfold cutoff at h g
  unfold width fastTime at g
  omega

theorem family_from_earlier (law : IsPSet L) (M D b : ℕ)
    (low : ∀ p, b < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        26 ≤ k ∧ ∃ a n, 1 ≤ a ∧ a+n<k ∧ k ≤ n^D ∧
          (3*M+1)*(changes (Travel.sample L k (k/3)) a n + lastPrice L k) < M*n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none D M b
  obtain ⟨t,ht,hk,a,n,ha,fit,wide,w⟩ := low p g hp o m hm
  have h := bs t ht a n ha fit wide
  have z := Nat.mul_le_mul_left (3*M+1) (last_step law hk ha fit)
  exact (not_lt.mpr (h.trans z)) w

#print axioms near_cost
#print axioms price_cap
#print axioms last_step
#print axioms uniform_total
#print axioms family_from_earlier
end BCert.Row12.Powers
