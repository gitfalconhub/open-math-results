import PackPrice
import AllPrices

/-! Uniform estimates at the ordinary game input and a consequence
for the prime-power obstruction. -/
namespace BCert.Counterflow
open Classical BCert.Window BCert.Window.Runs
open BCert.Row12 BCert.Row12.Powers BCert.Row12.Horizon BCert.Row12.Warm
open BCert.Row12.Travel Progression
noncomputable section
variable {L : Set Pos} {k a n : ℕ}

theorem window (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (fit : a+n<k) :
    9*Ends.edges (Ends.atHeap L k) a (a+n) ≤
    9*changes (Travel.sample L k (k/3)) a n + 4*min n (width k-a)+86 := by
  by_cases small : k%3 ≠ 0 ∨ width k < 36
  · have q := charged law hk ha fit small
    unfold earlyLower at q
    omega
  have big : 15 ≤ k := by unfold width fastTime at small;omega
  have q := one_test_cost law big (by omega) ha fit
  have h : bit (isolatedTest L k) ≤ 1 := by unfold bit; split <;> omega
  omega

theorem uniform (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
    changes (Travel.sample L k (k/3)) a n + (4*k+238)/27 := by
  have q := window law hk ha fit
  have len : 3*min n (width k-a)+5 ≤ k := by unfold width fastTime;omega
  omega

theorem full (law : IsPSet L) (hk : 12 ≤ k) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) ≤
    changes (Travel.sample L k (k/3)) 1 (k-2) +
    min ((4*k+238)/27) (4+2*(k/12)) := by
  have q := uniform law hk (by omega : 1≤1) (by omega : 1+(k-2)<k)
  rw [show 1+(k-2)=k-1 by omega] at q
  have h := uniform_total law hk
  omega

theorem earlyEighteen (law : IsPSet L) (none : ¬Family) (b : ℕ) :
    ∃ p, b < p ∧ p.Prime ∧ p%2=1 ∧ ∃ m, 0 < m ∧
      ∀ t, 0 < t → let k := p^(m*t+1);
        9*(k-2) < 50*changes (Travel.sample L k (k/3)) 1 (k-2) := by
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none 2 100 (b+2500)
  refine ⟨p,by omega,hp,o,m,hm,?_⟩
  intro t ht
  let k := p^(m*t+1)
  have large : 2500 ≤ k := by
    have ll := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ m*t+1)
    rw [pow_one] at ll
    exact Nat.le_trans (by omega : 2500 ≤ p) ll
  have wide : k ≤ (k-2)^2 := by
    have ll := Nat.mul_le_mul_left (k-2) (by omega : 2 ≤ k-2)
    rw [sq]
    omega
  have q := bs t ht 1 (k-2) (by omega) (by omega) wide
  change 100*(k-2) ≤ (3*100+1)*Ends.edges (Ends.atHeap L k) 1 (1+(k-2)) at q
  have h := uniform law (by omega : 12 ≤ k) (by omega : 1 ≤ 1) (by omega : 1+(k-2)<k)
  change 9*(k-2) < 50*changes (Travel.sample L k (k/3)) 1 (k-2)
  omega

end
end BCert.Counterflow
open BCert.Counterflow
#print axioms window
#print axioms uniform
#print axioms full
#print axioms earlyEighteen
