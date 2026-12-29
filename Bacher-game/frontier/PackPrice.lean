import PackBorder
import FastRates

namespace BCert.Counterflow
open Classical BCert.Window BCert.Window.Runs
open BCert.Row12 BCert.Row12.Powers BCert.Row12.Horizon BCert.Row12.Warm
noncomputable section
variable {L : Set Pos} {k a e n m : ℕ}

theorem budget (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a)
    (stop : a+m ≤ e) (before : a+m ≤ width k ∨ m=0)
    (fit : e < k) (dv : k%3 ≠ 0 ∨ width k < 36) :
    9*(start L k e a + 2*total (fee L k e) a m) ≤ 4*m+86 := by
  by_cases short : m ≤ 34
  · have q := headPrice law hk ha stop fit
    have f : (if a=1 then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    omega
  have high : a+m ≤ width k := before.resolve_right (by omega)
  have long : 36 ≤ width k := by omega
  let p := min (m-2) (17-a)
  have bound : p ≤ m-2 := by unfold p;omega
  have h := headPrice law hk ha (by omega : a+p ≤ e) fit
  have empty (eq : m-2=p) : total (fee L k e) (a+p) (m-2-p) = 0 := by
    rw [show m-2-p=0 by omega,total]
  have mid : 9*total (fee L k e) (a+p) (m-2-p) ≤ 2*(m-2-p)+16 := by
    by_cases eq : m-2=p
    · rw [empty eq];omega
    exact core law hk (dv.resolve_right (by omega)) (by unfold p at *;omega)
      long (by omega) (by omega) fit
  have tail := lastTwo law hk (by omega : 1 ≤ a+(m-2))
    (by omega : a+(m-2)+(m-(m-2)) ≤ e) fit (by omega)
  rw [splitCost (l:=m-2) (by omega),splitCost bound]
  exact priceMath ha h rfl mid empty tail

theorem charged (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a)
    (fit : a+n < k) (dv : k%3 ≠ 0 ∨ width k < 36) :
    9*(Ends.edges (Ends.atHeap L k) a (a+n) +
      mergeSaving (earlyLower L k) (Ends.atHeap L k) a n) ≤
    9*changes (earlyLower L k) a n + 4*min n (width k-a)+86 := by
  let m := min n (width k-a)
  have price := budget law hk ha (by unfold m;omega : a+m≤a+n)
    (by unfold m;omega) fit dv
  have h := clipped law hk ha (Nat.le_refl (a+n)) fit
  change total (fee L k (a+n)) a n = total (fee L k (a+n)) a m at h
  rw [←h] at price
  have up : ∀ r, a ≤ r → r ≤ a+n → earlyLower L k r → Ends.atHeap L k r :=
    fun _ lo hi => fast_mono law hk (by omega) (by omega)
  have identity := runIdentity up
  rw [sameCount] at identity
  unfold fee start at price
  unfold mergeSaving
  change _ ≤ 9*changes (earlyLower L k) a n +4*m+86
  omega

end
end BCert.Counterflow
open BCert.Counterflow
#print axioms budget
#print axioms charged
