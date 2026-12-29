import PackCount

namespace BCert.Counterflow
open Classical BCert.Window BCert.Window.Runs
open BCert.Row12 BCert.Row12.Powers BCert.Row12.Horizon
noncomputable section
variable {L : Set Pos} {k a e n m p : ℕ}

def start (L : Set Pos) (k e a : ℕ) := novel (earlyLower L k) (Ends.atHeap L k) e a

theorem clipped (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a)
    (stop : a+n ≤ e) (fit : e < k) :
    total (fee L k e) a n = total (fee L k e) a (min n (width k-a)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases yes : n+1 ≤ width k-a
    · rw [min_eq_left yes]
    have no : fee L k e (a+n) = 0 := by
      by_contra! pos
      have q := quote law hk (by omega) (by omega) fit (show 0 < fee L k e (a+n) by omega)
      omega
    rw [total,no,Nat.add_zero,ih (by omega),
      min_eq_right (by omega : width k-a≤n),min_eq_right (by omega : width k-a≤n+1)]

theorem headPrice (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a)
    (stop : a+p ≤ e) (fit : e < k) :
    (start L k e a=0 ∧ 3*total (fee L k e) a p ≤ p+2+(if a=1 then 1 else 0)) ∨
    (start L k e a=1 ∧ 3*total (fee L k e) a p ≤ p+1) := by
  by_cases head : Ends.atHeap L k a ∧ ¬touches (earlyLower L k) (Ends.atHeap L k) e a
  · right
    refine ⟨if_pos head,?_⟩
    cases p with
    | zero => simp [total]
    | succ p =>
      have no : fee L k e a = 0 := by
        unfold fee novelRise bit
        exact if_neg fun h => h.1 head.1
      have h := separated law hk fit (by omega : 1 ≤ a+1) (by omega : a+1+p ≤ e)
      rw [if_neg (by omega : a+1 ≠ 1)] at h
      rw [splitCost (l:=1) (by omega),total, total,Nat.add_zero,no,Nat.add_sub_cancel]
      omega
  exact .inl ⟨if_neg head,separated law hk fit ha stop⟩

theorem priceMath {x y z j a m : ℕ}
    (ha : 1 ≤ a)
    (h : (j=0 ∧ 3*x ≤ p+2+(if a=1 then 1 else 0)) ∨ (j=1 ∧ 3*x ≤ p+1))
    (hp : p = min (m-2) (17-a)) (mid : 9*y ≤ 2*(m-2-p)+16)
    (empty : m-2=p → y=0)
    (short : z ≤ 1) :
    9*(j+2*(x+y+z)) ≤ 4*m+86 := by
  have aux : (if a=1 then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  by_cases small : m-2=p
  · have := empty small
    omega
  have hs : m-2>p := by omega
  have len : p=17-a := by omega
  have reserve : 9*(j+2*x) ≤ 4*p+44 := by
    rcases h with ⟨_,h⟩|⟨_,h⟩
    · split at h <;> omega
    omega
  omega

theorem lastTwo (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a)
    (stop : a+n ≤ e) (fit : e < k) (len : n ≤ 2) : total (fee L k e) a n ≤ 1 := by
  have q := separated law hk fit ha stop
  split at q <;> omega

end
end BCert.Counterflow
open BCert.Counterflow
#print axioms clipped
#print axioms headPrice
#print axioms priceMath
#print axioms lastTwo
