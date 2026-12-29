import PackGame
import StartSpacing

/-! An 18-site test with arbitrary clipping, and the cheaper three-site
separation used to cover incomplete blocks and both endpoints. -/
namespace BCert.Counterflow
open Classical BCert.Window BCert.Window.Runs
open BCert.Row12 BCert.Row12.Powers BCert.Row12.Horizon
noncomputable section
variable {L : Set Pos} {k a e r n j : ℕ}

theorem single (L : Set Pos) (k e r : ℕ) : fee L k e r ≤ 1 := by
  unfold fee novelRise
  unfold bit
  split <;> omega

theorem quote (law : IsPSet L) (hk : 12 ≤ k) (hr : 1 ≤ r) (re : r < e)
    (fit : e < k) (hit : 0 < fee L k e r) :
    r < width k ∧ ¬earlyUpper L k r ∧ earlyUpper L k (r+1) ∧ earlyGuard L k r := by
  have q := earlyPrice law hk hr re fit (earlyMark law hk hr (by omega)) hit
  exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1⟩

theorem separated (law : IsPSet L) (hk : 12 ≤ k) (fit : e < k)
    (ha : 1 ≤ a) (right : a+n ≤ e) :
    3*total (fee L k e) a n ≤ n+2+(if a=1 then 1 else 0) := by
  let c : ℕ → ℕ := fun j => if a=1 ∧ j>1 then 1 else 0
  have h : Spacing.Shift (fee L k e) c a n 3 (if a=1 then 1 else 0) := by
    constructor
    · intro r lo hi pay
      have base := single L k e r
      refine ⟨by omega,?_⟩
      unfold c
      split <;> split <;> omega
    intro r s lo lt hi _ pay due
    have q := quote law hk (by omega) (by omega) fit pay
    have t := quote law hk (by omega) (by omega) fit due
    have gap : s ≠ r+1 := fun eq => t.2.1 (eq.symm ▸ q.2.2.1)
    by_cases next : s=r+2
    · have small : s < cutoff k := by
        by_contra! big
        exact t.2.2.2 big (by rw [show s-1=r+1 by omega]; exact q.2.2.1)
      unfold cutoff at small
      unfold c
      split <;> split <;> omega
    unfold c
    split <;> split <;> omega
  have q := Spacing.count h (by omega)
  omega

theorem inside (law : IsPSet L) (hk : 12 ≤ k) (dv : k%3 ≠ 0)
    (lo : 17 ≤ a) (hi : a+19 ≤ width k) (sized : j+n ≤ 18)
    (stop : a+j+n+2 ≤ e) (fit : e < k) :
    total (fee L k e) (a+j) n ≤ 4 := by
  have R := rules (temperature law) (strip dv lo hi)
  have cap := eighteen (read L k a) R
  have hold : total (fee L k e) (a+j) n ≤ total (pulse (read L k a)) j n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have prev := ih (by omega) (by omega)
      rw [total,total, Nat.add_assoc a j n]
      apply Nat.add_le_add prev
      by_cases used : 0 < fee L k e (a+(j+n))
      · have yes := paidStep law hk (by omega : 1 ≤ a) (by omega) fit used
        rw [pulse,if_pos yes]
        exact single _ _ _ _
      omega
  have h := splitCost (c:=pulse (read L k a)) (a:=0) (l:=j) (h:=j+n) (by omega)
  rw [Nat.zero_add,Nat.add_sub_cancel_left] at h
  have q := mono (c:=pulse (read L k a)) (a:=0) sized
  omega

theorem core (law : IsPSet L) (hk : 12 ≤ k) (dv : k%3 ≠ 0)
    (lo : 17 ≤ a) (long : 36 ≤ width k) (hi : a+n+2 ≤ width k)
    (stop : a+n+2 ≤ e) (fit : e < k) :
    9*total (fee L k e) a n ≤ 2*n+16 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 18
    · let b := min a (width k-19)
      have lb : 17 ≤ b := by unfold b;omega
      have q := inside law hk dv lb (by unfold b;omega)
        (j:=a-b) (n:=n) (by unfold b;omega) (by unfold b;omega) fit
      rw [Nat.add_sub_of_le (by unfold b;omega : b≤a)] at q
      have t := separated law hk fit (by omega : 1≤a) (by omega : a+n≤e)
      rw [if_neg (by omega : a≠1)] at t
      omega
    have m := ih (n-18) (by omega) (by omega) (by omega)
    have q := inside law hk dv (by omega : 17≤a+(n-18)) (by omega)
      (j:=0) (n:=18) (by omega) (by omega) fit
    rw [Nat.add_zero] at q
    rw [splitCost (l:=n-18) (by omega),show n-(n-18)=18 by omega]
    omega

end
end BCert.Counterflow
open BCert.Counterflow
#print axioms quote
#print axioms separated
#print axioms inside
#print axioms core
