import OpeningGame
import PulseBound

namespace BCert.Row12.Powers
open BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Warm BCert.Row12.Travel Progression

variable {L : Set Pos} {k a n r s u : ℕ}

theorem third_zone (law : IsPSet L) (hk : 12≤k) (div : k%3=0) :
    BCert.Advance.Fast.Third (Early.board L) (2*k) (fastTime k) := by
  refine ⟨back_zone law hk,by unfold fastTime;omega,?_⟩
  intro j high
  apply Faster.even law (by omega) (by omega)
  rw [show 2*k-2-1=2*k-3 by omega,
      show Advance.Fast.count (2*k-3)=fastTime k-2 by unfold Advance.Fast.count fastTime;omega]
  have z : 3*fastTime k=2*k+6 := by unfold fastTime;omega
  have g := (zone law hk).size
  rw [Nat.mul_sub,Nat.mul_one] at g
  rw [Nat.mul_sub] at high
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
  omega

def extraBit (L : Set Pos) (k : ℕ) : Word :=
  fun r => P L (4*k) (4*(2*k*(k/3)+k+r)-1)

theorem mixed_read (L : Set Pos) (k : ℕ) (hk : 12≤k) :
    setAt (Early.board L) (2*k) (fastTime k) = extraBit L k := by
  funext r
  change P L (2*(2*k)) (2*(site (2*k) (fastTime k) r-1)+1) =
    P L (4*k) (4*(2*k*(k/3)+k+r)-1)
  unfold site
  rw [show fastTime k-1=2*(k/3)+1 by unfold fastTime;omega,
    Nat.mul_add,Nat.mul_one, ← Nat.mul_assoc (2*k) 2,
    Nat.mul_right_comm (2*k) 2 (k/3)]
  congr 1 <;> omega

theorem single_fill (law : IsPSet L) (hk : 12≤k) (div : k%3=0) (hr : 1≤r) (fit : r<k) :
    Ends.atHeap L k r ↔ Travel.sample L k (k/3) r ∨ extraBit L k r := by
  rw [← fast_read law (by omega : 8≤k), ←old_read,←mixed_read _ _ hk]
  exact (third_zone law hk div).clean (Early.laws law) hr (by omega)

theorem after_first (law : IsPSet L) (hk : 12≤k) (div : k%3=0)
    (hs : 1 ≤ s) (lt : s < u) (le : u≤r) (fit : r<k)
    (yes : carried L k s) (no : ¬carried L k u) :
    Ends.atHeap L k r ↔ Travel.sample L k (k/3) r := by
  rw [← fast_read law (by omega : 8≤k), ←old_read]
  rw [← carry_read law hk] at yes no
  exact (third_zone law hk div).entry (Early.laws law) hs lt le (by omega) yes no

theorem only_first (law : IsPSet L) (hk : 12≤k) (div : k%3=0)
    (hs : 1 ≤ s) (lo : s ≤ u) (le : u≤r) (fit : r<k)
    (yes : carried L k s) (active : extraBit L k r) : extraBit L k u := by
  rw [← carry_read law hk] at yes
  rw [← mixed_read _ _ hk] at active ⊢
  exact (third_zone law hk div).rewind (Early.laws law) hs lo le (by omega) yes active

theorem pulse_cost (law : IsPSet L) (hk : 12≤k) (div : k%3=0)
    (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) + bit (extraBit L k a) +
      bit (extraBit L k (a+n)) ≤ changes (Travel.sample L k (k/3)) a n + 2 := by
  rw [← sameCount, ← fast_read law (by omega : 8≤k),← old_read,← mixed_read _ _ hk]
  exact (third_zone law hk div).two (Early.laws law) ha (by omega)

theorem pulse_total (law : IsPSet L) (hk : 12≤k) (div : k%3=0) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) ≤ changes (Travel.sample L k (k/3)) 1 (k-2) + 2 := by
  have u := pulse_cost law hk div (by omega : 1≤1) (by omega : 1+(k-2)<k)
  rw [show k-1=1+(k-2) by omega]
  omega

#print axioms third_zone
#print axioms mixed_read
#print axioms single_fill
#print axioms after_first
#print axioms only_first
#print axioms pulse_cost
#print axioms pulse_total
end BCert.Row12.Powers
