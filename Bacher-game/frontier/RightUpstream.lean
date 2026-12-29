import RightStart
import RightAnswer

/-! Filtering the left boundary removes the cost proportional to
elapsed time. Every term in the resulting bound is an earlier
answer or a predicate on a single preceding physical row. -/
namespace BCert.RightFlow
open Window Window.Directed Window.Runs Row12 Row12.Warm Row12.Powers
open Row12.Crossing Second.Gap
noncomputable section
variable {L : Set Pos} {k a n s t T : Nat}

def firstEvent (L : Set Pos) (k a t : Nat) :=
  odd (field L) (2*k) (mid k t a) ∧
  Second.Falling.boundary (field L) (2*k) (mid k t a)

/-- At most one unit per edge and one at the first site per step.
The input from the target row is restricted to time s. -/
def estimate (L : Set Pos) (k a n T s : Nat) :=
  seed (word L k a) (prior L k a) n T s +
  total (fun t => bit (firstEvent L k a t)) s (T-s) +
  events (prior L k a) (test L k a) n T s

theorem first_event (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (lo : 1 ≤ a) (hi : a < k)
    (cur : word L k a (t+1) 0) (prev : ¬word L k a t 0)
    (q : (test L k a t).safe 0) : firstEvent L k a t := by
  have g : ((mid k t a-2)/(2*k))%2=1 := by
    rw [mid,show 2*k*(2*t+1)+2*a-2=2*k*(2*t+1)+(2*a-2) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  refine ⟨q,?_⟩
  by_contra bad
  have z := Second.Falling.leading (secondLaws law) (band_ok hk ht lo hi) g
  rw [out_eq,old_eq] at z
  exact prev (z cur q bad)

theorem directed (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (hs : 1 ≤ s) (top : s ≤ T) :
    changes (Travel.sample L k T) a n + bit (word L k a T 0) +
      2 * tally unused (word L k a) (prior L k a) (test L k a) n T s ≤
    2 * estimate L k a n T s + bit (word L k a T n) := by
  have ok := true_flow (T:=T) law hk ha fit hs
  have z := filtered (firstEvent L k a) ok
    (fun _ l _ => first_event law hk (hs.trans l) ha (by omega))
  have a0 := start_bound (word L k a) (prior L k a) n T s
  have eq := exact_count (word L k a) (prior L k a) (test L k a) n top
  rw [←shift,drop_formula,Nat.zero_add]
  unfold estimate
  omega

theorem terminal (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (hs : 1 ≤ s) (top : s ≤ Early.horizon k) :
    changes (Ends.atHeap L k) a n ≤ 2 * estimate L k a n (Early.horizon k) s + 1 := by
  have h := directed law hk ha fit hs top
  have e : bit (word L k a (Early.horizon k) n) ≤ 1 := by
    unfold bit
    split <;> decide
  rw [heap_sample]
  omega

#print axioms first_event
#print axioms directed
#print axioms terminal
end
end BCert.RightFlow
