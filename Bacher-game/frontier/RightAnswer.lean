import RightEnvelope
import RightGame

namespace BCert.RightFlow
open Window Window.Directed Window.Runs Row12 Row12.Warm Row12.Powers
variable {L : Set Pos} {k a n s T : Nat}

theorem shift (L : Set Pos) (k a n t : Nat) :
    changes (word L k a t) 0 n = changes (Travel.sample L k t) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold changes at *
    rw [total,total,ih,Nat.zero_add]
    rfl

theorem measured (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (hs : 1 ≤ s) (top : s ≤ T) :
    let w := word L k a
    let b := prior L k a
    let d := test L k a
    changes (Travel.sample L k T) a n + bit (w T 0) + 2 * tally unused w b d n T s ≤
      2 * (count w b n T s + tally price w b d n T s) + bit (w T n) := by
  rw [←shift]
  exact signed_variation (true_flow law hk ha fit hs) top

/-- Exact signed identity. Each creation is a new unit in the running
count. Each loss counts an unused unit of supply. -/
theorem account (L : Set Pos) (k a n : Nat) (top : s ≤ Early.horizon k) :
    let w := word L k a
    let b := prior L k a
    let d := test L k a
    let T := Early.horizon k
    changes (Ends.atHeap L k) a n + bit (Ends.atHeap L k a) + 2 * tally unused w b d n T s =
      2 * (count w b n T s + tally newCount w b d n T s) + bit (Ends.atHeap L k (a+n)) := by
  dsimp only
  have eq := exact_count (word L k a) (prior L k a) (test L k a) n top
  have h := drop_formula (word L k a (Early.horizon k)) 0 n
  rw [Nat.zero_add] at h
  rw [heap_sample,←shift]
  change changes _ 0 n + bit (word L k a (Early.horizon k) 0) + _ =
    _ + bit (word L k a (Early.horizon k) n)
  omega

theorem ordinary_bound (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (hs : 1 ≤ s) (top : s ≤ Early.horizon k) :
    let w := word L k a
    let b := prior L k a
    let d := test L k a
    let T := Early.horizon k
    changes (Ends.atHeap L k) a n + bit (w T 0) + 2 * tally unused w b d n T s ≤
      2 * (count w b n T s + tally price w b d n T s) + bit (w T n) := by
  rw [heap_sample]
  exact measured law hk ha fit hs top

/-- All input bits in this upper bound come from time s or from
the preceding physical row. No terminal bit needs to be known. -/
theorem earlier_only (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (hs : 1 ≤ s) (top : s ≤ Early.horizon k) :
    let w := word L k a
    let b := prior L k a
    let d := test L k a
    let T := Early.horizon k
    changes (Ends.atHeap L k) a n + bit (w s 0) ≤
      2 * (seed w b n T s + events b d n T s) + (T-s) + 1 := by
  dsimp only
  rw [heap_sample,←shift]
  have h := raw _ _ _ n _ _ top (true_flow law hk ha fit hs)
  have h' := few_boundary (word L k a) s _ top
  have low : bit (word L k a (Early.horizon k) n) ≤ 1 := by
    unfold bit
    split <;> decide
  omega

#print axioms measured
#print axioms account
#print axioms ordinary_bound
#print axioms earlier_only
end BCert.RightFlow
