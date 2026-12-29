import HeapCorner
import HeapTriangle
import FastSeed

/-! Small-index inputs to the triangular induction. The two finite inputs
are read from the already checked warm table, as in FastSeed. -/
namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

theorem short (law : IsPSet L) (hi : i ≤ 13) (oi : i%2=1) (hj : 2*i ≤ j) :
    (E L i j ↔ j%2=1) ∧ (D L i j ↔ j%2=1) ∧ ¬H L i j := by
  simpa only [Phase,if_pos oi] using Early.shortOdd law hi oi hj

theorem first (law : IsPSet L) (hj : 2 ≤ j) :
    (E L 1 j ↔ j%2=1) ∧ (D L 1 j ↔ j%2=1) ∧ ¬H L 1 j :=
  short law (by decide) (by decide) hj

theorem third (law : IsPSet L) (hj : 6 ≤ j) :
    (E L 3 j ↔ j%2=1) ∧ (D L 3 j ↔ j%2=1) ∧ ¬H L 3 j :=
  short law (by decide) (by decide) hj

private theorem entry (law : IsPSet L) {x y : ℕ} (px : 0 < x) (py : 0 < y)
    (small : x ≤ 28) (bound : y ≤ 220) :
    P L x y ↔ BCert.Warm.bit x y = true :=
  (Warm.nonzero L px py).symm.trans
    (BCert.Warm.exactBit (Warm.laws law) x y (by omega) bound (.inl small))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem tiny (law : IsPSet L) : E L 2 4 ∧ H L 3 4 := by
  unfold E H
  rw [entry law (by decide) (by decide) (by decide) (by decide),
      entry law (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem fourth (law : IsPSet L) (hj : 6 ≤ j) (odd : j%2=1) : ¬E L 4 j :=
  fun h => ((edgeE law (by decide : 2 ≤ 4) (by omega : 4 < j)).mp h).1
    ((third law hj).1.mpr odd)

theorem second (law : IsPSet L) (hj : 4 ≤ j) :
    (E L 2 j ↔ j%4=0) ∧ (H L 2 j ↔ j%4=2) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases odd : j%2=1
    · have o := first law (by omega : 2 ≤ j)
      exact ⟨iff_of_false (fun h => ((edgeE law (by decide : 2 ≤ 2) (by omega : 2 < j)).mp h).1
          (o.1.mpr odd)) (by omega),
        iff_of_false (fun h => ((edgeH law (by decide : 2 ≤ 2) (by omega : 2 ≤ j)).mp h).2.1
          (o.2.1.mpr odd)) (by omega)⟩
    by_cases four : j=4
    · subst j
      exact ⟨iff_of_true (tiny law).1 (by decide),
        iff_of_false (fun h => ((edgeH law (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)).mp h).2.2.2.2
          (tiny law).1) (by decide)⟩
    have row := first law (by omega : 2 ≤ j)
    have p := ih (j-1) (by omega) (by omega)
    have lag := ih (j-2) (by omega) (by omega)
    have ex : E L 2 j ↔ j%4=0 := by
      rw [stepE law (by decide) (by omega),show (2:ℕ)-1=1 by decide,
        row.1,p.1,lag.1,p.2]
      omega
    refine ⟨ex,?_⟩
    rw [edgeH law (by decide) (by omega),show (2:ℕ)-1=1 by decide,
        row.2.1,iff_true_intro row.2.2,p.2,ex,true_and]
    omega

#print axioms short
#print axioms first
#print axioms third
#print axioms tiny
#print axioms fourth
#print axioms second

end BCert.Row12.Triangle
