import FastTouch

/-! Include the preceding upper zero whenever the FastGame double-zero
test applies. A possible side entry at the left endpoint has an explicit
cost. It cannot occur at site 1 or from the residue cutoff onward. -/
namespace BCert.Row12.Horizon
open Classical BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Powers BCert.Row12.Warm
noncomputable section
variable {L : Set Pos} {k r a e : ℕ} {g : Word}

def earlyGuard (L : Set Pos) (k : ℕ) : Word :=
  fun r => cutoff k ≤ r → ¬earlyUpper L k (r-1)

/-- A side entry at a is possible only after an upper drop. Even then
it cannot create a new run if either of the first two old sites is on. -/
def sideRisk (L : Set Pos) (k e a : ℕ) :=
  bit (2 ≤ a ∧ a < cutoff k ∧ earlyUpper L k (a-1) ∧ ¬earlyUpper L k a ∧
    ¬earlyLower L k a ∧ (a < e → ¬earlyLower L k (a+1)))

theorem sideOnly (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (fit : a < k)
    (side : nextAt (Early.board L) (2*k) (fastTime k) a) :
    2 ≤ a ∧ a < cutoff k ∧ earlyUpper L k (a-1) ∧ ¬earlyUpper L k a := by
  have q := zone law hk
  have ⟨lo,left,no⟩ := q.left (Early.laws law) ha (by omega) side
  refine ⟨lo,?_,earlyLit law hk (by omega) (by omega) left,?_⟩
  · by_contra bad
    have t := (cutoff_range k).2.2
    exact (back_zone law hk).noSpill (Early.laws law) (by omega) (by omega) side
  · intro on
    rw [←earlyBeam law hk] at on
    have more : beam (Early.board L) (2*k) (fastTime k) (a-1+1) := by
      rwa [Nat.sub_add_cancel ha]
    have hit := q.extend (Early.laws law) (r:=a-1) (by omega) (by omega) left more
    rw [Nat.sub_add_cancel ha] at hit
    exact no hit

theorem earlyHead (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (lo : a ≤ e)
    (fit : e < k) :
    novel (earlyLower L k) (Ends.atHeap L k) e a ≤
      novel (earlyLower L k) (earlyUpper L k) e a + sideRisk L k e a := by
  unfold novel bit
  split
  · rename_i hit
    have no : ¬earlyLower L k a :=
      fun one => hit.2 ((touchStep lo).mpr (.inl one))
    rcases ((earlyUpdate law hk ha (by omega)).mp hit.1).resolve_left no with on|side
    · have high := earlyLit law hk ha (by omega) on
      have dark : ¬touches (earlyLower L k) (earlyUpper L k) e a :=
        fun meet => hit.2 (earlyTouch law hk ha fit on meet)
      rw [if_pos ⟨high,dark⟩]
      omega
    have ⟨yes,small,west,off⟩ := sideOnly law hk ha (by omega) side
    have after : a < e → ¬earlyLower L k (a+1) := by
      intro room one
      exact hit.2 ((touchStep lo).mpr (.inr ⟨hit.1,(touchStep room).mpr (.inl one)⟩))
    have risk : sideRisk L k e a = 1 := if_pos ⟨yes,small,west,off,no,after⟩
    omega
  omega

theorem earlyMark (law : IsPSet L) (hk : 12 ≤ k) (hr : 1 ≤ r) (fit : r+1 < k)
    (on : earlyFill L k (r+1)) (off : ¬earlyFill L k r) : earlyGuard L k r := by
  intro cut
  have t := (cutoff_range k).2.2
  have opening := (back_zone law hk).start (Early.laws law) (r:=r+1)
    (by omega) (by omega) on (by rwa [Nat.add_sub_cancel])
  rw [earlyBeam law hk] at opening
  rw [←show r+1-2=r-1 by omega]
  exact opening.1

/-- An arbitrary additional condition verified for actual fill starts
can be combined with the old lower run and upper rise tests. -/
theorem earlyPrice (law : IsPSet L) (hk : 12 ≤ k) (hr : 1 ≤ r) (re : r < e) (fit : e < k)
    (gate : earlyFill L k (r+1) → ¬earlyFill L k r → g r)
    (pos : 0 < novelRise (earlyLower L k) (Ends.atHeap L k) e r) :
    r < width k ∧ ¬earlyUpper L k r ∧ earlyUpper L k (r+1) ∧
      validRise (earlyLower L k) (earlyUpper L k) g e r := by
  have hit : ¬Ends.atHeap L k r ∧ Ends.atHeap L k (r+1) ∧
      ¬touches (earlyLower L k) (Ends.atHeap L k) e (r+1) := by
    unfold novelRise bit at pos
    split at pos
    · assumption
    omega
  have old : ¬earlyLower L k (r+1) := fun v => hit.2.2 ((touchStep re).mpr (.inl v))
  have ⟨on,left,right⟩ := earlyStart law hk hr (by omega) hit.1 hit.2.1 old
  have no := fun t => hit.1 ((earlyUpdate law hk hr (by omega)).mpr t)
  refine ⟨?_,left,right,gate on (fun t => no (.inr (.inl t))),fun t => no (.inl t),?_⟩
  · have higher := right.1
    unfold width fastTime
    omega
  exact fun t => hit.2.2 (earlyTouch law hk (by omega) fit on t)

end
end BCert.Row12.Horizon
open BCert.Row12.Horizon
#print axioms sideOnly
#print axioms earlyHead
#print axioms earlyMark
#print axioms earlyPrice
