import OpeningGame
import RunDiscount

/-!
Translate the row above to the earlier time q = floor(k/3). Even
when its basic read time is q+1, the part we use has already settled.
The first edges of the new word also need an upper rise.
-/
namespace BCert.Row12.Horizon
open Classical BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Powers BCert.Row12.Warm
noncomputable section
variable {L : Set Pos} {k r s a e : ℕ}

def earlyLower (L : Set Pos) (k : ℕ) : Word := Travel.sample L k (k/3)
def earlyUpper (L : Set Pos) (k : ℕ) : Word :=
  fun r => r+2*(k/3)<k-1 ∧ Travel.sample L (k-1) (k/3) (r+2*(k/3))

def earlyFill (L : Set Pos) (k : ℕ) : Word :=
  setAt (Early.board L) (2*k) (fastTime k)

theorem earlyCarried (law : IsPSet L) (hk : 12 ≤ k) :
    carried L k = earlyUpper L k := by
  funext r
  unfold carried earlyUpper
  apply propext
  apply and_congr_right
  intro fit
  by_cases same : (k-1)/3=k/3
  · have q := suffix_agreement law (by omega : 12 ≤ k-1) fit (by omega)
    rwa [same] at q
  rw [←fast_read law (by omega : 8 ≤ k-1),
    show fastTime (k-1)=2*(k/3) by unfold fastTime; omega]
  rfl

theorem earlyBeam (law : IsPSet L) (hk : 12 ≤ k) :
    beam (Early.board L) (2*k) (fastTime k) = earlyUpper L k :=
  (carry_read law hk).trans (earlyCarried law hk)

theorem earlyUpdate (law : IsPSet L) (hk : 12 ≤ k) (hr : 1 ≤ r) (fit : r < k) :
    Ends.atHeap L k r ↔ earlyLower L k r ∨ earlyFill L k r ∨
      nextAt (Early.board L) (2*k) (fastTime k) r := by
  have h := (zone law hk).update (Early.laws law) hr (by omega)
  rw [fast_read law (by omega),old_read] at h
  exact h

theorem earlyLit (law : IsPSet L) (hk : 12 ≤ k) (hr : 1 ≤ r) (fit : r < k)
    (on : earlyFill L k r) : earlyUpper L k r := by
  rw [←earlyBeam law hk]
  exact (zone law hk).lit (Early.laws law) hr (by omega) on

theorem earlyStart (law : IsPSet L) (hk : 12 ≤ k) (hr : 1 ≤ r) (fit : r+1 < k)
    (off : ¬Ends.atHeap L k r) (on : Ends.atHeap L k (r+1))
    (old : ¬earlyLower L k (r+1)) :
    earlyFill L k (r+1) ∧ ¬earlyUpper L k r ∧ earlyUpper L k (r+1) := by
  have q := zone law hk
  have no : ¬earlyFill L k r := fun p =>
    off ((earlyUpdate law hk hr (by omega)).mpr (.inr (.inl p)))
  have new : earlyFill L k (r+1) := by
    rcases ((earlyUpdate law hk (by omega) fit).mp on).resolve_left old with h|side
    · exact h
    have t := (q.left (Early.laws law) (by omega) (by omega) side).2.1
    rw [Nat.add_sub_cancel] at t
    exact (no t).elim
  refine ⟨new,?_,earlyLit law hk (by omega) fit new⟩
  have signal := q.fresh (Early.laws law) (r:=r+1) (by omega) (by omega) new
    (by rwa [Nat.add_sub_cancel])
  rw [Nat.add_sub_cancel] at signal
  rw [←earlyBeam law hk]
  exact fun u => q.exclude (Early.laws law) hr (by omega) u signal

theorem earlySpread (law : IsPSet L) (hk : 12 ≤ k)
    (hr : 1 ≤ r) (le : r ≤ s) (fit : s < k) (start : earlyFill L k r)
    (path : ∀ p, r ≤ p → p ≤ s → earlyUpper L k p) : earlyFill L k s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases same : r=s+1
    · exact same ▸ start
    have prev := ih (by omega) (by omega) (fun p lo hi => path p lo (by omega))
    apply (zone law hk).extend (Early.laws law) (r:=s) (by omega) (by omega) prev
    rw [earlyBeam law hk]
    exact path (s+1) le le_rfl

/-- A guaranteed upper run meeting the old lower word, even on the
first site after the upper run, cannot produce a wholly new run. -/
theorem earlyTouch (law : IsPSet L) (hk : 12 ≤ k) (hr : 1 ≤ r) (fit : e < k)
    (start : earlyFill L k r)
    (meet : touches (earlyLower L k) (earlyUpper L k) e r) :
    touches (earlyLower L k) (Ends.atHeap L k) e r := by
  obtain ⟨j,lo,hi,old,path⟩ := meet
  refine ⟨j,lo,hi,old,?_⟩
  intro p l h
  apply (earlyUpdate law hk (by omega) (by omega)).mpr
  exact .inr (.inl (earlySpread law hk hr l (by omega) start
    (fun s a b => path s a (by omega))))

end
end BCert.Row12.Horizon
open BCert.Row12.Horizon
#print axioms earlyCarried
#print axioms earlyBeam
#print axioms earlyUpdate
#print axioms earlyLit
#print axioms earlyStart
#print axioms earlySpread
#print axioms earlyTouch
