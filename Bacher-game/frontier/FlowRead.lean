import FlowMarks
import FastGuard

/-! Forcing bits in the sample *before* the last update. -/
namespace BCert.Row12.Neighbors
open Horizon Powers Progression
variable {L : Set Pos} {k n r s t : ℕ}

theorem bottom (law : IsPSet L) (dry : Dry L n) (hn : 6 ≤ n) (mk : Lower n r) :
    Ends.atHeap L (2*n+1) r ↔ r%2=0 :=
  (Early.fast_probe law (by omega) mk.1.1).trans (lower law dry mk)

theorem above (law : IsPSet L) (dry : Dry L n) (hn : 6 ≤ n) (mk : Upper n t)
    (eq : s+2*((2*n+1)/3)=2*t) :
    earlyUpper L (2*n+1) s ↔ t%2=0 := by
  rw [← earlyCarried law (by omega),carried,eq,Nat.add_sub_cancel]
  have lo := mk.1.1
  have hi := mk.1.2.1
  rw [and_iff_right (by omega : 2*t<2*n)]
  exact (Early.fast_probe law (by omega) (by omega)).trans (upper law dry mk)

theorem dark (law : IsPSet L) (dry : Dry L n) (hn : 6 ≤ n) (mk : Lower n r)
    (odd : r%2=1) : ¬earlyLower L (2*n+1) r := by
  intro on
  have bit := (bottom law dry hn mk).mp
    (fast_mono law (by omega) mk.1.1 mk.1.2.1 on)
  omega

theorem alone (law : IsPSet L) (hk : 12≤k) (lo : 4≤r) (fit : r<k)
    (final : Ends.atHeap L k r) (old : ¬earlyLower L k r) :
    earlyFill L k r ∧ earlyUpper L k r := by
  rcases ((earlyUpdate law hk (by omega) fit).mp final).resolve_left old with h|h
  · exact ⟨h,earlyLit law hk (by omega) fit h⟩
  have := (sideOnly law hk (by omega) fit h).2.1
  have := (cutoff_range k).2.1
  omega

theorem shield (law : IsPSet L) (hk : 12≤k) (lo : 5≤r) (fit : r<k)
    (final : Ends.atHeap L k r) (old : ¬earlyLower L k r)
    (prev : ¬Ends.atHeap L k (r-1)) : ¬earlyUpper L k (r-2) := by
  have fill := (alone law hk (by omega) fit final old).1
  have cut := (cutoff_range k).2.1
  have off : ¬earlyFill L k (r-1) := fun h =>
    prev ((earlyUpdate law hk (by omega) (by omega)).mpr (.inr (.inl h)))
  exact earlyMark (r:=r-1) law hk (by omega) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : 1≤r)]) off (by omega)

def signal (n r : ℕ) : Prop :=
  let t := (2*n+1)/3+r/2
  r%4=0 ∧ Lower n r ∧ (Upper n t ∨ (Lower n (r-1) ∧ Upper n (t-1)))

/-- A joint arithmetic test for a one in the earlier sample. -/
theorem bright (law : IsPSet L) (dry : Dry L n) (hn : 6 ≤ n) (lo : 5≤r)
    (phase : ((2*n+1)/3)%2=1) (hit : signal n r) : earlyLower L (2*n+1) r := by
  obtain ⟨div,mk,pay⟩ := hit
  have fit := mk.1.2.1
  have f := (bottom law dry hn mk).mpr (by omega)
  by_contra old
  rcases pay with g|⟨left,g⟩
  · have u := (alone law (by omega) (by omega) fit f old).2
    have := (above law dry hn g (s:=r) (by omega)).mp u
    omega
  have off : ¬Ends.atHeap L (2*n+1) (r-1) :=
    fun h => by have := (bottom law dry hn left).mp h;omega
  apply shield law (by omega) lo fit f old off
  exact (above law dry hn g (by omega)).mpr (by omega)

#print axioms bottom
#print axioms above
#print axioms dark
#print axioms alone
#print axioms shield
#print axioms bright
end BCert.Row12.Neighbors
