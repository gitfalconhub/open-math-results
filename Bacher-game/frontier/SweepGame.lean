import SweepCells
import FastGuard
import ThirdGame

/-! The local hypotheses for the five-state test follow from the game. -/
namespace BCert.Sweep.Play
open BCert.Window Box Row12 Row12.Powers Row12.Horizon Row12.Progression
open scoped Classical
variable {L : Set Pos} {k a n r M : ℕ} {f : Word}

theorem block (law : IsPSet L) (hk : 12 ≤ k) (lo : 4≤r) (fit : r+2<k)
    (off : ¬ Ends.atHeap L k (r+1)) (right : earlyFill L k (r+2)) :
    ¬ earlyUpper L k r := by
  have empty : ¬earlyFill L k (r+1) := fun h =>
    off ((earlyUpdate law hk (by omega) (by omega)).mpr (.inr (.inl h)))
  have ub := (cutoff_range k).2.1
  have h := earlyMark (r:=r+1) law hk (by omega) fit right empty (by omega)
  rwa [Nat.add_sub_cancel] at h

theorem meet (law : IsPSet L) (hk : 12 ≤ k) (lo : 4≤r) (fit : r<k)
    (final : Ends.atHeap L k r) : earlyFill L k r ∨ earlyLower L k r := by
  rcases (earlyUpdate law hk (by omega) fit).mp final with h|h|h
  · exact Or.inr h
  · exact Or.inl h
  have := (sideOnly law hk (by omega) fit h).2.1
  have := (cutoff_range k).2.1
  omega

theorem ok (law : IsPSet L) (hk : 12 ≤ k) (lo : 4≤a) (even : a%2=0)
    (fit : a+2*n<k)
    (force : ∀ r, a<r → r≤a+2*n → f r → (Ends.atHeap L k r ↔ r%2=0)) :
    compatible a n f (earlyFill L k) (earlyLower L k) := by
  intro i lt
  have off (z : f (a+2*i+1)) : ¬Ends.atHeap L k (a+2*i+1) :=
    fun h => by have := (force _ (by omega) (by omega) z).mp h;omega
  refine ⟨fun z v => off z (fast_mono law hk (by omega) (by omega) v),?_⟩
  simp only [Solo.valid,tests,visible,bit,decide_eq_true_eq]
  refine ⟨fun d => meet law hk (by omega) (by omega)
    ((force _ (by omega) (by omega) d).mpr (by omega)),?_⟩
  intro z left right
  rw [show a+2*(i+1)=a+2*i+2 by omega] at right
  exact block law hk (by omega) (by omega) (off z) right
    (earlyLit law hk (by omega) (by omega) left)

theorem earlier (law : IsPSet L) (hk : 12 ≤ k) (odd : k%2=1)
    (miss : ¬UnitRows.Partner k) (lo : 4≤a) (even : a%2=0) (fit : a+2*n<k)
    (freq : Frequent (depth 11 2 10 M) (depth 11 2 10 M) n ZeroTag
      (tests (EvenInverse k) a)) :
    2*M*n ≤ (11*M+1)*changes (Travel.sample L k (k/3)) a (2*n) := by
  have force (r : ℕ) (l : a<r) (h : r≤a+2*n) (m : EvenInverse k r) :=
    parity law odd (by omega) miss (by omega) (by omega) m
  exact plain_rate _ _ _ (ok law hk lo even fit force) freq

#print axioms block
#print axioms meet
#print axioms ok
#print axioms earlier
end BCert.Sweep.Play
