import FastRates
import RunOverlayMax

/-!
Connect the sharp comparison problem to the actual game.
Only the relaxed binary problem has a guaranteed maximizer.
-/
namespace BCert.Row12.Horizon
open Classical BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Powers BCert.Row12.Warm
noncomputable section
variable {L : Set Pos} {k : ℕ}

theorem gameOverlay (law : IsPSet L) (hk : 12 ≤ k) :
    Overlay (earlyLower L k) (earlyUpper L k) (earlyGuard L k)
      (earlyFill L k) (Ends.atHeap L k) 1 (1+(k-2)) := by
  have q := zone law hk
  refine ⟨⟨fun _ lo hi => earlyLit law hk lo (by omega),?_,?_⟩,
    fun _ lo hi => fast_mono law hk lo (by omega),?_,?_,?_⟩
  · intro r lo hi on next
    apply q.extend (Early.laws law) (r:=r) (by omega) (by omega) on
    rw [earlyBeam law hk]
    exact next
  · intro r lo hi off on
    refine ⟨?_,earlyMark law hk lo (by omega) on off⟩
    have d := q.fresh (Early.laws law) (r:=r+1) (by omega) (by omega) on
      (by rwa [Nat.add_sub_cancel])
    rw [Nat.add_sub_cancel] at d
    rw [←earlyBeam law hk]
    exact fun u => q.exclude (Early.laws law) lo (by omega) u d
  · exact fun r lo hi on => (earlyUpdate law hk lo (by omega)).mpr (.inr (.inl on))
  · intro h
    rcases (earlyUpdate law hk (by omega : 1≤1) (by omega)).mp h with old|on|side
    · exact Or.inl old
    · exact Or.inr on
    have bad := (sideOnly law hk (by omega) (by omega) side).1
    omega
  intro r lo hi h
  rcases (earlyUpdate law hk (by omega) (by omega)).mp h with old|on|side
  · exact Or.inl old
  · exact Or.inr (Or.inl on)
  have prev := (q.left (Early.laws law) (by omega) (by omega) side).2.1
  rw [Nat.add_sub_cancel] at prev
  exact Or.inr (Or.inr prev)

def twoWord (L : Set Pos) (k : ℕ) :=
  price (earlyLower L k) (earlyUpper L k) (earlyGuard L k) 1 (k-2)

def extremal (L : Set Pos) (k : ℕ) :=
  worst (earlyLower L k) (earlyUpper L k) (earlyGuard L k) 1 (1+(k-2))

theorem compare_signed (law : IsPSet L) (hk : 12 ≤ k) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) +
      mergeSaving (earlyLower L k) (Ends.atHeap L k) 1 (k-2) ≤ twoWord L k := by
  have h := (gameOverlay law hk).bill
  rw [sameCount,show 1+(k-2)=k-1 by omega] at h
  unfold mergeSaving twoWord
  rw [show 1+(k-2)=k-1 by omega]
  omega

theorem compare_exact (law : IsPSet L) (hk : 12 ≤ k) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) ≤ changes (extremal L k) 1 (k-2) ∧
    changes (extremal L k) 1 (k-2) = twoWord L k := by
  have p : ¬earlyUpper L k (1+(k-2)) := by
    unfold earlyUpper
    omega
  have x : changes (extremal L k) 1 (k-2) = twoWord L k :=
    price_exact _ _ p
  have h := compare_signed law hk
  omega

#print axioms gameOverlay
#print axioms compare_signed
#print axioms compare_exact
end
end BCert.Row12.Horizon
