import FastGuard

/-!
A signed inequality at the unconditional FastGame horizon. The two
sample words are read at exactly the same time floor(k/3), including
the residue for which the upper word's basic read time is smaller.
-/
namespace BCert.Row12.Horizon
open Classical BCert.Window BCert.Window.Runs
open BCert.Row12.Powers BCert.Row12.Warm
noncomputable section
variable {L : Set Pos} {k a n m : ℕ} {g : Word}

def mergeSaving (v w : Word) (a n : ℕ) :=
  bit (w (a+n) ∧ ¬v (a+n)) + joined v w (a+n) a + 2*total (mergedGap v w (a+n)) a n

def earlySaving (L : Set Pos) (k : ℕ) (g : Word) (a n m : ℕ) :=
  omitHead (earlyLower L k) (earlyUpper L k) (a+n) a +
    2*total (omitRise (earlyLower L k) (earlyUpper L k) g (a+n)) a m

theorem earlyWindow (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (clip : m ≤ n) (stop : a+n ≤ a+m ∨ width k ≤ a+m)
    (gate : ∀ r, a ≤ r → r < a+n → earlyFill L k (r+1) → ¬earlyFill L k r → g r) :
    Ends.edges (Ends.atHeap L k) a (a+n) +
      mergeSaving (earlyLower L k) (Ends.atHeap L k) a n +
      earlySaving L k g a n m ≤
    changes (earlyLower L k) a n + changes (earlyUpper L k) a m +
      bit (earlyUpper L k (a+m)) + sideRisk L k (a+n) a := by
  have up : ∀ r, a ≤ r → r ≤ a+n → earlyLower L k r → Ends.atHeap L k r :=
    fun _ lo hi => fast_mono law hk (by omega) (by omega)
  have first := earlyHead law hk ha (by omega : a ≤ a+n) fit
  have pay : ∀ r, a ≤ r → r < a+n →
      0 < novelRise (earlyLower L k) (Ends.atHeap L k) (a+n) r →
      r < a+m ∧ ¬earlyUpper L k r ∧ earlyUpper L k (r+1) ∧
        validRise (earlyLower L k) (earlyUpper L k) g (a+n) r := by
    intro r lo hi pos
    have ⟨inside,p⟩ := earlyPrice law hk (by omega) hi fit (gate r lo hi) pos
    exact ⟨by omega,p⟩
  have h := runDiscount clip up first pay
  rw [sameCount] at h
  unfold mergeSaving earlySaving
  omega

/-- Works for every nonempty finite window. The upper cost stops at
its actual last site even if the lower interval runs much farther. -/
theorem earlySigned (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (fit : a+n < k) :
    let p := min n (width k-a)
    Ends.edges (Ends.atHeap L k) a (a+n) +
      mergeSaving (earlyLower L k) (Ends.atHeap L k) a n +
      earlySaving L k (earlyGuard L k) a n p ≤
    changes (earlyLower L k) a n + changes (earlyUpper L k) a p +
      bit (earlyUpper L k (a+p)) + sideRisk L k (a+n) a :=
  earlyWindow law hk ha fit (by omega) (by omega)
    (fun r lo hi => earlyMark law hk (by omega) (by omega))

theorem earlyRaw (room : a+n ≤ width k) :
    changes (earlyUpper L k) a n =
      changes (Travel.sample L (k-1) (k/3)) (a+2*(k/3)) n := by
  unfold width fastTime at room
  unfold changes
  induction n with
  | zero => rfl
  | succ n ih =>
    have first : earlyUpper L k (a+n) ↔ Travel.sample L (k-1) (k/3) (a+n+2*(k/3)) :=
      and_iff_right (by omega)
    have last : earlyUpper L k (a+n+1) ↔ Travel.sample L (k-1) (k/3) (a+n+1+2*(k/3)) :=
      and_iff_right (by omega)
    rw [total,total,ih (by omega)]
    simp only [delta,first,last,show a+2*(k/3)+n=a+n+2*(k/3) by omega,
      show a+n+2*(k/3)+1=a+n+1+2*(k/3) by omega]

theorem earlyMain (law : IsPSet L) (hk : 12 ≤ k)
    (gate : ∀ r, 1 ≤ r → r+1 < k → earlyFill L k (r+1) → ¬earlyFill L k r → g r) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) +
      mergeSaving (earlyLower L k) (Ends.atHeap L k) 1 (k-2) +
      earlySaving L k g 1 (k-2) (width k-1) ≤
    changes (earlyLower L k) 1 (k-2) +
      changes (Travel.sample L (k-1) (k/3)) (1+2*(k/3)) (width k-1) +
      bit (Travel.sample L (k-1) (k/3) (k-2)) := by
  have w : 1 ≤ width k ∧ width k ≤ k-1 ∧ width k+2*(k/3)=k-2 := by
    unfold width fastTime
    omega
  have h := earlyWindow (n:=k-2) (m:=width k-1) law hk (by omega : 1 ≤ 1)
    (by omega) (by omega) (by omega) (fun r lo hi => gate r lo (by omega))
  have endp : earlyUpper L k (1+(width k-1)) ↔ Travel.sample L (k-1) (k/3) (k-2) := by
    unfold earlyUpper
    rw [show 1+(width k-1)+2*(k/3)=k-2 by omega]
    exact and_iff_right (by omega)
  have side : sideRisk L k (1+(k-2)) 1=0 := by simp [sideRisk,bit]
  rw [earlyRaw (by omega),endp,side,Nat.add_zero,show 1+(k-2)=k-1 by omega] at h
  exact h

/-- Unconditional, all residues, with zero surcharge at the left edge. -/
theorem earlyWhole (law : IsPSet L) (hk : 12 ≤ k) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) +
      mergeSaving (earlyLower L k) (Ends.atHeap L k) 1 (k-2) +
      earlySaving L k (earlyGuard L k) 1 (k-2) (width k-1) ≤
    changes (earlyLower L k) 1 (k-2) +
      changes (Travel.sample L (k-1) (k/3)) (1+2*(k/3)) (width k-1) +
      bit (Travel.sample L (k-1) (k/3) (k-2)) :=
  earlyMain law hk (fun _ lo hi => earlyMark law hk lo hi)

end
end BCert.Row12.Horizon
open BCert.Row12.Horizon
#print axioms earlyWindow
#print axioms earlySigned
#print axioms earlyRaw
#print axioms earlyMain
#print axioms earlyWhole
