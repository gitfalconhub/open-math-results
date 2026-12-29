import GapDomain
import GapLedger

/-! Two independently selectable ways to measure the transfers.
The switch is allowed to vary arbitrarily in time. -/
namespace BCert.Row12.Crossing
open Travel BCert.Row12.Warm Early BCert.Window BCert.Second BCert.Second.Gap
open scoped Classical
variable {L : Set Pos} {k j a n r : ℕ}

noncomputable def account (L : Set Pos) (k : ℕ) (f : ℕ → Bool) : Flow where
  plus j r := if f j then unit (allowed (field L) (2*k) (mid k j r) ∧
                      ¬incoming (field L) (2*k) (mid k j r))
                 else unit (extra (field L) (2*k) (mid k j r))
  minus j r := if f j then unit (incoming (field L) (2*k) (mid k j r) ∧
                      ¬allowed (field L) (2*k) (mid k j r))
                 else unit (lost (field L) (2*k) (mid k j r))
  waste j r := if f j then refund (field L) (2*k) (mid k j r)
                 else unit (unused (field L) (2*k) (mid k j r))
  margin j r := if f j then unit (bank (field L) (2*k) (mid k j r))
                 else unit (held (field L) (2*k) (mid k j r))

theorem step (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j) (time : j<horizon k)
    (hr : 1 ≤ r) (up : r+1<k) (f : ℕ → Bool) :
    (account L k f).step (Travel.sample L k) j r := by
  have b := band_ok hk hj hr (by omega : r<k)
  have b' := band_ok hk hj (by omega : 1 ≤ r+1) up
  rw [step_mid] at b'
  simp only [Flow.step,rise,account,←out_eq L k j,←old_eq L k j,step_mid]
  cases h : f j
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact Gap.edge (secondLaws law) b b'
  simp only [↓reduceIte]
  exact transit (secondLaws law) (Powers.dRule law) b b' (by omega)
    (seam_ok law hk time up)

/-- Any extra payment in the second scheme is a directed fall.
The source rise is automatic even on the far right. -/
theorem cost (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (up : r+1<k) (f : ℕ → Bool) (yes : f j = true)
    (h : (account L k f).plus j r ≠ 0) :
    let p := field L
    let i := 2*k
    let y := mid k j r
    ¬north p i (y+2) ∧
    ((north p i y ∧ ¬source p i y ∧ source p i (y+2)) ∨
      (Gap.odd p i y ∧ ¬Gap.odd p i (y+2) ∧ ¬old p i (y+2))) := by
  have b := band_ok hk hj hr (by omega : r<k)
  have b' := band_ok hk hj (by omega : 1 ≤ r+1) up
  rw [step_mid] at b'
  simp only [account,yes,↓reduceIte,unit] at h
  split at h
  · rename_i a
    exact directed (secondLaws law) b b' a.1 a.2
  exact (h rfl).elim

#print axioms step
#print axioms cost

end BCert.Row12.Crossing
