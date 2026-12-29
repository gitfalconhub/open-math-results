import PathWidth
import DropRouteGame

/-! A changing time profile for a sample. The price of changing time
uses only the preceding row. The two vertical directions read different
bits. At a double rise a second fee can sometimes be removed. -/
namespace BCert.Row12.Cuts
open Travel BCert.Row12.Warm Early Crossing Falling
open BCert.Second.Gap (unit rise ups north odd)
open BCert.Second.Falling (reserve reserve_le)
open BCert.Paths
open BCert.Window (Word changes total)
variable {L : Set Pos} {k j r a n u limit : ℕ}
noncomputable section

def east (L : Set Pos) (k j r : ℕ) :=
  eastZero L k j r ∧ ¬north (field L) (2*k) (mid k j r)

def meter (L : Set Pos) (k limit : ℕ) : Meter where
  mass j r := unit (rise (Travel.sample L k j) r)
  flux j r := (carried L k limit j r : ℤ) + (unit (Travel.sample L k j r) : ℤ) -
    (unit (Travel.sample L k (j+1) r) : ℤ)
  fee := reduced L k limit
  down j r := unit (westZero L k j r)
  up j r := unit (east L k j r)

theorem east_end (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r < k) (limit : ℕ) :
    unit (Travel.sample L k (j+1) r) ≤ carried L k limit j r +
      unit (Travel.sample L k j r) + unit (east L k j r) := by
  rw [←old_eq L k j,←out_eq L k j]
  have ban := fun h => ((BCert.Second.Gap.outRule (secondLaws law)
    (band_ok hk hj hr fit)).mp h).1
  unfold carried reserve east eastZero unit
  grind

theorem bounded (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r < k) (limit : ℕ) :
    safe (meter L k limit) j r := by
  have west := leading_bit law hk hj hr fit
  have lower := east_end law hk hj hr fit limit
  have cmp : carried L k limit j r ≤ credit L k j r := reserve_le _ _ _ _
  simp only [safe,meter]
  omega

theorem turn (w : Word) (r : ℕ) :
    unit (rise w r) + unit (w r) = unit (Falling.edge w r) + unit (w (r+1)) := by
  by_cases h : w r <;> by_cases g : w (r+1) <;> simp [unit,rise,Falling.edge,h,g]

theorem shift (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (b : r < limit) (fit : limit < k) :
    BCert.Paths.step (meter L k limit) j r := by
  have z := route_game law hk hj hr b fit
  have y := turn (Travel.sample L k (j+1)) r
  have x := turn (Travel.sample L k j) r
  simp only [BCert.Paths.step,meter]
  omega

theorem sample_path (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    {p b : ℕ → ℕ} (start : p a = u)
    (times : ∀ r, a ≤ r → r ≤ a+n → 1 ≤ p r ∧ p r ≤ u)
    (bound : ∀ r, a ≤ r → r < a+n → unit (rise (Travel.sample L k (p (r+1))) r) ≤ b r) :
    ups (Travel.sample L k u) a n ≤ BCert.Paths.price (meter L k (a+n)) u a n p b := by
  refine BCert.Paths.path (f:=meter L k (a+n)) (b:=b) start times bound ?_ ?_
  · exact fun j r hj _ lo hi => shift law hk hj (by omega) hi fit
  exact fun j r hj _ lo hi => bounded law hk hj (by omega) (by omega) (a+n)

theorem physical (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    {p b : ℕ → ℕ} (start : p a = horizon k)
    (times : ∀ r, a ≤ r → r ≤ a+n → 1 ≤ p r ∧ p r ≤ horizon k)
    (bound : ∀ r, a ≤ r → r < a+n → unit (rise (Travel.sample L k (p (r+1))) r) ≤ b r) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      2*BCert.Paths.price (meter L k (a+n)) (horizon k) a n p b + 1 := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  have h := sample_path law hk ha fit start times bound
  have v := BCert.Second.Gap.variation (Travel.sample L k (horizon k)) a n
  have w : unit (Travel.sample L k (horizon k) a) ≤ 1 := by unfold unit; split <;> omega
  omega

#print axioms east_end
#print axioms bounded
#print axioms shift
#print axioms sample_path
#print axioms physical
end
end BCert.Row12.Cuts
