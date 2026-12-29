import PathCap
import PathPair
import DropCapMax

/-! The same local balance has two orientations. For drops only
nonnegative flux is needed. For rises the subtraction of the endpoint
bit can make the flux negative. In both cases we use information
from the preceding row to decide which costs are needed. -/
namespace BCert.Row12.Cuts
open Travel BCert.Row12.Warm Early Crossing Falling Progression
open BCert.Second.Gap (unit rise odd north ups)
open BCert.Paths (Meter Board safe table)
open BCert.Window (Word changes)
variable {L : Set Pos} {k j r a n t limit : ℕ}
noncomputable section

def channel (L : Set Pos) (k limit j r : ℕ) :=
  let y := mid k j r
  (north (field L) (2*k) y ∨ north (field L) (2*k) (y-2)) ∧ linked L k limit j r

def origin (L : Set Pos) (k limit j r : ℕ) :=
  (caps L k j).zero r ∧ odd (field L) (2*k) (mid k j r) ∧
    ((caps L k (j+1)).one r ∨ channel L k limit j r)

def positive (L : Set Pos) (k limit j r : ℕ) :=
  westZero L k j r ∧ (caps L k (j+1)).zero r ∧
    ((caps L k j).one r ∨ (odd (field L) (2*k) (mid k j r) ∧ channel L k limit j r))

def negative (L : Set Pos) (k j r : ℕ) :=
  east L k j r ∧ (caps L k j).zero r ∧ (caps L k (j+1)).one r

def downMeter (L : Set Pos) (k limit : ℕ) : Meter where
  mass j r := unit (Falling.edge (Travel.sample L k j) r)
  flux j r := (carried L k limit j r : ℤ)
  fee := reduced L k limit
  down j r := unit (origin L k limit j r)
  up _ _ := 0

def upMeter (L : Set Pos) (k limit : ℕ) : Meter :=
  { meter L k limit with
    down := fun j r => unit (positive L k limit j r)
    up := fun j r => unit (negative L k j r) }

theorem amount (L : Set Pos) (k limit j r : ℕ) :
    carried L k limit j r =
      unit (¬Travel.sample L k j r ∧ odd (field L) (2*k) (mid k j r) ∧
        (Travel.sample L k (j+1) r ∨ channel L k limit j r)) := by
  rw [←old_eq L k j,←out_eq L k j]
  rfl

theorem down_safe (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (fit : r < k) (limit : ℕ) :
    safe (downMeter L k limit) j r := by
  have a := (caps_sound law hk hj).zero r fit
  have c := (caps_sound law hk (by omega : 1 ≤ j+1)).one r fit
  simp only [safe,downMeter,amount,origin]
  unfold unit
  grind

private theorem polar (a c s p w e ac az cc cz : Prop)
    (ax : a → ac) (ay : ¬a → az) (cx : c → cc) (cy : ¬c → cz)
    (f : ℤ) (eq : f = (unit (¬a ∧ s ∧ (c ∨ p)) : ℤ) + (unit a : ℤ) - (unit c : ℤ))
    (l : f ≤ (unit w : ℤ)) (h : -(unit e : ℤ) ≤ f) :
    f ≤ (unit (w ∧ cz ∧ (ac ∨ (s ∧ p))) : ℤ) ∧
    -(unit (e ∧ az ∧ cc) : ℤ) ≤ f := by
  unfold unit at *
  grind

theorem up_safe (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r < k) (limit : ℕ) :
    safe (upMeter L k limit) j r := by
  have a := caps_sound law hk hj
  have c := caps_sound law hk (by omega : 1 ≤ j+1)
  have h := bounded law hk hj hr fit limit
  exact polar _ _ (odd (field L) (2*k) (mid k j r)) (channel L k limit j r)
    (westZero L k j r) (east L k j r) _ _ _ _
    (a.one r fit) (a.zero r fit) (c.one r fit) (c.zero r fit)
    ((meter L k limit).flux j r) (by simp only [meter,amount]) h.1 h.2

theorem separated (w : Word) (r : ℕ) :
    unit (rise w r) + unit (rise w (r+1)) ≤ 1 ∧
    unit (Falling.edge w r) + unit (Falling.edge w (r+1)) ≤ 1 := by
  by_cases h : w (r+1) <;> unfold unit rise Falling.edge <;> grind

#print axioms amount
#print axioms up_safe
#print axioms down_safe
#print axioms separated

end
end BCert.Row12.Cuts
