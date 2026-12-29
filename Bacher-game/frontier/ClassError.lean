import ClassJoint
import ClassCycle
import PartnerMarks
import QuickProbe
import TwinEdges

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A mark is read directly from the two-heap game. Units are
not required. A wrong marked bit supplies an odd lift passing both
tests, just as in the earlier two-row argument. -/
open Row12 Row12.Progression Row12.UnitRows
open PairWindow (pair)

def mark (L : Set Pos) (m y : ℕ) :=
  0<y ∧ (pair m y ∈ L ↔ y%2=1)

def error (L : Set Pos) (b m y : ℕ) :=
  mark L m y ∧ ¬(Ends.atHeap L (b*m) (b*y) ↔ y%2=0)

variable {L : Set Pos} {b m y : ℕ}

theorem odd_lift (law : IsPSet L) (hk : 5≤b*m) (odd : m%2=1)
    (err : error L b m y) :
    ∃ z, z%2=1 ∧ z ≡ y [MOD m] ∧ hit L (b*m) (b*z) := by
  obtain ⟨⟨py,e⟩,wrong⟩ := err
  have pb : 0<b := Nat.pos_of_mul_pos_right (show 0<b*m by omega)
  have bypos := Nat.mul_pos pb py
  have p : Ends.atHeap L (b*m) (b*y) ↔ Probe L 1 (b*m) (b*y) :=
    Early.fast_probe law hk bypos
  have pair_b : pair (b*m) (b*y) ∈ L ↔ pair m y ∈ L :=
    BacherScaling.scale_iff pb law (pair m y)
  by_cases a : Ends.atHeap L (b*m) (b*y)
  · have o : y%2=1 := by
      apply byContradiction
      intro z
      exact wrong (iff_of_true a (by omega))
    exact ⟨y,o,Nat.ModEq.rfl,bypos,pair_b.mpr (e.mpr o),p.mp a⟩
  have z : y%2=0 := by
    apply byContradiction
    intro o
    exact wrong (iff_of_false a o)
  have u := toggle law (show 0<b*m by omega) bypos
  refine ⟨y+m,by omega,Nat.add_mod_right _ _,Nat.mul_pos pb (by omega),?_⟩
  rw [Nat.mul_add]
  exact ⟨u.1.mpr (fun h => (by omega : ¬y%2=1) (e.mp (pair_b.mp h))),
    u.2.mpr (fun h => a (p.mpr h))⟩

#print axioms odd_lift
end
end BCert.Cylinder
