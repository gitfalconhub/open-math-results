import ClassMass

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Force the next center to exceed any prescribed threshold.
At most h+1 initial subprogressions can meet [0,h]. -/
variable {bad : Cell → Prop} {c : Cell}

theorem escape (hc : live bad c) (pos : 0<c.step) (h : ℕ) :
    ∃ u, c.below u ∧ live bad u ∧ ∀ x, u.has x → h<x := by
  obtain ⟨B,hB,y⟩ := hc
  let d := 2*B*(h+1)
  have z : 0<d := Nat.mul_pos (by omega) (by omega)
  apply byContradiction
  intro none
  apply rescale (m:=2) (by omega) y
  let cost := fun j : ℕ => if j<h+1 then 2*B else 1
  apply average z cost
  · intro j hj
    unfold cost
    split
    · exact whole _ _ _
    rename_i e
    apply byContradiction
    intro b
    refine none ⟨c.child d j,⟨d,j,hj,rfl⟩,⟨2*B,by omega,b⟩,?_⟩
    rintro x ⟨i,rfl⟩
    have a := Nat.le_mul_of_pos_left j pos
    simp only [Cell.child]
    omega
  have q : h+1 ≤ d := Nat.le_mul_of_pos_left _ (by omega)
  have hsum : (∑ j ∈ range (h+1), cost j) = (h+1)*(2*B) := by
    calc
      _ = ∑ _ ∈ range (h+1), 2*B := sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
      _ = _ := by simp
  have lsum : (∑ j ∈ range (d-(h+1)), cost (h+1+j)) = d-(h+1) := by
    calc
      _ = ∑ _ ∈ range (d-(h+1)), (1:ℕ) :=
        sum_congr rfl fun j _ => if_neg (show ¬h+1+j<h+1 by omega)
      _ = _ := by simp
  have m := sum_range_add cost (h+1) (d-(h+1))
  rw [Nat.add_sub_of_le q,hsum,lsum,Nat.mul_comm (h+1) (2*B)] at m
  change (∑ j ∈ range d, cost j) = d + (d-(h+1)) at m
  omega

#print axioms escape
end
end BCert.Cylinder
