import ClassGaps

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! An odd normalized step tests all residues, including both lifts.
Here the entire sampled word is close to the complement of the pair
word. No restriction on the parity of m is needed. -/
open Window Row12 Row12.Progression Row12.UnitRows
open PairWindow (pair)

def agree (L : Set Pos) (b m y : ℕ) :=
  0<y ∧ (pair m y ∈ L ↔ Ends.atHeap L (b*m) (b*y))

def lifted (L : Set Pos) (b m z : ℕ) := hit L (b*m) (b*z)

variable {L : Set Pos} {b m y : ℕ}

theorem subset_agree (e : error L b m y) : agree L b m y := by
  obtain ⟨⟨p,c⟩,w⟩ := e
  refine ⟨p,?_⟩
  rw [c]
  by_cases h : y%2=0
  · exact iff_of_false (by omega) (fun v => w (iff_of_true v h))
  exact iff_of_true (by omega) (byContradiction fun z => w (iff_of_false z h))

theorem both_lifts (law : IsPSet L) (hk : 5≤b*m) (a : agree L b m y) :
    lifted L b m y ∨ lifted L b m (y+m) := by
  obtain ⟨py,c⟩ := a
  have pb : 0<b := Nat.pos_of_mul_pos_right (show 0<b*m by omega)
  have pos := Nat.mul_pos pb py
  have u := toggle law (show 0<b*m by omega) pos
  have s : pair (b*m) (b*y) ∈ L ↔ pair m y ∈ L :=
    BacherScaling.scale_iff pb law (pair m y)
  have p : Ends.atHeap L (b*m) (b*y) ↔ Probe L 1 (b*m) (b*y) :=
    Early.fast_probe law hk pos
  by_cases q : pair m y ∈ L
  · exact .inl ⟨pos,s.mpr q,p.mp (c.mp q)⟩
  right
  unfold lifted
  rw [Nat.mul_add]
  exact ⟨by omega,u.1.mpr (fun v => q (s.mp v)),
    u.2.mpr (fun v => q (c.mpr (p.mpr v)))⟩

theorem twice (law : IsPSet L) (hk : 5≤b*m) :
    number (agree L b m) m ≤ number (lifted L b m) (2*m) := by
  unfold number
  rw [two_mul,sum_range_add,←sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases a : agree L b m y
  · rw [if_pos a,Nat.add_comm m y]
    rcases both_lifts law hk a with z|z
    · rw [if_pos z]; omega
    rw [if_pos z]; omega
  simp [a]

#print axioms subset_agree
#print axioms both_lifts
#print axioms twice
end
end BCert.Cylinder
