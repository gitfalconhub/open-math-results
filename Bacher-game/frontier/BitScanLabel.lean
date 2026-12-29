import BitScanTags
namespace BCert.BitScan
open Second Row12 Row12.Warm
open Classical
noncomputable section
variable {p : Field} {i j : ℕ}

theorem behind (p : Field) (i : ℕ) (h : 0 < j) : west p i j < j := by
  unfold west
  split <;> omega

/-- No answer of the target row is read by this prediction.
    The cutoff is the first column where we allow a deduction. -/
def label (p : Field) (i b j : ℕ) : Tag :=
  if _h : 4 ≤ i ∧ 2*i+3 ≤ j ∧ b ≤ j then
    merge j (ready p i j) (label p i b (j-i)) (label p i b (west p i j))
  else atom j
termination_by j
decreasing_by
  · omega
  · exact behind p i (by omega)

theorem correct (l : Laws p) (d : Stitch.DLaws p) (i b j : ℕ) :
    read (p.E i) (label p i b j) ↔ p.E i j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [label]
    split
    · rename_i h
      apply mergeEq
      rw [ih (j-i) (by omega),ih _ (behind p i (by omega))]
      exact scalar l d h.1 h.2.1
    exact atomEq _ _

/-- Equal inputs on the preceding row give exactly the same label. -/
theorem independent {q : Field} (b : ℕ)
    (same : ∀ z, (p.E (i-1) z ↔ q.E (i-1) z) ∧
      (Stitch.Z p i z ↔ Stitch.Z q i z)) (j : ℕ) :
    label p i b j = label q i b j := by
  have G : ∀ z, gate p i z = gate q i z := by
    intro z
    unfold gate
    rw [propext (same z).2]
  have W : ∀ z, west p i z = west q i z := by
    intro z
    unfold west
    simp only [G]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    conv_lhs => rw [label]
    conv_rhs => rw [label]
    split
    · rename_i h
      have eq : ready p i j = ready q i j := by
        unfold ready
        rw [propext (same j).1,G,G]
      rw [eq,ih (j-i) (by omega),ih _ (behind p i (by omega)),W]
    rfl

def site (p : Field) (k T b a : ℕ) : Tag := label p (2*k) b (Travel.slot k T a)

theorem reads {L : Set Pos} (law : IsPSet L) (k T b a : ℕ) :
    read (E L (2*k)) (site (field L) k T b a) ↔ Travel.sample L k T a :=
  correct (secondLaws law) (Stitch.dLaws law) (2*k) b _

#print axioms correct
#print axioms independent
#print axioms reads
end
end BCert.BitScan
