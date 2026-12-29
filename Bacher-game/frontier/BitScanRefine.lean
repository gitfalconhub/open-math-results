import BitScanSubst
namespace BCert.BitScan
open Second Classical
noncomputable section
variable {p : Field} {b c i k T a n r : ℕ}

/-- Earlier input carries a consistent substitution for every later label. -/
theorem refinement (p : Field) (i : ℕ) (le : b≤c) (j : ℕ) :
    push (label p i b) (label p i c j) = label p i b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    conv_lhs => arg 2; rw [label]
    split
    · rename_i h
      apply substitute
      rw [ih (j-i) (by omega),ih _ (behind p i (by omega))]
      conv_lhs => rw [label]
      rw [dif_pos (show 4 ≤ i ∧ 2*i+3 ≤ j ∧ b ≤ j by omega)]
    exact pushAtom _ _

theorem signPush (f : ℕ → Tag) (x : Tag) (a : ℕ) :
    signed (push f x) a = push f (signed x a) := by
  unfold signed
  split
  · rfl
  exact (pushOpp f x).symm

theorem keepClash {f g : ℕ → Tag} (h : clash g a n) :
    clash (fun s => push f (g s)) a n := by
  have e := opposite h.1 h.2
  unfold clash
  simp only [signPush,e,pushOpp]
  simp [opp]

theorem keepSaved {f g : ℕ → Tag} (h : Saved g a n r) :
    Saved (fun s => push f (g s)) a n r := by
  induction h with
  | free a n => exact .free a n
  | hit h => exact .hit (keepClash h)
  | join _ _ l r => exact .join l r

theorem earlier (le : b≤c) (cert : Saved (site p k T c) a n r) :
    Saved (site p k T b) a n r := by
  have z := keepSaved (f:=label p (2*k) b) cert
  simp only [site,refinement _ _ le] at z
  exact z

#print axioms refinement
#print axioms keepClash
#print axioms keepSaved
#print axioms earlier
end
end BCert.BitScan
