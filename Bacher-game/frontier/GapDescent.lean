import GapPhase
import GapEdge

/-! A second potential. The charges on the earlier rows are
directed falls, including the seam. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}
open Classical BCert.Window
noncomputable section

def event (p : Field) (i y : Nat) :=
  (¬out p i y ∧ out p i (y+2)) ∨ bank p i (y+2)

theorem descent (l : Laws p) (d : DLaw p) (b : Band i y) (b' : Band i (y+2))
    (hi : 4 ≤ i) (s : seam p i y) (h : event p i y) :
    bank p i y ∨ allowed p i y := by
  by_cases c : out p i y
  · exact .inr (trigger l d b b' hi c (h.resolve_left (fun w => w.1 c)))
  have e : out p i (y+2) ∨ bank p i (y+2) := h.imp And.right id
  by_cases n : north p i y
  · exact .inr ⟨e.elim (fun w => ((outRule l b').mp w).1) (fun w => w.2.1),.inl n⟩
  by_cases w : waiting p i y
  · exact .inr (pass l d b b' hi s c w n e)
  exact .inl ⟨c,n,w⟩

/-- The entire positive cost beyond old rises is a *union*
of two kinds of directed falls in the same previous row. -/
theorem directed (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (h : allowed p i y) (no : ¬incoming p i y) :
    ¬north p i (y+2) ∧
    ((north p i y ∧ ¬source p i y ∧ source p i (y+2)) ∨
      (odd p i y ∧ ¬odd p i (y+2) ∧ ¬old p i (y+2))) := by
  refine ⟨h.1,?_⟩
  rcases h.2 with n|⟨z,⟨w,_,a⟩|⟨m,t,_⟩⟩
  · left
    refine ⟨n,((northRule l b).mp n).1,?_⟩
    apply Classical.byContradiction
    exact fun r => h.1 (sustain l b b' n r)
  · exact (no ⟨w,a⟩).elim
  exact .inr ⟨z,m,t⟩

def refund (p : Field) (i y : Nat) :=
  unit (allowed p i y ∧ (bank p i y ∨ ¬event p i y)) +
    unit (bank p i y ∧ ¬event p i y)

theorem transit (l : Laws p) (d : DLaw p) (b : Band i y) (b' : Band i (y+2))
    (hi : 4 ≤ i) (s : seam p i y) :
    unit (¬out p i y ∧ out p i (y+2)) + unit (bank p i (y+2)) +
      unit (incoming p i y ∧ ¬allowed p i y) + refund p i y =
    unit (incoming p i y) + unit (allowed p i y ∧ ¬incoming p i y) +
      unit (bank p i y) := by
  rw [←balance (allowed p i y) (incoming p i y)]
  have pay := descent l d b b' hi s
  have clash : bank p i (y+2) → ¬out p i (y+2) := fun h => h.1
  unfold event at pay
  unfold refund unit event
  grind

#print axioms descent
#print axioms directed
#print axioms transit

end
end BCert.Second.Gap
