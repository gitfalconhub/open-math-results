import OpenLag

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! Three mixed ones in the preceding two rows force a toggle
between neighboring physical entries of the ordinary row. -/
def aligned (p : Field) (r x : Nat) :=
  p.H (r-1) x ∧ p.H (r-1) (x+2) ∧ p.H (r-2) (x+1)

variable {p : Field} {r x : Nat}

theorem middle (l : Laws p) (d : DLaw p) (hr : 4 ≤ r) (hx : 2*r < x)
    (a : p.H r x) (b : p.D r (x+1)) (c : p.H r (x+2)) :
    p.H (r-1) (x+1) := by
  have ea := (l.h (by omega) (by omega)).mp a
  have eb := (d (by omega) (by omega)).mp b
  have ec := (l.h (by omega) (by omega)).mp c
  have top : p.D (r-1-1) (x+2) := by
    apply byContradiction
    intro v
    exact ec.2.1 ((d (by omega) (by omega)).mpr ⟨v,eb.1,ec.2.2.1⟩)
  have notop := ((d (by omega) (by omega)).mp top).2.1
  apply byContradiction
  intro v
  exact eb.1 ((d (by omega) (by omega)).mpr ⟨notop,ea.2.1,v⟩)

theorem lag_of_aligned (l : Laws p) (hr : 4 ≤ r) (hx : 2*r < x)
    (a : aligned p r x) : p.E (r-1) (x+3-r) := by
  obtain ⟨b,c,e⟩ := a
  have leftE : ¬p.E (r-1) (x+1) :=
    fun v => ((l.e (by omega) (by omega)).mp v).2.2.2 b
  have up : ¬p.E (r-1-1) (x+2) := by
    rw [show r-1-1=r-2 by omega]
    exact fun v => ((l.e (by omega) (by omega)).mp v).2.2.2 e
  have rightH := (l.h (by omega) (by omega)).mp c
  apply byContradiction
  intro v
  apply rightH.2.2.2.2
  apply (l.e (by omega) (by omega)).mpr
  rw [show x+2-(r-1)=x+3-r by omega]
  exact ⟨up,leftE,v,rightH.2.2.2.1⟩

theorem toggle (l : Laws p) (hr : 4 ≤ r) (hx : 2*r<x)
    (a : aligned p r x) : p.E r (x+3) ↔ ¬p.E r (x+2) := by
  have prev := lag_of_aligned l hr hx a
  have nl : ¬p.E r (x+3-r) := fun v => ((l.e (by omega) (by omega)).mp v).1 prev
  have no : ¬p.E (r-1) (x+3) := fun v => ((l.e (by omega) (by omega)).mp v).2.2.2 a.2.1
  have nh : ¬p.H r (x+2) := fun v => ((l.h (by omega) (by omega)).mp v).2.2.1 a.2.1
  rw [l.e (by omega) (by omega)]
  exact ⟨fun v => v.2.1,fun v => ⟨no,v,nl,nh⟩⟩

theorem advance (l : Laws p) (hr : 4 ≤ r) (hx : 2*r<x)
    (a : aligned p r x) (left : p.E r (x+1)) : p.E r (x+3) :=
  (toggle l hr hx a).mpr (fun v => ((l.e (by omega) (by omega)).mp v).2.1 left)

#print axioms middle
#print axioms lag_of_aligned
#print axioms toggle
#print axioms advance
end
end BCert.OpenGaps
