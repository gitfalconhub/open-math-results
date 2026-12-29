import OpenStencil

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! A residual gap pins the phase of the preceding two mixed rows
as soon as three local comparisons agree. -/

variable {p : Field} {r x : Nat}

/-- The other orientation would force an actual rise two rows up
or an actual fall one row up. -/
theorem wrong (l : Laws p) (d : DLaw p) (hr : 5 ≤ r) (hx : 2*r < x)
    (g : openAt r x) (s : still p r x) (first : p.H (r-1) (x+1)) :
    p.E (r-2) (x+1) := by
  have old := lag l d (by omega) hx g s
  have off := ((l.h (by omega) (by omega)).mp first)
  have before := ((l.e (by omega) (by omega)).mp old).2.1
  rw [show x+2-r-1=x+1-r by omega] at before
  have visible : p.E r x := by
    apply byContradiction
    intro no
    exact (gap_iff.mp s.1).1 ((l.e (by omega) (by omega)).mpr
      ⟨off.2.2.2.2,no,before,s.2.1⟩)
  have up := ((l.e (by omega) (by omega)).mp old).1
  have prev := ((l.e (by omega) (by omega)).mp visible).1
  apply byContradiction
  intro no
  apply off.2.2.2.2
  apply (l.e (by omega) (by omega)).mpr
  rw [show x+1-(r-1)=x+2-r by omega,show r-1-1=r-2 by omega]
  exact ⟨no,prev,up,off.2.2.2.1⟩

theorem orient (l : Laws p) (d : DLaw p) (hr : 5 ≤ r) (hx : 2*r < x)
    (g : openAt r x) (s : still p r x)
    (a : p.H (r-1) x ↔ p.H (r-1) (x+2))
    (b : p.H (r-1) (x+1) ↔ p.H (r-1) (x+3))
    (c : p.H (r-1) (x+1) → (p.H (r-2) x ↔ p.H (r-2) (x+2))) :
    aligned p r x := by
  obtain ⟨u,v⟩ := upper_pair l (by omega) hx g s
  rcases adjacentZ l d (by omega) (by omega) u v with ⟨h,q⟩|⟨q,h⟩
  · have main := wrong l d hr hx g s h
    have old := middle l d (by omega) (by omega) h q (b.mp h)
    rw [show r-1-1=r-2 by omega] at old
    exact False.elim (((l.e (by omega) (by omega)).mp main).2.2.2 ((c h).mpr old))
  have inner := middle l d (by omega) (by omega) (a.mpr h) q h
  rw [show r-1-1=r-2 by omega] at inner
  exact ⟨a.mpr h,h,inner⟩

theorem shape (l : Laws p) (d : DLaw p) (hr : 5 ≤ r) (hx : 2*r < x)
    (g : openAt r x) (s : still p r x) (a : aligned p r x) :
    p.E r x ∧ p.E r (x+3) ∧ p.E r (x+2-r) := by
  have old := lag l d (by omega) hx g s
  have yes := (toggle l (by omega) hx a).mpr (gap_iff.mp s.1).2.1
  refine ⟨byContradiction fun no => ?_,yes,old⟩
  apply (gap_iff.mp s.1).1
  apply (l.e (by omega) (by omega)).mpr
  have before := ((l.e (by omega) (by omega)).mp old).2.1
  rw [show x+2-r-1=x+1-r by omega] at before
  exact ⟨fun v => ((l.e (by omega) (by omega)).mp v).2.2.2 a.1,no,before,s.2.1⟩

#print axioms wrong
#print axioms orient
#print axioms shape
end
end BCert.OpenGaps
