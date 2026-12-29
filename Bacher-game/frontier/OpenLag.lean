import GapScreen
import Precursor

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! An ordinary gap in a block with both inner gates open.
The gaps with no mixed one on the current three sites must
have a specific lag entry and two neighboring northern blockers. -/

def openAt (r x : Nat) := ((x+1)/r)%2=1 ∧ ((x+2)/r)%2=1

def still (p : Field) (r x : Nat) :=
  gap (p.E r) x ∧ ¬p.H r x ∧ ¬p.H r (x+1) ∧ ¬p.H r (x+2)

variable {p : Field} {r x u : Nat}

theorem blocked (l : Laws p) (hr : 2 ≤ r) (hu : r<u)
    (gate : (u/r)%2=1) (off : ¬p.E r u)
    (prev : ¬p.H r (u-1)) (here0 : ¬p.H r u) : Z p (r-1) u := by
  apply byContradiction
  intro v
  exact here0 ((l.h hr hu).mpr ⟨gate,fun q => v (.inl q),fun q => v (.inr q),prev,off⟩)

theorem adjacentZ (l : Laws p) (d : DLaw p) (hr : 2 ≤ r) (hu : 2*r<u)
    (a : Z p r u) (b : Z p r (u+1)) :
    (p.H r u ∧ p.D r (u+1)) ∨ (p.D r u ∧ p.H r (u+1)) := by
  rcases a with a | a
  · exact .inr ⟨a,b.resolve_left (fun q => ((d (by omega) (by omega)).mp q).2.1 a)⟩
  exact .inl ⟨a,b.resolve_right (fun q => ((l.h (by omega) (by omega)).mp q).2.2.2.1 a)⟩

theorem no_ordinary (l : Laws p) (d : DLaw p) (hr : 2 ≤ r) (hu : 2*r<u)
    (a : Z p r u) (b : Z p r (u+1)) : ¬ p.E r (u+1) := by
  intro e
  rcases adjacentZ l d hr hu a b with f | f
  · exact ((l.e hr (by omega)).mp e).2.2.2 f.1
  exact ((l.h hr (by omega)).mp f.2).2.2.2.2 e

theorem upper_pair (l : Laws p) (hr : 3 ≤ r) (hx : 2*r < x)
    (g : openAt r x) (s : still p r x) :
    Z p (r-1) (x+1) ∧ Z p (r-1) (x+2) := by
  have z := gap_iff.mp s.1
  exact ⟨blocked l (by omega) (by omega) g.1 z.1 s.2.1 s.2.2.1,
         blocked l (by omega) (by omega) g.2 z.2.1 s.2.2.1 s.2.2.2⟩

theorem lag (l : Laws p) (d : DLaw p) (hr : 3 ≤ r) (hx : 2*r<x)
    (g : openAt r x) (s : still p r x) :
    p.E r (x+2-r) := by
  obtain ⟨a,b⟩ := upper_pair l hr hx g s
  have no := no_ordinary l d (by omega) (by omega) a b
  have z := gap_iff.mp s.1
  apply byContradiction
  intro v
  exact z.2.1 ((l.e (by omega) (by omega)).mpr ⟨no,z.1,v,s.2.2.1⟩)

theorem neighboring (l : Laws p) (d : DLaw p) (hr : 3 ≤ r) (hx : 2*r<x)
    (g : openAt r x) (s : still p r x) (g' : openAt r (x+1)) :
    ¬still p r (x+1) := by
  intro s'
  have a := lag l d hr hx g s
  have b := lag l d hr (by omega) g' s'
  have v := ((l.e (by omega) (by omega)).mp b).2.1
  rw [show x+1+2-r-1=x+2-r by omega] at v
  exact v a

#print axioms upper_pair
#print axioms lag
#print axioms neighboring
end
end BCert.OpenGaps
