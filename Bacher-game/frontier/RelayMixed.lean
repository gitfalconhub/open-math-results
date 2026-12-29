import RelayRise

namespace BCert.CrossLag
open Second
variable {p : Field} {b m i x : Nat}

/-- A mixed lag at the first row and an ordinary lag at the second
    row cannot occur together under the two lit hypotheses. -/
theorem mixedBlock (w : Box p b m) (hi : m+1≤i) (lo : i+5<x)
    (near : x-i+2≤b) (ei : i%2=0) (ex : x%2=0)
    (left : p.E i (x-2)) (right : p.E (i+2) (x+2)) (mix : p.H (x-i) i) :
    ¬p.E (x-(i+2)) (i+2) := by
  have := w.size
  have := w.big
  have lag := w.separate (by omega) (by omega) (by omega) mix
  have a : ¬p.E i (x-1) := by
    intro q
    have r := ((w.e (by omega) (by omega)).mp q).2.1
    rw [show x-1-1=x-2 by omega] at r
    exact r left
  have z : ¬p.E (i-1) x :=
    w.vanish (by omega) (by omega) (by omega) (by omega) (by omega)
  have d : ¬p.D i x := fun q => ((w.d (by omega) (by omega)).mp q).2.2.2 mix
  have h : ¬p.H i x := by
    intro q
    obtain ⟨_,_,prev,no⟩ := (w.h (by omega) (by omega) (by omega)).mp q
    exact no ((w.e (by omega) (by omega)).mpr ⟨z,a,lag,prev⟩)
  have g : p.H (i+1) x :=
    (w.h (by omega) (by omega) (by omega)).mpr
      ⟨d,h,w.shadow (by omega) (by omega) (by omega) (by omega) (by omega) a,
       w.vanish (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have u : ¬p.E (i+1) (x+1) := fun q =>
    ((w.e (by omega) (by omega)).mp q).2.2.2 g
  have v : ¬p.H (i+2) x := fun q =>
    ((w.h (by omega) (by omega) (by omega)).mp q).2.1 g
  have t : p.E (i+2) x := by
    apply Classical.byContradiction
    intro off
    exact ((w.e (by omega) (by omega)).mp right).2.1
      ((w.e (by omega) (by omega)).mpr
        ⟨u,off,(w.dark (by omega) (by omega) (by omega) (by omega)).1,v⟩)
  exact ((w.e (by omega) (by omega)).mp t).2.2.1

#print axioms mixedBlock
end BCert.CrossLag
