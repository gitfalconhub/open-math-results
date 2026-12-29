import GapColumns

/-! A change out of a zero requires the old bit whenever the
three neighbouring projected entries are 101. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}

theorem east (l : Laws p) (b : Band i y) (z : Z p (i-1) (y-1))
    (w : ¬Z p (i-1) y) : ¬p.E i (y+1) := by
  have := b.row
  have := b.room
  intro e
  have h := (l.e (by omega) (by omega)).mp e
  have g := unmix l (by omega : 2 ≤ i) (by omega : i<y-1) z
  exact h.2.2.2 ((l.h (by omega) (by omega)).mpr
    ⟨b.mid,fun x => w (.inl x),fun x => w (.inr x),g,h.2.1⟩)

theorem clearLag (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (c : ¬out p i y) (c' : out p i (y+2)) (h : ¬p.E i (y+1)) :
    ¬p.E (i-1) (y+2) := by
  have := b.row
  have := b.room
  have e := ((outRule l b').mp c').2.1
  rw [show y+2+i-1=y+i+1 by omega] at e
  have n : p.E (i-1) (y+i+1) := by
    apply Classical.byContradiction
    intro off
    apply e
    rw [l.e (by omega) (by omega),show y+i+1-i=y+1 by omega]
    exact ⟨off,c,h,l.ban (by omega) b.top⟩
  have q := ((l.e (by omega) (by omega)).mp n).2.2.1
  rwa [show y+i+1-(i-1)=y+2 by omega] at q

theorem exit (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (c : ¬out p i y) (c' : out p i (y+2))
    (z : Z p (i-1) (y-1)) (w : ¬Z p (i-1) y)
    (q : Z p (i-1) (y+1)) : old p i (y+2) := by
  have := b.row
  have := b.room
  have e := east l b z w
  have g := unmix l (by omega : 2 ≤ i) (by omega : i<y+1) q
  apply Classical.byContradiction
  intro h
  exact ((outRule l b').mp c').2.2 ((l.e (by omega) (by omega)).mpr
    ⟨clearLag l b b' c c' e,e,h,g⟩)

theorem sustain (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (n : north p i y) (s : ¬source p i (y+2)) : north p i (y+2) := by
  have := b.row
  have := b.room
  refine (northRule l b').mpr ⟨s,?_⟩
  rw [show y+2+i-1=y+i+1 by omega]
  intro t
  exact ((l.e (by omega) (by omega)).mp t).2.1 n

#print axioms clearLag
#print axioms exit
#print axioms sustain

end BCert.Second.Gap
