import GapDomain

/-!
A drop on one edge pulls back unless a rise occurs in a preceding-row
projection or the left entry of the drop needs a boundary test.
Consecutive copies of 10 share the boundary test.
-/
namespace BCert.Second.Falling
open Gap
variable {p : Field} {i y : Nat}

/-- Only the preceding physical row is read by this test. -/
def signal (p : Field) (i y : Nat) :=
  (¬north p i y ∧ north p i (y+2)) ∨ (¬odd p i y ∧ odd p i (y+2))

/-- The three extra tests needed at the first 10 only. -/
def boundary (p : Field) (i y : Nat) :=
  p.E (i-1) y ∨ (¬Z p (i-1) (y-3) ∧ odd p i y) ∨
    (Z p (i-1) (y-3) ∧ Z p (i-1) (y-2) ∧ odd p i y)

/-- A drop with no projected rise forces the middle one at its right
site, the odd projection at its left site, and the old right zero. -/
theorem force (l : Laws p) (d : DLaw p) (hi : 4 ≤ i)
    (b : Band i y) (b' : Band i (y+2))
    (on : out p i y) (off : ¬out p i (y+2)) (free : ¬signal p i y) :
    p.E i (y+2) ∧ odd p i y ∧ ¬old p i (y+2) := by
  have := b.room
  have n := ((outRule l b).mp on).1
  have u : ¬north p i (y+2) := fun e => free (.inl ⟨n,e⟩)
  have e : p.E i (y+2) := by
    apply Classical.byContradiction
    intro absent
    apply off
    refine (outRule l b').mpr ⟨u,?_,absent⟩
    rw [show y+2+i-1=y+i+1 by omega]
    exact fun g => ((l.e (by omega) (by omega)).mp g).2.1 on
  obtain ⟨oldOff,phase⟩ := enter l b' e
  refine ⟨e,?_,oldOff⟩
  apply Classical.byContradiction
  intro left
  have right : ¬Z p (i-1) (y+2-1) := fun z => free (.inr ⟨left,z⟩)
  have middle := phase.resolve_left right
  rw [Nat.add_sub_cancel] at middle
  rw [show y+2-1=y+1 by omega] at right
  have q := zTriple d (by omega : 3 ≤ i-1) (by omega : 2*(i-1)+2 ≤ y+1)
  rw [show y+1-2=y-1 by omega,Nat.add_sub_cancel] at q
  exact q.elim left (fun m => m.elim middle right)

private theorem recover (l : Laws p) (b : Band i y)
    (on : out p i y) (z : odd p i y) (n : ¬p.E (i-1) y)
    (west : ¬p.E i (y-1)) : old p i y := by
  have := b.row
  have := b.room
  have kill := unmix l (by omega : 2 ≤ i) (by omega : i<y-1) z
  apply Classical.byContradiction
  intro missing
  exact ((outRule l b).mp on).2.2 ((l.e (by omega) (by omega)).mpr ⟨n,west,missing,kill⟩)

/-- The leading site uses an open gate two columns to its west. -/
theorem leading (l : Laws p) (b : Band i y) (gate : ((y-2)/i)%2=1)
    (on : out p i y) (z : odd p i y) (free : ¬boundary p i y) :
    old p i y := by
  have := b.row
  have := b.room
  have left : Z p (i-1) (y-3) := Classical.byContradiction
    (fun h => free (.inr (.inl ⟨h,z⟩)))
  have central : ¬Z p (i-1) (y-2) := fun h => free (.inr (.inr ⟨left,h,z⟩))
  apply recover l b on z (fun h => free (.inl h))
  intro a
  have west := (l.e (by omega) (by omega)).mp a
  rw [show y-1-1=y-2 by omega] at west
  have mix := unmix l (by omega : 2 ≤ i) (by omega : i<y-3) left
  rw [show y-3=y-2-1 by omega] at mix
  exact west.2.2.2 ((l.h (by omega) (by omega)).mpr
    ⟨gate,fun u => central (.inl u),fun u => central (.inr u),mix,west.2.1⟩)

/-- The old one after a previous good drop uses no boundary test. -/
theorem following (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (off : ¬out p i y) (on : out p i (y+2)) (z : odd p i (y+2))
    (middle : p.E i y) : old p i (y+2) := by
  have := b.row
  have := b.room
  have west : ¬p.E i (y+1) := fun a => ((l.e (by omega) (by omega)).mp a).2.1 middle
  apply recover l b' on z (clearLag l b b' off on west)
  rwa [show y+2-1=y+1 by omega]

#print axioms force
#print axioms leading
#print axioms following
end BCert.Second.Falling
