import FastBound

/-!
The last odd quotient at an even row. The bit can be set by an
odd-column mixed entry in its own row. A second possibility, an
ordinary west bit, must immediately follow such a mixed entry.
-/
namespace BCert.Advance.Fast
open Field

structure Tile (L : Field) (i x : Nat) : Prop where
  large : 10≤i
  high : 4*i+8≤x
  open1 : (x-1)/i%2=1
  open2 : (x-2)/i%2=1
  lag : EvenRule L (i-2) (x-2)
  odd : ¬E L (i-2) (x-1) ∧ ¬D L (i-2) (x-1)
  blank : ¬E L (i-1) (x-2)
  off : ¬E L (i-1) x

variable {L : Field} {i x : Nat}

theorem Tile.cross (p : Tile L i x) (R : Laws L) : ¬H L (i-1) (x-2) := by
  have hi := p.large
  have up := p.high
  intro h
  have b := (R.middle (by omega : 2≤i-1) (by omega : 2*(i-1)<x-2)).mp h
  exact b.2.1 (p.lag.2.2.mpr b.2.2.1)

theorem Tile.middle (p : Tile L i x) (R : Laws L) :
    E L (i-1) (x-1) ↔ ¬E L (i-1) (x-i) := by
  have hi := p.large
  have up := p.high
  rw [R.left (by omega) (by omega),show x-1-(i-1)=x-i by omega]
  exact ⟨fun h => h.2.2.1,fun l => ⟨p.odd.1,p.blank,l,p.cross R⟩⟩

theorem Tile.supplier (p : Tile L i x) (R : Laws L) (d : D L (i-1) (x-2)) :
    H L (i-2) (x-2) ∧ E L (i-1) (x-1) := by
  have hi := p.large
  have up := p.high
  have off := ((R.right (by omega : 2≤i-1) (by omega : 2*(i-1)<x-2)).mp d).1
  have h : H L (i-2) (x-2) := Classical.byContradiction fun no => off (p.lag.2.2.mpr no)
  have on : E L (i-2) (x-i) := by
    rw [show x-i=x-2-(i-2) by omega]
    exact Classical.byContradiction fun no => (p.lag.2.1.mp h).2 (p.lag.1.mpr no)
  exact ⟨h,(p.middle R).mpr fun e =>
    ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<x-i)).mp e).1 on⟩

theorem Tile.detect (p : Tile L i x) (R : Laws L) :
    H L i (x-1) ↔ D L (i-1) (x-2) := by
  have hi := p.large
  have up := p.high
  constructor
  · intro h
    have n := (R.middle (by omega : 2≤i) (by omega : 2*i<x-1)).mp h
    exact Classical.byContradiction fun no => n.2.1 ((R.right (by omega) (by omega)).mpr
      ⟨p.odd.2,no,n.2.2.1⟩)
  intro d
  have a := (p.supplier R d).2
  refine (R.middle (by omega) (by omega)).mpr ⟨p.open1,?_,?_,?_,?_⟩
  · exact fun t => ((R.right (by omega : 2≤i-1) (by omega : 2*(i-1)<x-1)).mp t).2.1 d
  · exact fun t => ((R.middle (by omega : 2≤i-1) (by omega : 2*(i-1)<x-1)).mp t).2.2.2.2 a
  · exact (dOff R (by omega : 2≤i) (by omega : 2*i<x-2) d).2
  exact fun t => ((R.left (by omega : 2≤i) (by omega : 2*i<x-1)).mp t).1 a

theorem Tile.spill (p : Tile L i x) (R : Laws L) (on : E L i (x-1)) :
    H L i (x-3) ∧ ¬H L i (x-1) ∧ E L (i-1) (x-i) := by
  have hi := p.large
  have up := p.high
  have t := (R.left (by omega : 2≤i) (by omega : 2*i<x-1)).mp on
  have no : ¬H L i (x-1) :=
    fun h => ((R.middle (by omega : 2≤i) (by omega : 2*i<x-1)).mp h).2.2.2.2 on
  have n : ¬D L (i-1) (x-2) := fun d => no ((p.detect R).mpr d)
  refine ⟨?_,no,Classical.byContradiction fun v => t.1 ((p.middle R).mpr v)⟩
  exact Classical.byContradiction fun h => t.2.2.2 ((R.middle (by omega) (by omega)).mpr
    ⟨p.open2,n,p.cross R,h,t.2.1⟩)

theorem Tile.step (p : Tile L i x) (R : Laws L) :
    ¬E L i x ↔ E L i (x-i) ∨ H L i (x-1) ∨ E L i (x-1) := by
  have hi := p.large
  have up := p.high
  rw [R.left (by omega) (by omega)]
  constructor
  · intro no
    exact Classical.byContradiction fun a =>
      no ⟨p.off,fun e => a (.inr (.inr e)),fun t => a (.inl t),
        fun h => a (.inr (.inl h))⟩
  rintro (l|h|e) w
  · exact w.2.2.1 l
  · exact w.2.2.2 h
  exact w.2.1 e

theorem Tile.propagate (p : Tile L i x) (R : Laws L)
    (yes : H L (i-2) (x-2)) (left : D L (i-1) (x-4)) :
    H L i (x-1) := by
  have hi := p.large
  have up := p.high
  have nd : ¬D L (i-2) (x-2) := fun d => (p.lag.2.2.mp d) yes
  apply (p.detect R).mpr
  exact (R.right (by omega) (by omega)).mpr
    ⟨nd,fun v => ((R.right (by omega : 2≤i-1)
      (by omega : 2*(i-1)<x-3)).mp v).2.1 left,p.cross R⟩

#print axioms Tile.middle
#print axioms Tile.supplier
#print axioms Tile.detect
#print axioms Tile.spill
#print axioms Tile.step
#print axioms Tile.propagate
end BCert.Advance.Fast
