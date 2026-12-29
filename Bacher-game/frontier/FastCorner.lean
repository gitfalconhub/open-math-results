import EarlyModel

/-!
At the first column of an odd quotient the immediately preceding
gate is closed. Even if the north D entry has the wrong parity,
a second lag forces the north E entry that is needed instead.
-/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {g u x : Nat}

theorem close_above (R : Laws L) (hg : 6≤g) (big : 3*g+2≤x)
    (u1 : (x-1)/(g-1)%2=1)
    (odd : ¬D L (g-2) (x-1) ∧ ¬H L (g-2) (x-1))
    (low : EvenRule L (g-2) (x-2)) :
    ¬E L (g-1) x := by
  have ban : ¬H L (g-1) (x-2) := by
    intro h
    have q := (R.middle (by omega : 2≤g-1) (by omega : 2*(g-1)<x-2)).mp h
    exact q.2.1 (low.2.2.mpr q.2.2.1)
  exact noPrevious R (by omega) (by omega) u1 odd.1 odd.2 ban (by omega)

theorem corner (R : Laws L) (hg : 6≤g) (big : 3*g+2≤u) (eg : g%2=0) (eu : u%2=0)
    (a : u/g%2=1) (b : (u-1)/g%2=0) (c : (u-1)/(g-1)%2=1)
    (before : ∀ j ≥ u-2, Regular L (g-2) j) :
    ¬E L g (u+1) := by
  have hu := evenOn (before u (by omega)) (by omega) eu
  have hn := evenOff (before (u+1) (by omega)) (by omega) (by omega)
  have last := evenOff (before (u-1) (by omega)) (by omega) (by omega)
  have minus := evenOn (before (u-2) (Nat.le_refl _)) (by omega) (by omega)
  have zero := close_above R hg big c ⟨last.2.1,last.2.2⟩ minus
  have closed := switchOff R (by omega : 2 ≤ g) (by omega : 2*g<u-1) b
  intro one
  have e := (R.left (by omega : 2 ≤ g) (by omega : 2*g<u+1)).mp one
  have uh : ¬H L (g-1) u := by
    intro v
    have f := (R.middle (by omega : 2 ≤ g-1) (by omega : 2*(g-1)<u)).mp v
    exact f.2.1 (hu.2.2.mpr f.2.2.1)
  have dd : D L (g-1) u := by
    apply Classical.byContradiction
    intro no
    exact e.2.2.2 ((R.middle (by omega) (by omega)).mpr ⟨a,no,uh,closed,e.2.1⟩)
  have nd := ((R.right (by omega : 2 ≤ g-1) (by omega : 2*(g-1)<u)).mp dd).1
  have mix : H L (g-2) u := Classical.byContradiction fun no => nd (hu.2.2.mpr no)
  have lag : E L (g-2) (u-(g-2)) :=
    Classical.byContradiction fun no => (hu.2.1.mp mix).2 (hu.1.mpr no)
  have no : ¬E L (g-1) (u+1-(g-1)) := by
    rw [show u+1-(g-1)=u-(g-2) by omega]
    exact fun v => ((R.left (by omega : 2≤g-1)
      (by omega : 2*(g-1)<u-(g-2))).mp v).1 lag
  exact e.1 ((R.left (by omega) (by omega)).mpr ⟨hn.1,zero,no,uh⟩)

/-- A second way to obstruct the proposed collision of ordinary bits. -/
theorem protrusion (R : Laws L) (hg : 6≤g) (big : 3*g+2≤x)
    (above : D L (g-1) (x-2)) (hot : (x-2)/(g+1)%2=1)
    (off : H L (g+2) (x-2))
    (north : ¬E L g (x+g)) (cold : (x+g-1)/(g+1)%2=0) :
    ¬E L (g+1) (x+g+1) := by
  have none := dOff R (by omega : 2≤g) (by omega : 2*g<x-2) above
  have a := (R.middle (by omega : 2≤g+2) (by omega : 2*(g+2)<x-2)).mp off
  have d : D L (g+1) (x-3) := by
    apply Classical.byContradiction
    intro no
    exact a.2.1 ((R.right (by omega) (by omega)).mpr ⟨none.1,no,a.2.2.1⟩)
  have b : E L (g+1) (x-2) := by
    apply Classical.byContradiction
    intro no
    exact a.2.2.1 ((R.middle (by omega) (by omega)).mpr
      ⟨hot,none.1,none.2,((R.right (by omega : 2≤g+1)
        (by omega : 2*(g+1)<x-3)).mp d).2.2,no⟩)
  have old : ¬E L (g+1) (x-1) :=
    fun q => ((R.left (by omega : 2≤g+1) (by omega : 2*(g+1)<x-1)).mp q).2.1 b
  have lag : ¬E L (g+1) (x+g-1) := by
    intro q
    have t := ((R.left (by omega : 2≤g+1) (by omega : 2*(g+1)<x+g-1)).mp q).2.2.1
    rw [show x+g-1-(g+1)=x-2 by omega] at t
    exact t b
  have live : E L (g+1) (x+g) := by
    apply (R.left (by omega) (by omega)).mpr
    rw [show x+g-(g+1)=x-1 by omega]
    exact ⟨north,lag,old,switchOff R (by omega) (by omega) cold⟩
  exact fun q => ((R.left (by omega : 2≤g+1) (by omega : 2*(g+1)<x+g+1)).mp q).2.1 live

#print axioms protrusion
#print axioms close_above
#print axioms corner
end BCert.Advance.Fast
