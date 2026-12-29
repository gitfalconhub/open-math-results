import EarlyCharge

namespace BCert.Advance.Fast
open Field
variable {L : Field} {i b r : Nat}

/-- The extra ordinary signal in the row directly above. -/
def driver (L : Field) (i b : Nat) (r : Nat) := E L (i-1) (priorSite i b r)

theorem Top.read_north (p : Top L i b) (hr : 1≤r) (fit : 2*r<i)
    (g : beam L i b r) : E L (i-2) (priorSite i b r) := by
  have x := (p.tile hr fit).lag
  have lit := (p.light hr fit).mpr g
  rw [← p.old_eq,show site i b r-i=site i b r-2-(i-2) by
    have := p.large;omega]
  exact Classical.byContradiction fun no => (x.2.1.mp lit).2 (x.1.mpr no)

theorem Top.exclude (p : Top L i b) (R : Laws L)
    (hr : 1≤r) (fit : 2*r<i) (g : beam L i b r) : ¬driver L i b r := by
  have hi := p.large
  have size := p.size
  have h : 2*i < priorSite i b r := by
    rw [←p.old_eq]
    unfold site;omega
  exact fun a => ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<priorSite i b r)).mp a).1
    (p.read_north hr fit g)

theorem Back.double (p : Back L i b) (R : Laws L)
    (lo : 2*r+3*b ≥ i+9) (fit : 2*(r+b-1) ≤ i)
    (v : driver L i b r) : ¬beam L i b (r-1) ∧ ¬beam L i b r := by
  have up := p.upper
  have l := p.low
  refine ⟨fun a => p.exclusion R lo fit v ?_,fun g => p.toTop.exclude R (by omega) (by omega) g v⟩
  · rw [show priorSite i b r-2=priorSite i b (r-1) by unfold priorSite;omega]
    exact p.toTop.read_north (by omega) (by omega) a

theorem Top.fresh (p : Top L i b) (R : Laws L)
    (hr : 2≤r) (fit : 2*r<i)
    (on : setAt L i b r) (off : ¬setAt L i b (r-1)) : driver L i b (r-1) := by
  have m := (p.tile (by omega) fit).detect R
  have n := p.tile (by omega : 1≤r-1) (by omega)
  have v := (m.mp on)
  have hi := p.large
  have high := (p.tile (by omega) fit).high
  have nd : ¬D L (i-1) (site i b r-3) :=
    ((R.right (by omega : 2≤i-1) (by omega : 2*(i-1)<site i b r-2)).mp v).2.1
  rw [show site i b r-3=site i b (r-1)-1 by unfold site;omega] at nd
  have src : H L (i-1) (site i b (r-1)-1) := by
    have h := n.high
    exact Classical.byContradiction fun no => nd ((R.right (by omega) (by omega)).mpr
      ⟨n.odd.2,fun w => off ((n.detect R).mpr w),no⟩)
  have h := n.high
  have blank := ((R.middle (by omega : 2≤i-1)
    (by omega : 2*(i-1)<site i b (r-1)-1)).mp src).2.2.2.2
  unfold driver
  rw [←p.old_eq]
  exact Classical.byContradiction fun no => blank ((n.middle R).mpr no)

#print axioms Top.read_north
#print axioms Top.exclude
#print axioms Back.double
#print axioms Top.fresh
end BCert.Advance.Fast
