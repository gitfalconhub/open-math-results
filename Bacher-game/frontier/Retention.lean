import SecondRules

namespace BCert.Second
variable {p : Field} {i j : Nat}

/-- Backwards through a missing odd-time change. -/
theorem restore (l : Laws p) (hi : 3 ≤ i) (hj : 3*i<j)
    (ne : ¬p.E (i-1) (j-i)) (nw : ¬p.E i (j-i-1)) (nm : ¬p.H i (j-i-1))
    (h : p.E i j) : p.E i (j-2*i) := by
  have zero := ((l.e (by omega) (by omega)).mp h).2.2.1
  apply Classical.byContradiction
  intro z
  exact zero ((l.e (by omega) (by omega)).mpr
    ⟨ne,nw,by rw [show j-i-i=j-2*i by omega]; exact z,nm⟩)

/-- A zero between two ones can only be new if an ordinary or a mixed
    entry in the previous row survives at the intervening time. -/
theorem retainZero (l : Laws p) (hi : 4 ≤ i) (hj : 4*i+2≤j)
    (q : ((j-1)/i)%2=0) (q' : ((j-2)/(i-1))%2=0)
    (ne : ¬p.E (i-1) (j-i)) (nh : ¬p.H (i-1) (j-i))
    (a : p.E i (j-2)) (b : ¬p.E i j)
    (c : p.E i (j-2*i+2)) : ¬p.E i (j-2*i) := by
  intro old
  have lag : ¬p.E i (j-i) := by
    intro h
    have no := ((l.e (by omega) (by omega)).mp h).2.2.1
    rw [show j-i-i=j-2*i by omega] at no
    exact no old
  have west : ¬p.E i (j-1) :=
    fun h => ((l.e (by omega) (by omega)).mp h).2.1 a
  have up : p.E (i-1) j := by
    apply Classical.byContradiction
    intro z
    exact b ((l.e (by omega) (by omega)).mpr ⟨z,west,lag,l.ban (by omega) q⟩)
  have u := ((l.e (by omega) (by omega)).mp up)
  have u0 := ((l.e (by omega) (by omega)).mp a).1
  have diag : p.E (i-2) (j-1) := by
    apply Classical.byContradiction
    intro z
    apply u.2.1
    rw [l.e (by omega) (by omega),show i-1-1=i-2 by omega,
      show j-1-(i-1)=j-i by omega,show j-1-1=j-2 by omega]
    exact ⟨z,u0,ne,l.ban (by omega) q'⟩
  have d := ((l.e (by omega) (by omega)).mp diag).2.2.1
  have z := ((l.e (by omega) (by omega)).mp c).1
  have bad := u.2.2.1
  rw [show j-1-(i-2)=j-i+1 by omega] at d
  rw [show j-(i-1)=j-i+1 by omega] at bad
  apply bad
  rw [l.e (by omega) (by omega),show i-1-1=i-2 by omega,
      show j-i+1-(i-1)=j-2*i+2 by omega]
  exact ⟨d,ne,z,nh⟩

#print axioms restore
#print axioms retainZero
end BCert.Second
