import GateTest

/-! Transport a mixed entry backwards along the zeros of the
control word and an ordinary entry forwards over the same sites. -/
namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {m p j t s : Nat}

def returnBit (L : Field) (m p : Nat) : Word :=
  fun j => H L m (gateStart m p+2*j+1)

theorem EdgeZone.entry (Q : EdgeZone L m p) (R : Laws L)
    (lo : 2≤t) (fit : 2*t<m) (off : ¬flat L m p (t-1)) (on : flat L m p t) :
    returnBit L m p (t-2) := by
  have ⟨_,om,_,_,en⟩ := Q.space
  have span := Q.mp
  have ep := Q.parity
  obtain ⟨lag,hi⟩ := Q.demand R (by omega) fit off on
  have f := Q.fork R (t:=gateStart m p+2*t-2) (by omega) (by omega)
    (by omega) (by rwa [show gateStart m p+2*t-2+1=gateStart m p+2*t-1 by omega])
  unfold returnBit
  rw [show gateStart m p+2*(t-2)+1=gateStart m p+2*t-2-1 by omega]
  exact f.hit

theorem EdgeZone.backOne (Q : EdgeZone L m p) (R : Laws L)
    (hi : 2*j+2≤p) (zero : ¬control L m p j)
    (hit : returnBit L m p (j+1)) : returnBit L m p j := by
  obtain ⟨hm,om,bg,_,en⟩ := Q.space
  have p8 := Q.big
  have size := Q.idx
  have span := Q.mp
  have ep := Q.parity
  let v := gateStart m p+2*j+1
  have pv : v=gateStart m p+2*j+1 := rfl
  have prev := (Q.blank R (x:=v) (by omega) (by omega) (by omega)).2.1
  have now := (Q.blank R (x:=v+2) (by omega) (by omega) (by omega)).2.1
  have e : E L (m-1) v := Classical.byContradiction fun no => zero ((Q.align j).mpr no)
  unfold returnBit at hit
  rw [show gateStart m p+2*(j+1)+1=v+2 by omega] at hit
  have h := (R.middle (by omega : 2≤m) (by omega : 2*m<v+2)).mp hit
  have up : D L (m-1) (v+1) := by
    apply Classical.byContradiction
    intro no
    apply h.2.1
    apply (R.right (by omega) (by omega)).mpr
    rw [show m-1-1=m-2 by omega]
    exact ⟨now,no,h.2.2.1⟩
  have d : ¬D L (m-1) v :=
    ((R.right (by omega : 2≤m-1) (by omega : 2*(m-1)<v+1)).mp up).2.1
  have z : ¬H L (m-1) v := fun mix =>
    ((R.middle (by omega : 2≤m-1) (by omega : 2*(m-1)<v)).mp mix).2.2.2.2 e
  have pre : D L (m-1) (v-1) := by
    apply Classical.byContradiction
    intro no
    apply d
    apply (R.right (by omega) (by omega)).mpr
    rw [show m-1-1=m-2 by omega]
    exact ⟨prev,no,z⟩
  have openQ := oddRange (by omega : 3≤m) (by omega) Q.ep
    (by change gateStart m p≤v;omega) (by omega)
  exact (R.middle (by omega : 2≤m) (by omega : 2*m<v)).mpr
    ⟨openQ,d,z,(dOff R (by omega) (by omega) pre).2,
      fun a => ((R.left (by omega : 2≤m) (by omega : 2*m<v)).mp a).1 e⟩

theorem EdgeZone.ahead (Q : EdgeZone L m p) (R : Laws L)
    (hi : 2*(j+1)<m) (one : flat L m p j) (hit : returnBit L m p j)
    (off : ¬control L m p (j+1)) : flat L m p (j+1) := by
  have ⟨hm,_,bg,_,en⟩ := Q.space
  have span := Q.mp
  have gate : (m*p+2*j+1)/m%2=0 :=
    q0 Q.ep (by omega : m*p ≤ m*p+2*j+1) (by rw [Nat.mul_succ];omega)
  unfold flat
  apply (R.left (by omega) (by omega)).mpr
  refine ⟨off,?_,?_,?_⟩
  · rw [show m*p+2*(j+1)-1=m*p+2*j+1 by omega]
    exact fun v => ((R.left (by omega : 2≤m) (by omega : 2*m<m*p+2*j+1)).mp v).2.1 one
  · rw [show m*p+2*(j+1)-m=gateStart m p+2*j+2 by omega]
    exact fun v => ((R.left (by omega : 2≤m)
      (by omega : 2*m<gateStart m p+2*j+2)).mp v).2.2.2 hit
  rw [show m*p+2*(j+1)-1=m*p+2*j+1 by omega]
  exact switchOff R (by omega) (by omega) gate

#print axioms EdgeZone.entry
#print axioms EdgeZone.backOne
#print axioms EdgeZone.ahead
end BCert.Advance.Fast
