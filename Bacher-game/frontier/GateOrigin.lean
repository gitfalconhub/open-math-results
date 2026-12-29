import GateEntry

/-! At the first site the translated row of the preceding
four-pile word provides the missing west exclusion. -/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {m p : Nat}

theorem EdgeZone.cornerZero (Q : EdgeZone L m p) (R : Laws L)
    (B : Back L (m-1) p) (x : Nat) (whereX : x=gateStart m p) :
    ¬E L m (x+1) := by
  obtain ⟨hm,om,big,gt,en⟩ := Q.space
  have idx := Q.idx
  have span := Q.mp
  have ep := Q.ep
  have p8 := Q.big
  have ev := Q.parity
  have odd : x%2=1 := by omega
  have gate : x/m%2=1 := oddRange (by omega) (by omega) ep (by change gateStart m p ≤ x;omega) (by omega)
  have shut : (x-1)/m%2=0 := by
    apply q0 (b:=p-2) (by omega)
    · rw [Nat.mul_sub];omega
    rw [show p-2+1=p-1 by omega]
    exact (by change x-1<gateStart m p;omega)
  have o := Q.hZero R (x:=x) (by omega) (by omega) odd
  intro one
  have a := (R.left (by omega : 2≤m) (by omega : 2*m<x+1)).mp one
  have d : D L (m-1) x := Classical.byContradiction fun no =>
    a.2.2.2 ((R.middle (by omega) (by omega)).mpr ⟨gate,no,o,
      switchOff R (by omega) (by omega) shut,a.2.1⟩)
  have act := Q.lag R (by omega) (by omega) odd d
  have left : E L (m-1) x := by
    apply Classical.byContradiction
    intro no
    apply a.1
    apply (R.left (by omega) (by omega)).mpr
    rw [show x+1-(m-1)=x-(m-2) by omega]
    exact ⟨(Q.blank R (by omega) (by omega) (by omega)).1,no,fun y =>
      ((R.left (by omega : 2≤m-1) (by omega : 2*(m-1)<x-(m-2))).mp y).1 act,o⟩
  have qh : (x-1)/(m-1)%2=1 := by
    apply oddRange (by omega) (by omega) ep
    · rw [Nat.mul_sub,Nat.mul_one];rw [Nat.sub_mul] at gt ⊢;omega
    rw [Nat.sub_mul] at gt ⊢;omega
  have top := Q.blank R (x:=x-1) (by omega) (by omega) (by omega)
  have h : H L (m-1) (x-2) :=
    Classical.byContradiction fun no =>
      noPrevious R (by omega) (by omega) qh top.2.1 top.2.2 no (by omega) left
  have g := evenOff (Q.height (x:=x-2) (by omega)) (by omega) (by omega)
  have v : D L (m-2) (x-3) :=
    Classical.byContradiction fun no => hOff R (i:=m-1) (t:=x-2) (by omega) (by omega) g.2.1 no h
  have z := evenOn (Q.height (x:=x-3) (by omega)) (by omega) (by omega)
  have lag : E L (m-3) (x-3-(m-3)) := by
    have dn := ((R.right (by omega : 2≤m-2) (by omega : 2*(m-2)<x-3)).mp v).1
    have mix : H L (m-3) (x-3) := Classical.byContradiction fun no => dn (z.2.2.mpr no)
    exact Classical.byContradiction fun no => (z.2.1.mp mix).2 (z.1.mpr no)
  have loc : priorSite (m-1) p (p/2)=x-(m-2) := by
    unfold priorSite
    rw [Nat.mul_sub,Nat.sub_mul,Nat.sub_mul]
    omega
  have no := B.exclusion R (r:=p/2) (by omega) (by omega) (by rw [loc];exact act)
  rw [loc,show x-(m-2)-2=x-3-(m-3) by omega] at no
  exact no lag

theorem EdgeZone.noOne (Q : EdgeZone L m p) (R : Laws L)
    (B : Back L (m-1) p) : ¬flat L m p 1 := by
  intro one
  have u := Q.space
  have h := (Q.demand R (by omega : 1≤1) (by omega) (Q.noFirst R) one).1
  rw [show gateStart m p+2*1-1=gateStart m p+1 by omega] at h
  exact Q.cornerZero R B _ rfl h

#print axioms EdgeZone.cornerZero
#print axioms EdgeZone.noOne
end BCert.Advance.Fast
