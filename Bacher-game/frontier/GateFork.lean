import GateEdge

namespace BCert.Advance.Fast
open Field
variable {L : Field} {m p t y : Nat}

structure Fork (L : Field) (m t : Nat) : Prop where
  west : E L (m-1) (t-1)
  hit : H L m (t-1)
  trigger : D L (m-1) (t-2)
  right : ¬E L (m-1) (t+1)
  old : E L (m-1) (t-(m-2))
  left : E L (m-2) (t-(m-2)-2)
  deep : E L (m-1) (t-(m-2)-m)

/-- When the preceding even column is hit, its last two possible
    lag blockers cannot both be zero. -/
theorem oldTurn (R : Laws L) (hm : 8≤m) (large : 4*m<y)
    (closed : (y-2)/(m-1)%2=0)
    (left : E L (m-2) (y-2)) (old : E L (m-1) y) :
    E L (m-1) (y-m) := by
  have h := ((R.left (by omega : 2≤m-1) (by omega : 2*(m-1)<y)).mp old).2.1
  apply Classical.byContradiction
  intro no
  apply h
  apply (R.left (by omega) (by omega)).mpr
  rw [show y-1-(m-1)=y-m by omega]
  exact ⟨fun x => ((R.left (by omega : 2≤m-2) (by omega : 2*(m-2)<y-1)).mp x).2.1 left,
    fun x => ((R.left (by omega : 2≤m-1) (by omega : 2*(m-1)<y-2)).mp x).1 left,
    no,switchOff R (by omega) (by omega) closed⟩

theorem EdgeZone.fork (Q : EdgeZone L m p) (R : Laws L)
    (lo : gateStart m p+2 ≤ t) (hi : t ≤ (m-2)*p+1)
    (odd : t%2=1) (one : E L m (t+1)) : Fork L m t := by
  obtain ⟨hm,om,big,gt,en⟩ := Q.space
  have p8 := Q.big
  have idx := Q.idx
  have qh : (t-1)/(m-1)%2=1 := by
    apply oddRange (by omega) (by omega) Q.ep
    · rw [Nat.mul_sub,Nat.mul_one];rw [Nat.sub_mul] at gt ⊢;omega
    rw [Nat.sub_mul] at hi ⊢;omega
  have mhi : t<m*p := by rw [Nat.sub_mul] at hi;omega
  have qm : t/m%2=1 := oddRange (by omega) (by omega) Q.ep
    (by change gateStart m p ≤ t;omega) mhi
  have top := Q.blank R (x:=t-1) (by omega) (by omega) (by omega)
  have left := Q.hZero R (x:=t-2) (by omega) (by omega) (by omega)
  have mix := Q.hZero R (x:=t) (by omega) hi odd
  have eh : ¬E L (m-1) t :=
    noPrevious R (by omega) (by omega) qh top.2.1 top.2.2 left (by omega)
  have v := (R.left (by omega : 2≤m) (by omega : 2*m<t+1)).mp one
  have old : E L (m-1) (t-(m-2)) := by
    apply Classical.byContradiction
    intro no
    apply v.1
    apply (R.left (by omega) (by omega)).mpr
    rw [show t+1-(m-1)=t-(m-2) by omega]
    exact ⟨(Q.blank R (by omega) (by omega) (by omega)).1,eh,no,mix⟩
  have dn : ¬D L (m-1) t := fun d =>
    ((R.left (by omega : 2≤m-1) (by omega : 2*(m-1)<t-(m-2))).mp old).1
      (Q.lag R (by omega) hi odd d)
  have hit : H L m (t-1) :=
    Classical.byContradiction fun no =>
      v.2.2.2 ((R.middle (by omega) (by omega)).mpr ⟨qm,dn,mix,no,v.2.1⟩)
  have bad := (R.middle (by omega : 2≤m) (by omega : 2*m<t-1)).mp hit
  have west : E L (m-1) (t-1) :=
    Classical.byContradiction fun no =>
      bad.2.2.1 ((R.middle (by omega) (by omega)).mpr ⟨qh,top.2.1,top.2.2,left,no⟩)
  have trigger : D L (m-1) (t-2) :=
    Classical.byContradiction fun no =>
      bad.2.1 ((R.right (by omega) (by omega)).mpr ⟨top.2.1,no,bad.2.2.1⟩)
  have before := Q.lag R (x:=t-2) (by omega) (by omega) (by omega) trigger
  rw [show t-2-(m-2)=t-(m-2)-2 by omega] at before
  refine ⟨west,hit,trigger,v.1,old,before,oldTurn R (by omega) (by omega) ?_ before old⟩
  apply q0 (b:=p-2) (by have := Q.ep;omega)
  all_goals
    rw [Nat.sub_mul] at gt hi
    simp only [Nat.mul_succ,Nat.sub_mul,Nat.mul_sub];omega

#print axioms oldTurn
#print axioms EdgeZone.fork
end BCert.Advance.Fast
