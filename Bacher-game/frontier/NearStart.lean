import NearCopy

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


theorem evenWest (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s<p)
    (off : ¬shade L i p (s+1)) :
    E L (i-3) (now i p s-1) ↔ ¬mark L i p s := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := now i p s
  have pu : u=i*p+2*s := rfl
  have py : lag i p s=u-i := rfl
  have B : Band L (i-4) (u-2) := Q.upperBand lo hi
  have n := B.blank R (t:=u-2) (by omega) (by omega) (by omega)
  have o : ¬E L (i-4) (u-1) := by
    apply noPrevious R (by omega) (by omega)
    · apply q1 (b:=p+1) (by omega) <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
    · rw [show u-1-1=u-2 by omega];exact n.2.1
    · rw [show u-1-1=u-2 by omega];exact n.2.2
    · rw [show u-1-2=u-2-1 by omega];exact (B.off R).2
    omega
  have e : ¬E L (i-3) (u-2) := by
    rw [show i-3=i-2-1 by omega]
    apply Q.above.sent _ _ (by omega)
    rw [show i-2-1=i-3 by omega,show p+2-1=p+1 by omega,Nat.mul_succ,Nat.sub_mul]
    omega
  have z : ¬H L (i-3) (u-2) := by
    apply hOff R (by omega) (by omega)
    · rw [show i-3-2=i-4-1 by omega];exact n.2.1
    rw [show i-3-1=i-4 by omega]
    intro d
    have a := B.dLag R d
    rw [show i-4-1=i-5 by omega,show u-2-(i-4)=lag i p (s+1) by unfold lag;omega] at a
    exact off a
  change E L (i-3) (u-1) ↔ _
  rw [R.left (by omega) (by omega),show u-1-1=u-2 by omega,
      show i-3-1=i-4 by omega,show u-1-(i-3)=lag i p s+2 by omega]
  exact ⟨fun v => v.2.2.1,fun n => ⟨o,e,n,z⟩⟩

theorem restart (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s<p)
    (off : ¬shade L i p (s+1)) (old : ¬driver L i (p+2) (s-1))
    (one : driver L i (p+2) s) : mark L i p s := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := now i p s
  have pu : u=i*p+2*s := rfl
  have py : lag i p s=u-i := rfl
  have no := ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<u)).mp one).2.1
  have shut : (u-2)/(i-1)%2=0 := by
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  apply Classical.byContradiction
  intro a
  have north := (Q.evenWest R lo hi off).mpr a
  apply no
  apply (R.left (by omega) (by omega)).mpr
  rw [show i-1-1=i-2 by omega,show u-1-1=u-2 by omega,show u-1-(i-1)=lag i p s by omega]
  simp only [driver,priorSite,Nat.add_sub_cancel] at old
  rw [show i*p+2*(s-1)=u-2 by omega] at old
  refine ⟨?_,old,(Q.rules R lo (by omega)).off,switchOff R (by omega) (by omega) shut⟩
  intro h
  have e := ((R.left (by omega : 2≤i-2) (by omega : 2*(i-2)<u-1)).mp h).1
  rw [show i-2-1=i-3 by omega] at e
  exact e north

theorem begins (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p)
    (one : setAt L i (p+2) s) (off : ¬setAt L i (p+2) (s-1)) :
    sampleBit L i p s := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := now i p s
  have pu : u=i*p+2*s := rfl
  have py : lag i p s=u-i := rfl
  have start := Q.toBack.start R (r:=s) (by omega) (by omega) one off
  have v := (Q.pair R lo hi).2.mp start.2.2
  have no : ¬mark L i p s := fun h => start.2.1 ((Q.copy R lo hi h).mp start.2.2)
  have z := Q.rules R lo hi
  apply Classical.byContradiction
  intro h
  apply v.2
  apply (R.left (by omega) (by omega)).mpr
  rw [show i-2-1=i-3 by omega,show lag i p s+2-(i-2)=before i p s by unfold before;omega]
  exact ⟨no,z.east,h,z.mix⟩

#print axioms evenWest
#print axioms restart
#print axioms begins
end Near
end BCert.Advance.Fast
