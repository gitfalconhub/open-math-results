import NearTight

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


def spot (L : Field) (i p : Nat) : Word := fun j =>
  7≤j ∧ 2*j<p ∧ ¬shade L i p (j-2) ∧ ¬beam L i (p+2) j ∧
    ¬mark L i p (j-1) ∧ mark L i p j

theorem later (Q : Near L i p) (R : Laws L) (le : r≤s) (hi : 2*s≤p+2)
    (off : ¬shade L i p r) : ¬shade L i p s :=
  fun v => off (Q.earlierShade R le hi v)

theorem topWest (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p)
    (off : ¬shade L i p s) : ¬E L (i-4) (lag i p s+1) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  intro e
  have d := ((R.left (by omega : 2≤i-4)
    (by unfold lag;omega : 2*(i-4)<lag i p s+1)).mp e).1
  rw [show i-4-1=i-5 by omega] at d
  exact d (Q.lightUp R lo hi off)

theorem align (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s<p)
    (off : ¬shade L i p s) : watch L i p s ↔ ¬E L (i-4) (before i p s+2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let v := before i p s
  have pv : v=i*p+2*s-2*i+4 := rfl
  have py : lag i p s=i*p+2*s-i := rfl
  have shut : (lag i p s+1)/(i-4)%2=0 := by
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  have n : ¬E L (i-5) (lag i p s+2) := by
    rw [show lag i p s+2=lag i p (s+1) by unfold lag;omega]
    exact Q.later R (by omega) (by omega) off
  unfold watch
  rw [R.left (by omega) (by omega),show i-4-1=i-5 by omega,
    show lag i p s+2-(i-4)=before i p s+2 by unfold before;omega]
  exact ⟨fun v => v.2.2.1,fun z =>
    ⟨n,Q.topWest R lo (by omega) off,z,switchOff R (by omega) (by omega) shut⟩⟩

theorem ordinary (Q : Near L i p) (R : Laws L) (sp : spot L i p s) :
    E L (i-3) (before i p s) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let v := before i p s
  have pv : v=i*p+2*s-2*i+4 := rfl
  have py : lag i p s=i*p+2*s-i := rfl
  obtain ⟨lo,hi,init,_,zero,one⟩ := sp
  have shut : lag i p s/(i-3)%2=0 := by
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  have no := ((R.left (by omega : 2≤i-3)
    (by omega : 2*(i-3)<lag i p s+2)).mp one).2.1
  apply Classical.byContradiction
  intro n
  apply no
  change E L (i-3) (lag i p s+1)
  apply (R.left (by omega) (by omega)).mpr
  rw [show i-3-1=i-4 by omega,show lag i p s+1-(i-3)=before i p s by unfold before;omega]
  unfold mark at zero
  rw [show lag i p (s-1)+2=lag i p s by unfold lag;omega] at zero
  exact ⟨Q.topWest R (by omega) (by omega) (Q.later R (by omega) (by omega) init),
    zero,n,switchOff R (by omega) (by omega) shut⟩

theorem mixed (Q : Near L i p) (R : Laws L) (sp : spot L i p s) :
    H L (i-3) (before i p s-2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let v := before i p s
  have pv : v=i*p+2*s-2*i+4 := rfl
  have py : lag i p s=i*p+2*s-i := rfl
  have lo := sp.1
  have hi := sp.2.1
  have B := Q.lowerBand (s:=s) (z:=v) (by omega) (by omega)
    (by change v-2≤v;omega) (by change v≤v+2;omega) (by omega)
  have n := (R.left (by omega : 2≤i-3) (by omega : 2*(i-3)<v)).mp (Q.ordinary R sp)
  rw [show i-3-1=i-4 by omega] at n
  have lagOn : E L (i-4) (v-(i-4)) :=
    Classical.byContradiction fun no => n.1 ((B.toggle R).mpr no)
  have a := ((R.left (by omega : 2≤i-4) (by omega : 2*(i-4)<v-(i-4))).mp lagOn).1
  have shut : (v-1)/(i-3)%2=1 := by
    apply oddRange (by omega) (by omega) ep <;>
      simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_one] <;> omega
  apply Classical.byContradiction
  intro o
  apply n.2.2.2
  apply (R.middle (by omega) (by omega)).mpr
  rw [show i-3-1=i-4 by omega,show v-1-1=v-2 by omega]
  exact ⟨shut,fun e => a (B.dLag R e),(B.off R).2,o,n.2.1⟩

#print axioms align
#print axioms ordinary
#print axioms mixed
end Near
end BCert.Advance.Fast
