import NearMark

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


theorem firstLag (Q : Near L i p) (R : Laws L) (sp : spot L i p s) :
    E L (i-4) (before i p s-2) ∧ E L (i-5) (lowAt i p s) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let v := before i p s
  have pv : v=i*p+2*s-2*i+4 := rfl
  have py : lag i p s=i*p+2*s-i := rfl
  have lo := sp.1
  have hi := sp.2.1
  have b : Band L (i-4) (v-2) :=
    Q.lowerBand (s:=s) (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega)
  have m := (R.middle (by omega : 2≤i-3) (by omega : 2*(i-3)<v-2)).mp (Q.mixed R sp)
  rw [show i-3-1=i-4 by omega] at m
  have z := b.blank R (t:=v-2) (by omega) (by omega) (by omega)
  have prev := b.off R
  constructor
  · apply Classical.byContradiction
    intro no
    exact m.2.2.1 ((R.middle (by omega) (by omega)).mpr
      ⟨b.open2 _ (by omega) (by omega),z.2.1,z.2.2,prev.2,no⟩)
  have d : D L (i-4) (v-2-1) := Classical.byContradiction fun no =>
    m.2.1 ((R.right (by omega) (by omega)).mpr ⟨z.2.1,no,m.2.2.1⟩)
  have e := b.dLag R d
  rwa [show i-4-1=i-5 by omega,show v-2-(i-4)=lowAt i p s by unfold lowAt;omega] at e

theorem lowerRead (Q : Near L i p) (R : Laws L) (sp : spot L i p s) :
    endRead L (i-6) p (s-4) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have hi := sp.2.1
  have lo := sp.1
  have d := Q.middleGrid.earlier.toTop
  rw [show i-5-1=i-6 by omega] at d
  apply (d.final (s-4)).mpr
  rw [show site (i-6) p (s-4)=lowAt i p s by
    unfold site lowAt;rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul];omega]
  have bad := ((R.left (by omega : 2≤i-5)
    (by unfold lowAt;omega : 2*(i-5)<lowAt i p s)).mp (Q.firstLag R sp).2).1
  rwa [show i-5-1=i-6 by omega] at bad

theorem isolated (Q : Near L i p) (R : Laws L) (sp : spot L i p s) :
    spike (watch L i p) s := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let v := before i p s
  have pv : v=i*p+2*s-2*i+4 := rfl
  have py : lag i p s=i*p+2*s-i := rfl
  have lo := sp.1
  have hi := sp.2.1
  have off := sp.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro yes
    have n := (Q.align R (by omega) (by omega) off).mp yes
    rw [show before i p (s-2)+2=before i p s-2 by unfold before;omega] at n
    exact n (Q.firstLag R sp).1
  · apply (Q.align R (by omega) (by omega) (Q.later R (by omega) (by omega) off)).mpr
    have a := ((R.left (by omega : 2≤i-3) (by omega : 2*(i-3)<v)).mp (Q.ordinary R sp)).1
    rw [show before i p (s-1)+2=v by unfold before;omega]
    rwa [show i-3-1=i-4 by omega] at a
  have a := ((R.left (by omega : 2≤i-3)
    (by omega : 2*(i-3)<lag i p s+2)).mp sp.2.2.2.2.2).1
  rw [show i-3-1=i-4 by omega] at a
  exact a

theorem paid (Q : Near L i p) (R : Laws L) (sp : spot L i p s) :
    matchAt (beam L i (p+2)) (watch L i p) (fun j => endRead L (i-6) p (j-2)) s := by
  have on := sp.2.2.2.2.2
  have off := sp.2.2.2.1
  have m := Q.lowerRead R sp
  rw [show s-4=s-2-2 by omega] at m
  exact ⟨fun y => off ((Q.copy R (by have := sp.1;omega)
    (by have := sp.2.1;omega) on).mpr y),off,Q.isolated R sp,m⟩

#print axioms firstLag
#print axioms lowerRead
#print axioms isolated
#print axioms paid
end Near
end BCert.Advance.Fast
