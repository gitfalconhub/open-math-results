import NearSeek

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


def returns (L : Field) (i p : Nat) : Word := fun s => H L (i-3) (before i p s+2)

theorem backOne (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s+2≤p)
    (off : ¬shade L i p s) (zero : ¬watch L i p s)
    (hit : returns L i p (s+1)) : returns L i p s := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let v := before i p s+2
  have pv : v=i*p+2*s-2*i+4+2 := rfl
  have next : before i p (s+1)+2=v+2 := by unfold before;omega
  have b1 : Band L (i-4) v := Q.lastBand (by omega) (by omega)
  have b2 : Band L (i-4) (v+2) := next ▸ Q.lastBand (s:=s+1) (by omega) hi
  have no := (b1.blank R (t:=v) (by omega) (by omega) (by omega)).2.1
  have later := (b2.blank R (t:=v+2) (by omega) (by omega) (by omega)).2.1
  have e : E L (i-4) v := Classical.byContradiction fun n =>
    zero ((Q.align R lo (by omega) off).mpr n)
  unfold returns at hit
  rw [next] at hit
  have z := (R.middle (by omega : 2≤i-3) (by omega : 2*(i-3)<v+2)).mp hit
  rw [show i-3-1=i-4 by omega] at z
  have u : D L (i-4) (v+1) := Classical.byContradiction fun n =>
    z.2.1 ((R.right (by omega) (by omega)).mpr ⟨later,n,z.2.2.1⟩)
  have d : ¬D L (i-4) v := ((R.right (by omega : 2≤i-4) (by omega : 2*(i-4)<v+1)).mp u).2.1
  have o : ¬H L (i-4) v := fun mix =>
    ((R.middle (by omega : 2≤i-4) (by omega : 2*(i-4)<v)).mp mix).2.2.2.2 e
  have prev : D L (i-4) (v-1) := Classical.byContradiction fun n =>
    d ((R.right (by omega) (by omega)).mpr ⟨no,n,o⟩)
  have gate : v/(i-3)%2=1 := by
    apply oddRange (by omega) (by omega) ep <;>
      simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_one] <;> omega
  change H L (i-3) v
  apply (R.middle (by omega) (by omega)).mpr
  rw [show i-3-1=i-4 by omega]
  rw [show i-4=i-3-1 by omega] at prev
  refine ⟨gate,d,o,(dOff R (by omega) (by omega) prev).2,?_⟩
  intro m
  have a := ((R.left (by omega : 2≤i-3) (by omega : 2*(i-3)<v)).mp m).1
  rw [show i-3-1=i-4 by omega] at a
  exact a e

theorem ahead (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s+2≤p)
    (one : mark L i p s) (hit : returns L i p s)
    (off : ¬watch L i p (s+1)) : mark L i p (s+1) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let v := before i p s
  have pv : v=i*p+2*s-2*i+4 := rfl
  have py : lag i p s=i*p+2*s-i := rfl
  have sy : lag i p (s+1)=lag i p s+2 := by unfold lag;omega
  have closed : (lag i p s+3)/(i-3)%2=0 := by
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  unfold mark
  apply (R.left (by omega) (by omega)).mpr
  rw [show i-3-1=i-4 by omega]
  refine ⟨off,?_,?_,?_⟩
  · rw [show lag i p (s+1)+2-1=lag i p s+3 by omega]
    exact fun t => ((R.left (by omega : 2≤i-3) (by omega : 2*(i-3)<lag i p s+3)).mp t).2.1 one
  · rw [show lag i p (s+1)+2-(i-3)=v+3 by omega]
    exact fun t => ((R.left (by omega : 2≤i-3) (by omega : 2*(i-3)<v+3)).mp t).2.2.2 hit
  rw [show lag i p (s+1)+2-1=lag i p s+3 by omega]
  exact switchOff R (by omega) (by omega) closed

#print axioms backOne
#print axioms ahead
end Near
end BCert.Advance.Fast
