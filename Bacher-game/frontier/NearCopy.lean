import NearLag

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


theorem pair (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p) :
    (E L (i-2) (now i p s-1) ↔
      ¬E L (i-3) (now i p s-1) ∧ ¬beam L i (p+2) (s-1)) ∧
    (beam L i (p+2) s ↔
      ¬E L (i-2) (now i p s-1) ∧ ¬E L (i-2) (lag i p s+2)) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := now i p s
  have pu : u=i*p+2*s := rfl
  have py : lag i p s=u-i := rfl
  have shut : ∀ t, u-2≤t → t≤u → ¬H L (i-2) t := by
    intro t l r
    apply switchOff R (by omega) (by omega)
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  have clear : ¬E L (i-2-1) u := by
    apply Q.above.sent _ _ (by omega)
    rw [show i-2-1=i-3 by omega,show p+2-1=p+1 by omega,Nat.mul_succ,Nat.sub_mul]
    omega
  rw [Q.read (by omega : 1≤s) hi,Q.read (by omega) (by omega),
      show now i p (s-1)=u-2 by unfold now;omega]
  constructor
  · change E L (i-2) (u-1) ↔ _
    rw [R.left (by omega) (by omega),show u-1-1=u-2 by omega,
      show i-2-1=i-3 by omega,show u-1-(i-2)=lag i p s+1 by omega]
    exact ⟨fun e => ⟨e.1,e.2.1⟩,fun k =>
      ⟨k.1,k.2,(Q.rules R lo hi).east,shut _ (by omega) (by omega)⟩⟩
  change E L (i-2) u ↔ _
  rw [R.left (by omega) (by omega),show u-(i-2)=lag i p s+2 by omega]
  exact ⟨fun e => ⟨e.2.1,e.2.2.1⟩,fun k =>
    ⟨clear,k.1,k.2,shut _ (by omega) (by omega)⟩⟩

theorem copy (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p)
    (one : mark L i p s) :
    beam L i (p+2) s ↔ beam L i (p+2) (s-1) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := now i p s
  have pu : u=i*p+2*s := rfl
  have py : lag i p s=u-i := rfl
  obtain ⟨left,right⟩ := Q.pair R lo hi
  have g : ¬E L (i-3) (now i p s-1) := by
    intro h
    have v := ((R.left (by omega : 2≤i-3) (by omega : 2*(i-3)<u-1)).mp h).2.2.1
    rw [show u-1-(i-3)=lag i p s+2 by omega] at v
    exact v one
  have n : ¬E L (i-2) (lag i p s+2) := by
    intro h
    have v := ((R.left (by omega : 2≤i-2) (by omega : 2*(i-2)<lag i p s+2)).mp h).1
    rw [show i-2-1=i-3 by omega] at v
    exact v one
  rw [right,left,and_iff_right g,and_iff_left n,Classical.not_not]

theorem earlier (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p)
    (one : driver L i (p+2) s) :
    E L (i-1) (before i p s-2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := now i p s
  have pu : u=i*p+2*s := rfl
  have py : lag i p s=u-i := rfl
  have lag0 := Q.rules R lo hi
  have o := ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<u)).mp one).2.2.1
  rw [show u-(i-1)=lag i p s+1 by omega] at o
  apply Classical.byContradiction
  intro no
  apply o
  apply (R.left (by omega) (by omega)).mpr
  rw [show i-1-1=i-2 by omega,show lag i p s+1-(i-1)=before i p s-2 by unfold before;omega]
  exact ⟨lag0.east,lag0.off,no,lag0.top⟩

#print axioms pair
#print axioms copy
#print axioms earlier
end Near
end BCert.Advance.Fast
