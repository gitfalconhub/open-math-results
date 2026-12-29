import NearBlock

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


def startAt (L : Field) (i p : Nat) : Word := fun r =>
  setAt L i (p+2) r ∧ ¬setAt L i (p+2) (r-1)

theorem lowPair (Q : Near L i p) (R : Laws L)
    (lo : 5≤s) (hi : 2*(s+3)≤p)
    (on : shade L i p s) (left : startAt L i p s) (right : startAt L i p (s+3)) :
    E L (i-1) (lowAt i p s) ∧ E L (i-2) (lowAt i p (s+1)) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := before i p s
  have pu : u=i*p+2*s-2*i+4 := rfl
  have x : E L (i-2) u := Q.begins R lo (by omega) left.1 left.2
  have r := Q.toTop.fresh R (by omega) (by omega) right.1 right.2
  have z := Q.earlier R (by omega) (by omega) r
  rw [show before i p (s+3-1)-2=u+2 by unfold before;omega] at z
  have o := (R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<u+2)).mp z
  rw [show i-1-1=i-2 by omega] at o
  have m : ¬E L (i-1) u := by
    intro e
    have bad := ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<u)).mp e).1
    rw [show i-1-1=i-2 by omega] at bad
    exact bad x
  have h : ¬E L (i-2) (u+1) := fun e =>
    ((R.left (by omega : 2≤i-2) (by omega : 2*(i-2)<u+1)).mp e).2.1 x
  constructor
  · apply Classical.byContradiction
    intro no
    apply o.2.1
    change E L (i-1) (u+1)
    apply (R.left (by omega) (by omega)).mpr
    rw [show i-1-1=i-2 by omega,show u+1-(i-1)=lowAt i p s by unfold lowAt;omega]
    refine ⟨h,m,no,switchOff R (by omega) (by omega) ?_⟩
    apply q0 (b:=p-2) (by omega) <;>
      simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul] <;> omega
  apply Classical.byContradiction
  intro no
  apply o.1
  apply (R.left (by omega) (by omega)).mpr
  rw [show i-2-1=i-3 by omega,show u+2-(i-2)=lowAt i p (s+1) by unfold lowAt;omega]
  refine ⟨?_,h,no,switchOff R (by omega) (by omega) ?_⟩
  · intro a
    have bad := ((R.left (by omega : 2≤i-3) (by omega : 2*(i-3)<u+2)).mp a).1
    rw [show i-3-1=i-4 by omega] at bad
    exact bad (Q.push R (by omega) (by omega) on)
  apply q0 (b:=p-2) (by omega) <;>
    simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul] <;> omega

theorem tight (Q : Near L i p) (R : Laws L)
    (lo : 5≤s) (hi : 2*(s+3)≤p)
    (on : shade L i p s) (left : startAt L i p s) (right : startAt L i p (s+3)) :
    ¬traceBit L i p (s-1) ∧ (7≤s → traceBit L i p (s-3)) := by
  obtain ⟨x,y⟩ := Q.lowPair R lo hi on left right
  constructor
  · rw [show s-1=s+1-2 by omega]
    exact Q.lowRight R (by omega) (by omega) y
  intro b
  exact Q.lowLeft R b (by omega) (Q.earlierShade R (by omega) (by omega) on) x

theorem single (Q : Near L i p) (R : Laws L)
    (lo : 5≤s) (sep : s+3≤t) (hi : 2*(t+3)≤p) (on : shade L i p t)
    (a : startAt L i p s) (b : startAt L i p (s+3))
    (c : startAt L i p t) (d : startAt L i p (t+3)) : False := by
  have first := (Q.tight R lo (by omega)
    (Q.earlierShade R (by omega) (by omega) on) a b).1
  have last := (Q.tight R (by omega) hi on c d).2 (by omega)
  exact first (Q.descend R (by omega) (by omega) (by omega)
    (Q.earlierShade R (by omega) (by omega) on) last)

#print axioms lowPair
#print axioms tight
#print axioms single
end Near
end BCert.Advance.Fast
