import NearTrace

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


theorem lowRight (Q : Near L i p) (R : Laws L) (lo : 6≤s) (hi : 2*s≤p)
    (one : E L (i-2) (lowAt i p s)) : ¬traceBit L i p (s-2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have y : lowAt i p s=i*p+2*s-3*i+6 := rfl
  intro yes
  have c : D L (i-5) (lowAt i p s-4) := by
    rw [show lowAt i p s-4=lowAt i p (s-2) by unfold lowAt;omega];exact yes
  have g : D L (i-4) (lowAt i p s-3) := by
    apply diagD R (by omega) (by omega)
    · apply q0 (b:=p-2) (by omega) <;>
        simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul] <;> omega
    rwa [show i-4-1=i-5 by omega,show lowAt i p s-3-1=lowAt i p s-4 by omega]
  have a : D L (i-3) (lowAt i p s-2) := by
    apply diagD R (by omega) (by omega)
    · apply q0 (b:=p-2) (by omega) <;>
        simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul] <;> omega
    rwa [show i-3-1=i-4 by omega,show lowAt i p s-2-1=lowAt i p s-3 by omega]
  suffices ¬E L (i-2) (lowAt i p s) from this one
  apply noPrevious R (by omega) (by omega)
  · apply q1 (b:=p-3) (by omega) <;>
      simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul] <;> omega
  · rw [show i-2-1=i-3 by omega]
    intro h
    have d := ((R.right (by omega : 2≤i-3) (by omega : 2*(i-3)<lowAt i p s-1)).mp h).2.1
    rw [show lowAt i p s-1-1=lowAt i p s-2 by omega] at d
    exact d a
  · apply switchOff R (by omega) (by omega)
    apply q0 (b:=p-2) (by omega) <;>
      simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul] <;> omega
  · rw [show i-3=i-2-1 by omega] at a
    exact (dOff R (by omega) (by omega) a).2
  omega

theorem lowLeft (Q : Near L i p) (R : Laws L) (lo : 7≤s) (hi : 2*s≤p)
    (on : shade L i p (s-3)) (one : E L (i-1) (lowAt i p s)) :
    traceBit L i p (s-3) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have y : lowAt i p s=i*p+2*s-3*i+6 := rfl
  apply Classical.byContradiction
  intro no
  have u := (Q.oddTrace R (by omega : 5≤s-2) (by omega)
    (Q.earlierShade R (by omega) (by omega) on)).mpr (by
      rw [show s-2-1=s-3 by omega];exact no)
  have v := (Q.oddTrace R (by omega : 5≤s-1) (by omega) (by
    rw [show s-1-2=s-3 by omega];exact on)).mpr (fun yes => no
      (Q.descend R (by omega) (by omega) (by omega)
        (Q.earlierShade R (by omega) (by omega) on) yes))
  rw [show lowAt i p (s-2)-1=lowAt i p s-5 by unfold lowAt;omega] at u
  rw [show lowAt i p (s-1)-1=lowAt i p s-3 by unfold lowAt;omega] at v
  suffices ¬E L (i-1) (lowAt i p s) from this one
  apply closeLag R (by omega) (by omega) u v
  all_goals
    first | apply q0 (b:=p-2) (by omega)
          | apply q1 (b:=p-3) (by omega)
    all_goals simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul];omega

#print axioms lowRight
#print axioms lowLeft
end Near
end BCert.Advance.Fast
