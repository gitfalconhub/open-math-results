import NearStart

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


/-- The site at X+2 lies inside the lower band even for s=3. -/
theorem lastBand (Q : Near L i p) (lo : 3≤s) (hi : 2*s≤p) :
    Band L (i-4) (before i p s+2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  unfold before
  apply Q.band (by omega) ep (Nat.le_refl _)
  all_goals simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul];omega

/-- Q_s forces an ordinary one at Y_s+4 = Y_{s+2}. -/
theorem below (Q : Near L i p) (R : Laws L) (lo : 3≤s) (hi : 2*s≤p)
    (on : shade L i p s) : E L (i-5) (lowAt i p s+4) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  let u := before i p s
  have pu : u=i*p+2*s-2*i+4 := rfl
  have py : lag i p s=i*p+2*s-i := rfl
  have b : Band L (i-4) (u+2) := Q.lastBand lo hi
  have n := b.blank R (t:=u) (by omega) (by omega) (by omega)
  have odd := b.oddRule (u+1) (by omega) (by omega) (by omega)
  have no := ((R.left (by omega : 2≤i-5)
    (by omega : 2*(i-5)<lag i p s)).mp on).2.2.1
  rw [show lag i p s-(i-5)=u+1 by omega] at no
  rw [show i-4-2=i-5-1 by omega] at odd
  rw [show i-4-1=i-5 by omega] at n
  apply Classical.byContradiction
  intro off
  apply no
  apply (R.left (by omega) (by omega)).mpr
  rw [show u+1-(i-5)=lowAt i p s+4 by unfold lowAt;omega]
  exact ⟨odd.1,n.1,off,n.2.2⟩

theorem push (Q : Near L i p) (R : Laws L) (lo : 3≤s) (hi : 2*s≤p)
    (on : shade L i p s) : E L (i-4) (before i p s+2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  apply ((Q.lastBand lo hi).toggle R).mpr
  rw [show before i p s+2-(i-4)=lowAt i p s+4 by unfold before lowAt;omega]
  intro e
  have n := ((R.left (by omega : 2≤i-4)
    (by unfold lowAt;omega : 2*(i-4)<lowAt i p s+4)).mp e).1
  rw [show i-4-1=i-5 by omega] at n
  exact n (Q.below R lo hi on)

theorem lightUp (Q : Near L i p) (R : Laws L)
    (lo : 5≤s) (hi : 2*s≤p) (off : ¬shade L i p s) :
    E L (i-5) (lag i p s+1) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have y : lag i p s=i*p+2*s-i := rfl
  have b := Q.lastBand (s:=s) (by omega) hi
  have n := b.blank R (t:=before i p s+2) (by omega) (by omega) (by omega)
  have d := (evenOff (Q.settled (by rw [Nat.sub_mul];omega : (i-7)*p+1≤lag i p s+1))
    (by omega) (by omega)).1
  have shut : lag i p s/(i-5)%2=0 := by
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  apply (R.left (by omega) (by omega)).mpr
  rw [show i-5-1=i-6 by omega,show lag i p s+1-(i-5)=before i p s+2 by unfold before;omega]
  rw [show i-4-1=i-5 by omega] at n
  exact ⟨d,off,n.1,switchOff R (by omega) (by omega) shut⟩

#print axioms lastBand
#print axioms below
#print axioms push
#print axioms lightUp
end Near
end BCert.Advance.Fast
