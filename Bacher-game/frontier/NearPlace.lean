import NearBand

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


theorem settled (Q : Near L i p) (high : (i-7)*p+1≤t) :
    Regular L (i-6) t := by
  have h := Q.middleGrid.north
  rw [show i-5-2=i-7 by omega,show i-5-1=i-6 by omega] at h
  exact h _ high

theorem band (Q : Near L i p) {b : Nat}
    (even : z%2=0) (eb : b%2=0) (pb : p≤b)
    (down : (i-6)*b+4≤z) (up : z<(i-6)*(b+1))
    (a : (i-5)*(b-1)+4≤z) (c : z<(i-5)*b)
    (u : (i-4)*(b-1)+4≤z) (v : z<(i-4)*b) :
    Band L (i-4) z := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have start := Nat.mul_le_mul_left (i-6) pb
  have y : (i-7)*p+1 ≤ z-4 := by
    rw [Nat.sub_mul] at start ⊢;omega
  have g : 4*(i-4)≤z := by rw [Nat.sub_mul] at start;omega
  have eg : (i-6)%2=0 := by omega
  refine ⟨by omega,g,?_,?_,?_,?_⟩
  · intro t lo hi odd
    rw [show i-4-2=i-6 by omega]
    exact evenOff (Q.settled (by omega)) eg (by omega)
  · intro t lo hi et
    rw [show i-4-2=i-6 by omega]
    have r := evenOn (Q.settled (by omega : (i-7)*p+1≤t)) eg (by omega)
    have closed := q0 eb (by omega : (i-6)*b≤t) (by omega)
    exact r.2.2.mpr fun k => (by omega : ¬t/(i-6)%2=1) (r.2.1.mp k).1
  · intro t lo hi
    rw [show i-4-1=i-5 by omega]
    exact oddRange (by omega) (by omega) eb (by omega) (by omega)
  intro t lo hi
  exact oddRange (by omega) (by omega) eb (by omega) (by omega)

theorem lowerBand (Q : Near L i p) (lo : 5≤s) (hi : 2*s≤p)
    (left : before i p s-2≤z) (right : z≤before i p s+2) (e : z%2=0) :
    Band L (i-4) z := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  unfold before at left right
  apply Q.band e ep (Nat.le_refl _)
  all_goals simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul];omega

theorem upperBand (Q : Near L i p) (lo : 5≤s) (hi : 2*s<p) :
    Band L (i-4) (now i p s-2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  unfold now
  apply Q.band (b:=p+2) (by omega) (by omega) (by omega)
  all_goals simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul];omega

#print axioms settled
#print axioms band
#print axioms lowerBand
#print axioms upperBand
end Near
end BCert.Advance.Fast
