import GateFork

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {m p t j s : Nat}

def flat (L : Field) (m p : Nat) : Word := fun s => E L m (m*p+2*s)
def control (L : Field) (m p : Nat) : Word := fun s => E L (m-1) (m*p+2*s)
def spike (g : Word) (s : Nat) := ¬g (s-2) ∧ g (s-1) ∧ ¬g s

theorem EdgeZone.mp (Q : EdgeZone L m p) : m*p=gateStart m p+m := by
  have := Q.space
  have h := Nat.mul_le_mul_left m (by have := Q.big;omega : 1≤p)
  unfold gateStart;rw [Nat.mul_sub,Nat.mul_one];omega

theorem EdgeZone.parity (Q : EdgeZone L m p) : m*p%2=0 := by
  rw [Nat.mul_mod,Q.ep];simp

theorem EdgeZone.block (Q : EdgeZone L m p) (R : Laws L)
    (high : (m-2)*p+1≤j) (even : j%2=0) : ¬H L m j := by
  obtain ⟨hm,om,big,gt,en⟩ := Q.space
  have a := evenOn (Q.north _ high) (by omega) even
  intro h
  have b := (R.middle (by omega : 2≤m) (by omega : 2*m<j)).mp h
  exact b.2.1 (a.2.2.mpr b.2.2.1)

theorem EdgeZone.tail (Q : EdgeZone L m p) (R : Laws L)
    (high : (m-2)*p+3≤t) (last : t<m*p) (odd : t%2=1) : ¬E L m (t+1) := by
  obtain ⟨hm,om,big,gt,en⟩ := Q.space
  have n := evenOff (Q.north t (by omega)) (by omega) odd
  have q := oddRange (by omega : 3≤m) (by have := Q.big;omega) Q.ep
    (by change gateStart m p ≤ t;omega) last
  exact noPrevious R (by omega) (by omega) (by simpa using q) n.2.1 n.2.2
    (Q.block R (by omega) (by omega)) (by omega)

theorem EdgeZone.noFirst (Q : EdgeZone L m p) (R : Laws L) : ¬flat L m p 0 := by
  have ⟨hm,_,_,_,en⟩ := Q.space
  have idx := Q.idx
  have span := Q.mp
  have ep := Q.parity
  have pp := Q.big
  have z := Q.tail R (t:=m*p-1) (by omega) (by omega) (by omega)
  rw [show m*p-1+1=m*p by omega] at z
  exact z

theorem EdgeZone.demand (Q : EdgeZone L m p) (R : Laws L)
    (pos : 1≤s) (fit : 2*s<m) (zero : ¬flat L m p (s-1))
    (one : flat L m p s) :
    E L m (gateStart m p+2*s-1) ∧ 2*s≤p+2 := by
  obtain ⟨hm,om,big,_,en⟩ := Q.space
  have span := Q.mp
  have ep := Q.parity
  have idx := Q.idx
  have n := evenOff (Q.north (m*p+2*s-1) (by omega)) (by omega) (by omega)
  have o := ((R.left (by omega : 2≤m) (by omega : 2*m<m*p+2*s)).mp one).2.1
  have lag : E L m (gateStart m p+2*s-1) := by
    apply Classical.byContradiction
    intro no
    apply o
    apply (R.left (by omega) (by omega)).mpr
    rw [show m*p+2*s-1-1=m*p+2*(s-1) by omega,
        show m*p+2*s-1-m=gateStart m p+2*s-1 by omega]
    exact ⟨n.1,zero,no,Q.block R (by omega) (by omega)⟩
  refine ⟨lag,?_⟩
  apply Classical.byContradiction
  intro no
  have w := Q.ep
  have z := Q.tail R (t:=gateStart m p+2*s-2) (by omega) (by omega) (by omega)
  rw [show gateStart m p+2*s-2+1=gateStart m p+2*s-1 by omega] at z
  exact z lag

theorem EdgeZone.align (Q : EdgeZone L m p) (s : Nat) :
    control L m p s ↔ ¬E L (m-1) (gateStart m p+2*s+1) := by
  have ⟨hm,om,_,_,en⟩ := Q.space
  have z := Q.mp
  have k := Q.idx
  have a := Q.big
  have e := Q.parity
  have u := (evenOn (Q.north (m*p+2*s) (by omega)) (by omega) (by omega)).1
  rwa [show m*p+2*s-(m-1)=gateStart m p+2*s+1 by omega] at u

theorem EdgeZone.isolated (Q : EdgeZone L m p) (R : Laws L)
    (lo : 2≤s) (fit : 2*s<m) (zero : ¬flat L m p (s-1))
    (one : flat L m p s) : spike (control L m p) s ∧ 2*s≤p+2 := by
  obtain ⟨hm,om,big,_,en⟩ := Q.space
  have span := Q.mp
  have ep := Q.parity
  obtain ⟨lag,hi⟩ := Q.demand R (by omega) fit zero one
  have f := Q.fork R (t:=gateStart m p+2*s-2) (by omega) (by omega)
    (by omega) (by rwa [show gateStart m p+2*s-2+1=gateStart m p+2*s-1 by omega])
  refine ⟨⟨?_,?_,?_⟩,hi⟩
  · intro h
    apply (Q.align _).mp h
    rw [show gateStart m p+2*(s-2)+1=gateStart m p+2*s-2-1 by omega]
    exact f.west
  · apply (Q.align _).mpr
    rw [show gateStart m p+2*(s-1)+1=gateStart m p+2*s-2+1 by omega]
    exact f.right
  exact ((R.left (by omega : 2≤m) (by omega : 2*m<m*p+2*s)).mp one).1

#print axioms EdgeZone.tail
#print axioms EdgeZone.noFirst
#print axioms EdgeZone.demand
#print axioms EdgeZone.align
#print axioms EdgeZone.isolated
end BCert.Advance.Fast
