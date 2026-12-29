import PrefixCost

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near
open BCert.Window.Runs
variable {n : Nat}

theorem firstFive (Q : Near L i p) (R : Laws L) : runCount (setAt L i (p+2)) 1 4 ≤ 2 := by
  have h := Q.size
  apply shortFive
  intro start b
  have := Q.gap3 R (by omega : 1≤3) (by omega : 3<5) (by omega) (by omega) b start
  omega

theorem cut (Q : Near L i p) (R : Laws L) (fit : 2*(1+n)<i) (reach : p/2≤1+n) :
    runCount (setAt L i (p+2)) 1 n ≤ 2+many (startAt L i p) 6 (p/2-5) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have endEq : runCount (setAt L i (p+2)) 1 n =
      runCount (setAt L i (p+2)) 1 (p/2-1) := by
    apply endRun (by omega)
    intro j l t on
    have := (Q.toTop.lit R (by omega) (by omega) on).1
    omega
  rw [endEq,countFrom _ (by omega),show p/2-1-4=p/2-5 by omega]
  change _ ≤ 2+many (newAt (setAt L i (p+2))) 6 (p/2-5)
  have := Q.firstFive R
  omega

theorem full (Q : Near L i p) (R : Laws L) (fit : 2*(1+n)<i) (reach : p/2≤1+n) :
    runCount (setAt L i (p+2)) 1 n ≤ 2+p/2/4 := by
  have h := Q.size
  have u := Q.cut R fit reach
  have := Q.quarter R (by omega : 5≤6) (by omega : 2*(6+(p/2-5))≤p+2)
  omega

def aligned (G A T : Word) (q : Nat) : Word := fun j =>
  8≤j ∧ j<q ∧ matchAt G (fun s => A (s+q-1)) (fun s => T (s-2)) j

theorem alignCost (Q : Near L i p) (R : Laws L) (sp : spot L i p j) (l : 8≤j) :
    aligned (beam L i (p+2)) (endRead L (i-4) (p+2)) (endRead L (i-6) p) (p/2) j := by
  have ep := Q.size
  have hi := sp.2.1
  obtain ⟨left,right,⟨x,y,z⟩,paid⟩ := Q.paid R sp
  refine ⟨l,by omega,left,right,⟨?_,?_,?_⟩,paid⟩
  · exact fun k => x ((Q.westRead R (by omega) (by omega)).mp k)
  · exact (Q.westRead R (by omega) (by omega)).mpr y
  exact fun k => z ((Q.westRead R (by omega) (by omega)).mp k)

noncomputable def alignmentCount (G A T : Word) (q : Nat) :=
  hits (aligned G A T q) 6 (q-6)

theorem clearCount (Q : Near L i p) (R : Laws L) (fit : 2*(1+n)<i) (reach : p/2≤1+n)
    (off : ¬shade L i p 6) :
    runCount (setAt L i (p+2)) 1 n ≤
    3+alignmentCount (beam L i (p+2)) (endRead L (i-4) (p+2)) (endRead L (i-6) p) (p/2) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have pay : markedBetween (setAt L i (p+2)) (fun j => spot L i p j ∧ 8≤j) 6 (p/2-6) := by
    intro r t x y z first on left
    obtain ⟨j,a,b,m⟩ := Q.charge R (by omega) (Q.later R x (by omega) off)
      y (by omega) first on left
    exact ⟨j,a,b,m,by omega⟩
  have h1 := hitCost (H:=aligned (beam L i (p+2)) (endRead L (i-4) (p+2)) (endRead L (i-6) p) (p/2)) pay (fun j k => Q.alignCost R k.1 k.2)
  have h2 := startsLe (setAt L i (p+2)) 6 (p/2-6)
  rw [show p/2-6+1=p/2-5 by omega] at h2
  change many (startAt L i p) 6 (p/2-5) ≤ _ at h2
  have := Q.cut R fit reach
  unfold alignmentCount
  omega

#print axioms firstFive
#print axioms cut
#print axioms full
#print axioms alignCost
#print axioms clearCount
end Near
end BCert.Advance.Fast
