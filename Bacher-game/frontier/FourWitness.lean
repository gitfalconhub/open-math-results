import FourCopy
import GateChain

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p s j r t a n : Nat}


/-- A condition on settled words alone. -/
def matchAt (G A T : Word) : Word := fun j =>
  ¬G (j-1) ∧ ¬G j ∧ spike A j ∧ T (j-2)

def freshFlat (L : Field) (i p : Nat) : Word := fun j =>
  4≤j ∧ 2*j+2<p ∧ ¬beam L i (p+2) j ∧
    ¬flat L (i-3) p (j-1) ∧ flat L (i-3) p j

theorem Four.matchSite (Q : Four L i p) (R : Laws L)
    (f : freshFlat L i p j) :
    matchAt (beam L i (p+2)) (control L (i-3) p) (witnessRow L (i-3) p) j := by
  obtain ⟨lo,hi,dark,off,on⟩ := f
  have a := Q.prev.toEdgeZone
  have sz := Q.idx
  have g := a.isolated R (by omega) (by omega) off on
  exact ⟨fun v => dark ((Q.copy R (by omega) (by omega) on).mpr v),dark,
    g.1,a.witness R (by omega) (by omega) off on⟩

theorem Four.firstFlat (Q : Four L i p) (R : Laws L)
    (lo : 2≤a) (lt : a<s) (hi : 2*s+2<p)
    (bright : beam L i (p+2) a) (dark : ¬beam L i (p+2) s)
    (on : flat L (i-3) p s) :
    ∃ j, a+2≤j ∧ j≤s ∧ freshFlat L i p j := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have prev : ¬beam L i (p+2) (s-1) :=
      fun v => dark ((Q.copy R (by omega) (by omega) on).mpr v)
    have gap : a+2≤s := by
      by_cases eq : s-1=a
      · rw [eq] at prev;exact (prev bright).elim
      omega
    by_cases old : flat L (i-3) p (s-1)
    · obtain ⟨j,x,y,z⟩ := ih (s-1) (by omega) (by omega) (by omega) prev old
      exact ⟨j,x,by omega,z⟩
    exact ⟨s,gap,Nat.le_refl _,by omega,hi,dark,old,on⟩

theorem Four.firstDriver (Q : Four L i p) (R : Laws L)
    (lo : 2≤a) (lt : a<s) (hi : 2*s+2<p)
    (bright : beam L i (p+2) a) (on : driver L i (p+2) s) :
    ∃ j, a+2≤j ∧ j≤s ∧ freshFlat L i p j := by
  have w := Q.idx
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases old : driver L i (p+2) (s-1)
    · have prev := Q.toTop.exclude R (by omega) (by omega) bright
      have span : a<s-1 := by
        by_cases eq : s-1=a
        · rw [eq] at old;exact (prev old).elim
        omega
      obtain ⟨j,x,y,z⟩ := ih (s-1) (by omega) span (by omega) old
      exact ⟨j,x,by omega,z⟩
    exact Q.firstFlat R lo lt hi bright
      (fun v => Q.toTop.exclude R (by omega) (by omega) v on)
      (Q.restart R (by omega) (by omega) old on)

theorem Four.charge (Q : Four L i p) (R : Laws L)
    (lo : 2≤a) (lt : a<r) (fit : 2*r<i)
    (first : setAt L i (p+2) a) (on : setAt L i (p+2) r)
    (off : ¬setAt L i (p+2) (r-1)) :
    ∃ j, a+2≤j ∧ j<r ∧ freshFlat L i p j := by
  have w := Q.idx
  have left := Q.toTop.lit R (by omega) (by omega) first
  have upper := (Q.toTop.lit R (by omega) fit on).1
  have driverOn := Q.toTop.fresh R (by omega) fit on off
  have span : a<r-1 := by
    by_cases eq : r-1=a
    · rw [eq] at off;exact (off first).elim
    omega
  obtain ⟨j,x,y,z⟩ := Q.firstDriver R lo span (by omega) left driverOn
  exact ⟨j,x,by omega,z⟩

#print axioms Four.matchSite
#print axioms Four.firstFlat
#print axioms Four.firstDriver
#print axioms Four.charge
end BCert.Advance.Fast
