import NearSpot

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


theorem firstMark (Q : Near L i p) (R : Laws L)
    (lo : 5≤a) (clear : ¬shade L i p a) (lt : a<s) (hi : 2*s<p)
    (bright : beam L i (p+2) a) (dark : ¬beam L i (p+2) s)
    (on : mark L i p s) :
    ∃ j, a+2≤j ∧ j≤s ∧ spot L i p j := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have prev : ¬beam L i (p+2) (s-1) :=
      fun v => dark ((Q.copy R (by omega) (by omega) on).mpr v)
    have gap : a+2≤s := by
      by_cases eq : s-1=a
      · rw [eq] at prev;exact (prev bright).elim
      omega
    by_cases old : mark L i p (s-1)
    · obtain ⟨j,x,y,z⟩ := ih (s-1) (by omega) (by omega) (by omega) prev old
      exact ⟨j,x,by omega,z⟩
    exact ⟨s,gap,Nat.le_refl _,by omega,hi,
      Q.later R (by omega) (by omega) clear,dark,old,on⟩

theorem firstDriver (Q : Near L i p) (R : Laws L)
    (lo : 5≤a) (clear : ¬shade L i p a) (lt : a<s) (hi : 2*s<p)
    (bright : beam L i (p+2) a) (on : driver L i (p+2) s) :
    ∃ j, a+2≤j ∧ j≤s ∧ spot L i p j := by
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
    exact Q.firstMark R lo clear lt hi bright
      (fun v => Q.toTop.exclude R (by omega) (by omega) v on)
      (Q.restart R (by omega) hi (Q.later R (by omega) (by omega) clear) old on)

theorem charge (Q : Near L i p) (R : Laws L)
    (lo : 5≤a) (clear : ¬shade L i p a) (lt : a<r) (fit : 2*r<i)
    (first : setAt L i (p+2) a) (on : setAt L i (p+2) r)
    (off : ¬setAt L i (p+2) (r-1)) :
    ∃ j, a+2≤j ∧ j<r ∧ spot L i p j := by
  have w := Q.idx
  have e := Q.size
  have left := Q.toTop.lit R (by omega) (by omega) first
  have upper := (Q.toTop.lit R (by omega) fit on).1
  have driverOn := Q.toTop.fresh R (by omega) fit on off
  have span : a<r-1 := by
    by_cases eq : r-1=a
    · rw [eq] at off;exact (off first).elim
    omega
  obtain ⟨j,x,y,z⟩ := Q.firstDriver R lo clear span (by omega) left driverOn
  exact ⟨j,x,by omega,z⟩

theorem westRead (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s<p) :
    endRead L (i-4) (p+2) (s+p/2-1) ↔ watch L i p s := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have b := (Q.upperBand lo hi).toggle R
  let v := (i-4)*(p+2)+2*(s+p/2-1)
  have e : v=now i p s-2+(i-4) := by
    unfold v now;rw [Nat.mul_add,Nat.sub_mul];omega
  have pos : now i p s=i*p+2*s := rfl
  have g : Regular L (i-4) v := by
    have h0 := Q.above.north
    rw [show i-2-2=i-4 by omega,show i-2-3=i-5 by omega] at h0
    apply h0
    rw [Nat.mul_add,Nat.sub_mul];omega
  have t := (evenOn g (by omega) (by omega)).1
  change E L (i-4) v ↔ _
  rw [t,show v-(i-4)=now i p s-2 by omega,b,
      show now i p s-2-(i-4)=lag i p s+2 by unfold lag;omega,Classical.not_not]
  rfl

#print axioms firstMark
#print axioms firstDriver
#print axioms charge
#print axioms westRead
end Near
end BCert.Advance.Fast
