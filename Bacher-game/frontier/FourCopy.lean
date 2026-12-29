import FourPhase

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p s j r t a n : Nat}


theorem Four.gap (Q : Four L i p) (R : Laws L) (lo : 3≤s) (hi : 2*s<p) :
    ¬E L (i-2) (i*p+2*s-i+1) := by
  have w := Q.idx
  obtain ⟨h,ep,hi0,bg,ev⟩ := Q.size
  let y := i*p+2*s-i
  have span : y=i*p+2*s-i := rfl
  have clear : ∀ x ≥ (i-2-1)*p, Regular L (i-2-1-1) x := by
    intro x lo'
    rw [show i-2-1-1=i-4 by omega]
    apply Q.g
    simp only [Nat.sub_mul] at lo' ⊢
    omega
  have u (t : Nat) := toggleD (t:=t) R (by omega : 3≤i-2-1) (by omega) (by omega) ep (by omega) clear
  have d := (u (t:=y-1) (by simp only [Nat.sub_mul];omega)
    (by simp only [Nat.mul_succ,Nat.sub_mul];omega)).mpr (by omega)
  have z := (not_congr (u (t:=y) (by simp only [Nat.sub_mul];omega)
    (by simp only [Nat.mul_succ,Nat.sub_mul];omega))).mpr (by omega)
  have shut : y/(i-2-1)%2=0 := by
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  have gate : y/(i-2)%2=1 := by
    apply oddRange (by omega) (by omega) ep <;>
      simp only [Nat.mul_sub,Nat.mul_one,Nat.sub_mul] <;> omega
  change ¬E L (i-2) (y+1)
  apply noPrevious R (by omega) (by omega) (by simpa using gate)
  · simpa using z
  · exact switchOff R (by omega) (by omega) (by simpa using shut)
  · rw [show y+1-2=y-1 by omega]
    exact (dOff R (by omega) (by omega) d).2
  omega

theorem Four.copy (Q : Four L i p) (R : Laws L) (lo : 3≤s) (hi : 2*s<p)
    (yes : flat L (i-3) p s) : beam L i (p+2) s ↔ beam L i (p+2) (s-1) := by
  have w := Q.idx
  obtain ⟨h,ep,hi0,bg,ev⟩ := Q.size
  rw [Q.read (by omega : 1≤s) hi,Q.read (by omega) (by omega)]
  let x := i*p+2*s
  have px : x=i*p+2*s := rfl
  have left : ¬E L (i-2-1) (x-1) := by
    rw [show i-2-1=i-3 by omega]
    exact fun t => (Q.westRule R lo).mp t yes
  have right : ¬E L (i-2-1) x := by
    rw [show i-2-1=i-3 by omega]
    apply Q.prev.off _ _ (by omega)
    unfold gateEnd;rw [Nat.mul_succ,Nat.sub_mul];omega
  have close : ∀ y, x-2≤y → y≤x → ¬H L (i-2) y := by
    intro y a b
    apply switchOff R (by omega) (by omega)
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  have first : E L (i-2) (x-1) ↔ ¬E L (i-2) (x-2) := by
    rw [R.left (by omega) (by omega),show x-1-1=x-2 by omega,
        show x-1-(i-2)=i*p+2*s-i+1 by omega]
    exact ⟨fun v => v.2.1,fun no => ⟨left,no,Q.gap R lo hi,close _ (by omega) (by omega)⟩⟩
  have last : E L (i-2) x ↔ ¬E L (i-2) (x-1) := by
    rw [R.left (by omega) (by omega),show x-(i-2)=(i-3)*p+2*s by rw [Nat.sub_mul];omega]
    refine ⟨fun v => v.2.1,fun no => ⟨right,no,?_,close _ (by omega) (by omega)⟩⟩
    intro a
    apply ((R.left (by omega : 2≤i-2)
      (by rw [Nat.sub_mul];omega : 2*(i-2)<(i-3)*p+2*s)).mp a).1
    rw [show i-2-1=i-3 by omega]
    exact yes
  rw [show i*p+2*(s-1)=x-2 by omega,last,first,Classical.not_not]

#print axioms Four.gap
#print axioms Four.copy
end BCert.Advance.Fast
