import GateTest

/-! Coupling to the previous multiple of three. Here the current
paired row is i=3p+2 and the earlier odd row is i−3. -/
namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p s j r t a n : Nat}


structure Four (L : Field) (i p : Nat) : Prop extends Back L i (p+2) where
  idx : i=3*p+2
  prev : Bridge L (i-3) p

theorem Four.size (Q : Four L i p) : 8≤p ∧ p%2=0 ∧ 26≤i ∧ 8*i≤i*p ∧ (i*p)%2=0 := by
  have h := Q.prev.big
  have w := Q.idx
  refine ⟨h,Q.prev.ep,by omega,?_,?_⟩
  · rw [Nat.mul_comm 8];exact Nat.mul_le_mul_left _ h
  rw [Nat.mul_mod,Q.prev.ep];simp

theorem Four.g (Q : Four L i p) (lo : (i-5)*p+1 ≤ j) :
    Regular L (i-4) j := by
  have h := Q.prev.north
  rw [show i-3-1=i-4 by omega,show i-3-2=i-5 by omega] at h
  exact h _ lo

theorem Four.read (Q : Four L i p) (lo : 1≤s) (hi : 2*s<p) :
    beam L i (p+2) s ↔ E L (i-2) (i*p+2*s) := by
  have w := Q.idx
  obtain ⟨h,_,_,_,_⟩ := Q.size
  have n := Q.toTop
  have f : 2*s<i := by omega
  constructor
  · intro g
    simpa only [priorSite,Nat.add_sub_cancel] using n.read_north lo f g
  intro e
  apply (n.light lo f).mp
  have a := (n.tile lo f).lag
  apply a.2.1.mpr
  refine ⟨?_,fun v => a.1.mp v ?_⟩
  · apply oddRange (by omega) (by omega) Q.evenB
    · rw [n.cast];omega
    rw [n.cast,Nat.mul_sub,Nat.mul_one]
    have u := Nat.mul_le_mul_left (i-2) (by omega : 1≤p+2)
    omega
  rw [show site i (p+2) s-2-(i-2)=site i (p+2) s-i by omega,n.old]
  exact e

theorem Four.westRule (Q : Four L i p) (R : Laws L) (lo : 3≤s) :
    E L (i-3) (i*p+2*s-1) ↔ ¬flat L (i-3) p s := by
  have w := Q.idx
  obtain ⟨h,ep,hi,bg,ev⟩ := Q.size
  have g := Q.g (j:=i*p+2*s-1) (by rw [Nat.sub_mul];omega)
  have odd := evenOff g (by omega) (by omega)
  have endEq : gateEnd (i-3) p = i*p-1 := by
    unfold gateEnd;rw [Nat.mul_succ,Nat.sub_mul];omega
  have west := Q.prev.off (i*p+2*s-2) (by omega) (by omega)
  have hot := Q.prev.toEdgeZone.block R (j:=i*p+2*s-2)
    (by rw [show i-3-2=i-5 by omega,Nat.sub_mul];omega) (by omega)
  rw [R.left (by omega) (by omega),show i*p+2*s-1-1=i*p+2*s-2 by omega,
      show i*p+2*s-1-(i-3)=(i-3)*p+2*s by rw [Nat.sub_mul];omega]
  exact ⟨fun v => v.2.2.1,fun v => ⟨odd.1,west,v,hot⟩⟩

theorem Four.restart (Q : Four L i p) (R : Laws L) (lo : 3≤s) (hi : 2*s<p)
    (off : ¬driver L i (p+2) (s-1)) (hit : driver L i (p+2) s) :
    flat L (i-3) p s := by
  have w := Q.idx
  obtain ⟨h,ep,hi0,bg,ev⟩ := Q.size
  have old := Q.toBack.earlier R (r:=s) (by omega) (by omega)
  rw [←Q.toTop.site_lag] at old
  simp only [driver,priorSite,Nat.add_sub_cancel] at old off hit
  have shut : (i*p+2*s-2)/(i-1)%2=0 := by
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  have prev := ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<i*p+2*s)).mp hit).2.1
  apply Classical.byContradiction
  intro no
  apply prev
  apply (R.left (by omega) (by omega)).mpr
  rw [show i*p+2*s-1-1=i*p+2*s-2 by omega,show i*p+2*s-1-(i-1)=i*p+2*s-i by omega]
  rw [show i*p+2*(s-1)=i*p+2*s-2 by omega] at off
  exact ⟨fun v => ((R.left (by omega : 2≤i-2) (by omega : 2*(i-2)<i*p+2*s-1)).mp v).1
    ((Q.westRule R lo).mpr no),off,old,switchOff R (by omega) (by omega) shut⟩

#print axioms Four.size
#print axioms Four.read
#print axioms Four.westRule
#print axioms Four.restart
end BCert.Advance.Fast
