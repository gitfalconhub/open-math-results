import NearPlace

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}


structure LagRules (L : Field) (i y : Nat) : Prop where
  off : ¬E L (i-1) y
  top : ¬H L (i-1) y
  east : ¬E L (i-2) (y+1)
  mix : ¬H L (i-2) (y+1)

theorem lagRules (R : Laws L) (hi : 12≤i) (bg : 4*i≤y)
    (blank : ¬E L (i-1) y) (odd : D L (i-3) (y-1)) (next : D L (i-3) (y+1))
    (shut : y/(i-3)%2=0) (mid : y/(i-2)%2=1) : LagRules L i y := by
  have n : ¬D L (i-3) y := fun v =>
    ((R.right (by omega : 2≤i-3) (by omega : 2*(i-3)<y)).mp v).2.1 odd
  have h := switchOff R (by omega) (by omega) shut
  rw [show i-3=i-2-1 by omega] at n h odd next
  have p := dOff R (by omega : 2≤i-2) (by omega : 2*(i-2)<y-1) odd
  have z : ¬H L (i-1) y := by
    intro bad
    have c := (R.middle (by omega : 2≤i-1) (by omega : 2*(i-1)<y)).mp bad
    rw [show i-1-1=i-2 by omega] at c
    exact c.2.1 ((R.right (by omega) (by omega)).mpr ⟨n,p.1,c.2.2.1⟩)
  refine ⟨blank,z,?_,(dOff R (by omega) (by omega) next).2⟩
  apply noPrevious R (by omega) (by omega) (by simpa using mid)
  · exact n
  · exact h
  · rw [show y+1-2=y-1 by omega];exact p.2
  omega

namespace Near

theorem slant (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p)
    (left : lag i p s-1≤y) (right : y≤lag i p s+1) (odd : y%2=1) :
    D L (i-3) y := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  unfold lag at left right
  have u : D L (i-5) (y-2) := by
    apply Q.toBack.source R _ (.inl _) (by omega)
    all_goals simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul];omega
  apply diagD R (by omega) (by omega)
  · apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  apply diagD R (by omega) (by omega)
  · apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  rwa [show i-3-1-1=i-5 by omega,show y-1-1=y-2 by omega]

theorem rules (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p) :
    LagRules L i (lag i p s) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have e : lag i p s%2=0 := by unfold lag;omega
  have height : 4*i≤lag i p s := by unfold lag;omega
  have blank := Q.toBack.earlier R (r:=s) (by omega) (by omega)
  rw [←Q.toTop.site_lag] at blank
  simp only [priorSite,Nat.add_sub_cancel] at blank
  have eq : i*p+2*s-i=lag i p s := rfl
  apply lagRules R (by omega) height blank
    (Q.slant R lo hi (by omega) (by omega) (by omega))
    (Q.slant R lo hi (by omega) (by omega) (by omega))
  · unfold lag
    apply q0 ep <;> simp only [Nat.mul_succ,Nat.sub_mul] <;> omega
  unfold lag
  apply oddRange (by omega) (by omega) ep <;>
    simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_one] <;> omega

#print axioms lagRules
#print axioms slant
#print axioms rules
end Near
end BCert.Advance.Fast
