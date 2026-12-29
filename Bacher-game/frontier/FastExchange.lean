import FastOverlap

namespace BCert.Advance.Fast
open Field
variable {L : Field} {m b t x y : Nat}

/-- Two neighboring lag turns would require a defect in a column
    for which the earlier even quotient has already excluded it. -/
theorem Sync.collision (p : Sync L m b) (R : Laws L)
    (oy : y%2=0) (lo : m*(b-2)+4 ≤ y) (up : y ≤ (m-2)*(b-1)+1)
    (lhs : E L (m-2) (y-2)) (rhs : E L (m-1) y) : False := by
  have bg := p.toZone.space
  have eb := p.eb
  have om := p.om
  have b8 := p.hb
  have mh := p.hm
  rw [Nat.mul_sub] at lo
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub] at up
  have low : (m-1)*(b-2) ≤ y-2 := by
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
    omega
  have high : y-2 < (m-1)*(b-2+1) := by
    rw [show b-2+1=b-1 by omega,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
    omega
  have q := q0 (by omega : (b-2)%2=0) low high
  have h1 : ¬E L (m-2) (y-1) :=
    fun e => ((R.left (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<y-1)).mp e).2.1 lhs
  have h2 : ¬E L (m-1) (y-2) :=
    fun e => ((R.left (by omega : 2 ≤ m-1) (by omega : 2*(m-1)<y-2)).mp e).1 lhs
  have h3 : ¬E L (m-1) (y-m) := by
    apply p.toZone.early R p.old (by omega)
    · rw [Nat.mul_comm (b-3),Nat.mul_sub]
      omega
    · rw [Nat.mul_comm (b-2),Nat.mul_sub]
      omega
    rwa [show y-m+m-2=y-2 by omega]
  have h4 := switchOff R (by omega : 2 ≤ m-1) (by omega : 2*(m-1)<y-2) q
  apply ((R.left (by omega : 2 ≤ m-1) (by omega : 2*(m-1)<y)).mp rhs).2.1
  apply (R.left (by omega) (by omega)).mpr
  rw [show y-1-(m-1)=y-m by omega]
  exact ⟨h1,h2,h3,h4⟩

theorem Sync.overlap (p : Sync L m b) (R : Laws L) (ot : t%2=1)
    (lo : m*(b-1) ≤ t) (up : t ≤ (m-2)*b+1) : ¬E L m (t+1) := by
  have b8 := p.hb
  have hm := p.hm
  have om := p.om
  have eb := p.eb
  have bg := p.toZone.space
  have high := p.high
  have bt : 5*m < t := by
    have u := Nat.mul_le_mul_left m (show 7 ≤ b-1 by omega)
    omega
  intro one
  have h := (R.left (by omega : 2 ≤ m) (by omega : 2*m<t+1)).mp one
  have no := p.noH R (by omega) ot
  have Y : E L (m-1) (t-(m-2)) := by
    apply Classical.byContradiction
    intro miss
    apply h.1
    apply (R.left (by omega) (by omega)).mpr
    rw [show t+1-(m-1)=t-(m-2) by omega]
    exact ⟨(p.emptyA R (x:=t+1) (by omega) (by omega)).1,p.noE R (by omega) up ot,miss,no⟩
  have nd : ¬D L (m-1) t := fun d =>
    ((R.left (by omega : 2 ≤ m-1) (by omega : 2*(m-1)<t-(m-2))).mp Y).1
      (p.pushD R lo ot d)
  have next : H L m (t-1) := by
    have hi : t < m*b := by rw [Nat.sub_mul] at up;omega
    apply Classical.byContradiction
    intro miss
    exact h.2.2.2 ((R.middle (by omega : 2 ≤ m) (by omega : 2*m<t)).mpr
      ⟨oddRange (by omega) (by omega) eb lo hi,nd,no,miss,h.2.1⟩)
  have msk := (R.middle (by omega : 2 ≤ m) (by omega : 2*m<t-1)).mp next
  have low : m*(b-1)+2 ≤ t := by
    by_cases init : t=m*(b-1)
    · have q : (t-1)/m%2=0 := by
        apply q0 (b:=b-2) (by omega)
        · rw [Nat.mul_sub] at lo ⊢
          omega
        rw [show b-2+1=b-1 by omega]
        omega
      have := msk.1
      omega
    have odd : (m*(b-1))%2=1 := by
      rw [Nat.mul_mod,om,show (b-1)%2=1 by omega]
    omega
  have d2 : D L (m-1) (t-2) := by
    apply Classical.byContradiction
    intro miss
    have off := (p.emptyA R (x:=t-1) (by omega) (by omega)).2.1
    exact msk.2.1 ((R.right (by omega) (by omega)).mpr ⟨off,miss,msk.2.2.1⟩)
  have X := p.pushD R (x:=t-2) (by omega) (by omega) d2
  rw [show t-2-(m-2)=t-(m-2)-2 by omega] at X
  refine p.collision R (by omega) ?_ ?_ X Y
  · rw [Nat.mul_sub] at low ⊢
    omega
  rw [Nat.mul_sub]
  omega

#print axioms Sync.collision
#print axioms Sync.overlap
end BCert.Advance.Fast
