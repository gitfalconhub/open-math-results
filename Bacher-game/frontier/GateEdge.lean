import FirstPulse
/-! This file uses the paired field only. -/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {m p x t : Nat}

/-- A paired row of index m=3p-1 before the closed quotient p. -/
structure EdgeZone (L : Field) (m p : Nat) : Prop where
  idx : m+1=3*p
  ep : p%2=0
  big : 8≤p
  top : ∀ j≥(m-4)*p+1, Regular L (m-3) j
  north : ∀ j≥(m-2)*p+1, Regular L (m-1) j
  zero : ∀ j, (m-2)*(p-1)<j → j%2=0 → ¬E L (m-2) j

def gateStart (m p : Nat) := m*(p-1)

theorem EdgeZone.space (p0 : EdgeZone L m p) :
    23≤m ∧ m%2=1 ∧ 7*m ≤ gateStart m p ∧
    gateStart m p=(m-3)*p+1 ∧ (m-2)*p+1=gateStart m p+p := by
  have z := p0.idx
  have ep := p0.ep
  have hb := p0.big
  have low := Nat.mul_le_mul_left m (by omega : 7 ≤ p-1)
  rw [Nat.mul_comm m 7] at low
  unfold gateStart
  simp only [Nat.sub_mul,Nat.mul_sub,Nat.mul_one] at low ⊢
  omega

theorem EdgeZone.height (p0 : EdgeZone L m p) (lo : gateStart m p ≤ x+3) :
    Regular L (m-3) x := by
  obtain ⟨hm,_,_,gt,_⟩ := p0.space
  have hb := p0.big
  apply p0.top
  rw [Nat.sub_mul] at gt ⊢
  omega

theorem EdgeZone.blank (p0 : EdgeZone L m p) (R : Laws L)
    (lo : gateStart m p ≤ x+1) (up : x≤(m-2)*p+2) (ev : x%2=0) :
    ¬E L (m-2) x ∧ ¬D L (m-2) x ∧ ¬H L (m-2) x := by
  obtain ⟨hm,om,bg,gt,en⟩ := p0.space
  have z := p0.idx
  have hb := p0.big
  have a := evenOn (p0.height (x:=x) (by omega)) (by omega) ev
  have gate : (x/(m-3))%2=0 := by
    apply q0 p0.ep (by omega : (m-3)*p ≤ x)
    rw [Nat.mul_succ];omega
  have d := a.2.2.mpr (fun h => (by omega : ¬x/(m-3)%2=1) (a.2.1.mp h).1)
  refine ⟨p0.zero _ ?_ ev,dOff R (by omega) (by omega) d⟩
  rw [Nat.mul_sub,Nat.mul_one];omega

theorem EdgeZone.hZero (p0 : EdgeZone L m p) (R : Laws L)
    (lo : gateStart m p ≤ x) (up : x≤(m-2)*p+1) (odd : x%2=1) :
    ¬H L (m-1) x := by
  obtain ⟨hm,om,bg,_,_⟩ := p0.space
  have g := evenOff (p0.height (x:=x) (by omega)) (by omega) odd
  have h := p0.blank R (x:=x-1) (by omega) (by omega) (by omega)
  exact hOff R (by omega) (by omega) g.2.1 h.2.1

theorem EdgeZone.lag (p0 : EdgeZone L m p) (R : Laws L)
    (lo : gateStart m p ≤ x) (up : x≤(m-2)*p+1) (odd : x%2=1)
    (one : D L (m-1) x) : E L (m-2) (x-(m-2)) := by
  obtain ⟨hm,om,bg,_,_⟩ := p0.space
  have g := evenOff (p0.height (x:=x) (by omega)) (by omega) odd
  have h := p0.blank R (x:=x-1) (by omega) (by omega) (by omega)
  have hh := ((R.right (by omega : 2≤m-1) (by omega : 2*(m-1)<x)).mp one).1
  have mix : H L (m-2) x := Classical.byContradiction fun no =>
    hh ((R.right (by omega) (by omega)).mpr ⟨g.2.1,h.2.1,no⟩)
  exact Classical.byContradiction fun no =>
    ((R.middle (by omega : 2≤m-2) (by omega : 2*(m-2)<x)).mp mix).2.2.2.2
      ((R.left (by omega) (by omega)).mpr ⟨g.1,h.1,no,h.2.2⟩)

#print axioms EdgeZone.space
#print axioms EdgeZone.blank
#print axioms EdgeZone.lag
end BCert.Advance.Fast
