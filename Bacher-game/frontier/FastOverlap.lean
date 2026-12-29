import FastTurn

/-! The overlap starts four columns sooner than in Overlap.lean.
The D exclusion at the very first even column is useful even before
we can eliminate its E value. -/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {m b t x y : Nat}

structure Sync (L : Field) (m b : Nat) : Prop extends Zone m b where
  now : ∀ j ≥ (m-2)*b, Regular L (m-2) j
  inside : ∀ j ≥ (m-3)*b, Regular L (m-3) j
  old : ∀ j ≥ (m-6)*(b-2)+1, Regular L (m-5) j

theorem Sync.gates (p : Sync L m b) (lo : m*(b-1) ≤ x+3) (up : x ≤ (m-2)*b)
    (ev : x%2=0) : D L (m-3) x := by
  have bg := p.toZone.space
  have hb := p.hb
  have eb := p.eb
  have om := p.om
  have high := p.high
  have low := p.low
  rw [Nat.mul_sub] at lo
  rw [Nat.sub_mul] at up
  have minX : (m-3)*b ≤ x := by rw [Nat.sub_mul];omega
  have endX : x < (m-3)*(b+1) := by rw [Nat.mul_succ,Nat.sub_mul];omega
  have a := evenOn (p.inside _ minX) (by omega) ev
  exact a.2.2.mpr (fun h => (by have := q0 eb minX endX;omega : ¬x/(m-3)%2=1)
    (a.2.1.mp h).1)

theorem Sync.top (p : Sync L m b) (lo : m*(b-1) ≤ x+3) (od : x%2=1) :
    ¬E L (m-3) x ∧ ¬D L (m-3) x ∧ ¬H L (m-3) x := by
  have bg := p.toZone.space
  have om := p.om
  have low := p.low
  rw [Nat.mul_sub] at lo
  apply evenOff (p.inside _ _) (by omega) od
  rw [Nat.sub_mul]
  omega

theorem Sync.emptyA (p : Sync L m b) (R : Laws L) (lo : m*(b-1) ≤ x+1)
    (ev : x%2=0) : ¬E L (m-2) x ∧ ¬D L (m-2) x ∧ ¬H L (m-2) x := by
  have hm := p.hm
  have hb := p.hb
  have om := p.om
  have big : 2*m+6 < m*(b-1) := by
    have := Nat.mul_le_mul_left m (show 7 ≤ b-1 by omega)
    omega
  by_cases u : (m-2)*b ≤ x
  · have o := p.now x u
    rw [Regular,if_pos (by omega)] at o
    exact ⟨fun e => (by omega : ¬x%2=1) (o.1.mp e),
      fun d => (by omega : ¬x%2=1) (o.2.1.mp d),o.2.2⟩
  have mask := dOff R (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<x)
    (p.gates (by omega) (by omega) ev)
  have pre := (dOff R (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<x-2)
    (p.gates (by omega) (by omega) (by omega))).2
  have top := p.top (x:=x-1) (by omega) (by omega)
  have low : (m-2)*(b-1) ≤ x-1 := by
    rw [Nat.sub_mul]
    omega
  have q := oddRange (by omega) (by omega) p.eb low (by omega)
  exact ⟨noPrevious R (by omega) (by omega) q top.2.1 top.2.2 pre (by omega),mask⟩

theorem Sync.noH (p : Sync L m b) (R : Laws L) (lo : m*(b-1) ≤ x+2)
    (od : x%2=1) : ¬H L (m-1) x := by
  have b8 := p.hb
  have mh := p.hm
  have u := Nat.mul_le_mul_left m (show 7 ≤ b-1 by omega)
  have off : ¬D L (m-2) (x-1) := by
    by_cases close : x-1 ≤ (m-2)*b
    · exact (dOff R (by omega : 2≤m-2) (by omega : 2*(m-2)<x-1)
        (p.gates (by omega) close (by omega))).1
    have q := p.now (x-1) (by omega)
    have om := p.om
    rw [Regular,if_pos (by omega)] at q
    exact fun h => (by omega : ¬(x-1)%2=1) (q.2.1.mp h)
  exact hOff R (by omega : 3 ≤ m-1) (by omega : 2*(m-1)<x) (p.top (by omega) od).2.1 off

theorem Sync.noE (p : Sync L m b) (R : Laws L) (lo : m*(b-1) ≤ x)
    (up : x ≤ (m-2)*b+1) (od : x%2=1) : ¬E L (m-1) x := by
  have b8 := p.hb
  have mh := p.hm
  have u := Nat.mul_le_mul_left m (show 7 ≤ b-1 by omega)
  have low : (m-1)*(b-1) ≤ x-1 := by rw [Nat.sub_mul];omega
  have hi : x-1 < (m-1)*b := by
    have a := p.toZone.space
    rw [Nat.sub_mul] at up ⊢
    omega
  have q := oddRange (by omega) (by omega) p.eb low hi
  have top := (p.emptyA R (x:=x-1) (by omega) (by omega)).2
  exact noPrevious R (by omega) (by omega) q top.1 top.2
    (p.noH R (x:=x-2) (by omega) (by omega)) (by omega)

theorem Sync.pushD (p : Sync L m b) (R : Laws L) (lo : m*(b-1) ≤ x)
    (od : x%2=1) (cur : D L (m-1) x) : E L (m-2) (x-(m-2)) := by
  have b8 := p.hb
  have mh := p.hm
  have u := Nat.mul_le_mul_left m (show 7 ≤ b-1 by omega)
  have a := (R.right (by omega : 2 ≤ m-1) (by omega : 2*(m-1)<x)).mp cur
  have top := p.top (by omega) od
  have e := p.emptyA R (x:=x-1) (by omega) (by omega)
  have ha : H L (m-2) x := by
    apply Classical.byContradiction
    intro no
    exact a.1 ((R.right (by omega) (by omega)).mpr ⟨top.2.1,e.2.1,no⟩)
  apply Classical.byContradiction
  intro no
  exact ((R.middle (by omega : 2 ≤ m-2) (by omega : 2*(m-2)<x)).mp ha).2.2.2.2
    ((R.left (by omega) (by omega)).mpr ⟨top.1,e.1,no,e.2.2⟩)

#print axioms Sync.pushD
end BCert.Advance.Fast
