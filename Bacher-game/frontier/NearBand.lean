import NearGrid

/-! Two open rows above a regular, closed even row. Only a
five-column interval is needed for the local toggle. -/
namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}


structure Band (L : Field) (g v : Nat) : Prop where
  big : 10≤g
  height : 4*g≤v
  oddRule : ∀ t, v-4≤t → t≤v → (v-t)%2=1 →
    ¬E L (g-2) t ∧ ¬D L (g-2) t ∧ ¬H L (g-2) t
  evenRule : ∀ t, v-4≤t → t≤v → (v-t)%2=0 → D L (g-2) t
  open1 : ∀ t, v-4≤t → t≤v → t/(g-1)%2=1
  open2 : ∀ t, v-4≤t → t≤v → t/g%2=1

variable {g v : Nat}

theorem Band.blank (Q : Band L g v) (R : Laws L)
    (lo : v-2≤t) (hi : t≤v) (even : (v-t)%2=0) :
    ¬E L (g-1) t ∧ ¬D L (g-1) t ∧ ¬H L (g-1) t := by
  have u := Q.big
  have h := Q.height
  have odd := Q.oddRule (t-1) (by omega) (by omega) (by omega)
  have prev := Q.evenRule (t-2) (by omega) (by omega) (by omega)
  have current := Q.evenRule t (by omega) hi even
  rw [show g-2=g-1-1 by omega] at prev current odd
  exact ⟨noPrevious R (by omega) (by omega) (Q.open1 _ (by omega) (by omega))
    odd.2.1 odd.2.2 (dOff R (by omega) (by omega) prev).2 (by omega),
    dOff R (by omega) (by omega) current⟩

theorem Band.off (Q : Band L g v) (R : Laws L) :
    ¬E L g (v-1) ∧ ¬H L g (v-1) := by
  have u := Q.big
  have h := Q.height
  have odd := Q.oddRule (v-1) (by omega) (by omega) (by omega)
  have old := Q.oddRule (v-3) (by omega) (by omega) (by omega)
  have bl := Q.blank R (t:=v-2) (by omega) (by omega) (by omega)
  have no : ¬D L (g-1) (v-3-1) := by
    have e := Q.evenRule (v-3-1) (by omega) (by omega) (by omega)
    rw [show g-2=g-1-1 by omega] at e
    exact (dOff R (by omega) (by omega) e).1
  constructor
  · apply noPrevious R (by omega) (by omega) (Q.open2 _ (by omega) (by omega))
    · rw [show v-1-1=v-2 by omega];exact bl.2.1
    · rw [show v-1-1=v-2 by omega];exact bl.2.2
    · rw [show v-1-2=v-3 by omega];exact hOff R (by omega) (by omega) old.2.1 no
    omega
  apply hOff R (by omega) (by omega) odd.2.1
  rw [show v-1-1=v-2 by omega];exact bl.2.1

theorem Band.toggle (Q : Band L g v) (R : Laws L) :
    E L g v ↔ ¬E L g (v-g) := by
  have h := Q.height
  have u := Q.big
  have z := Q.blank R (t:=v) (by omega) (by omega) (by omega)
  have t := Q.off R
  rw [R.left (by omega) (by omega)]
  exact ⟨fun e => e.2.2.1,fun e => ⟨z.1,t.1,e,t.2⟩⟩

theorem Band.dLag (Q : Band L g v) (R : Laws L) (d : D L g (v-1)) :
    E L (g-1) (v-g) := by
  have h := Q.height
  have u := Q.big
  have z := Q.blank R (t:=v-2) (by omega) (by omega) (by omega)
  have odd := Q.oddRule (v-1) (by omega) (by omega) (by omega)
  have no := ((R.right (by omega : 2≤g) (by omega : 2*g<v-1)).mp d).1
  rw [show g-2=g-1-1 by omega] at odd
  have mix : H L (g-1) (v-1) := by
    apply Classical.byContradiction
    intro off
    apply no
    apply (R.right (by omega) (by omega)).mpr
    rw [show v-1-1=v-2 by omega]
    exact ⟨odd.2.1,z.2.1,off⟩
  apply Classical.byContradiction
  intro clear
  apply ((R.middle (by omega : 2≤g-1) (by omega : 2*(g-1)<v-1)).mp mix).2.2.2.2
  apply (R.left (by omega) (by omega)).mpr
  rw [show v-1-1=v-2 by omega,show v-1-(g-1)=v-g by omega]
  exact ⟨odd.1,z.1,clear,z.2.2⟩

#print axioms Band.blank
#print axioms Band.off
#print axioms Band.toggle
#print axioms Band.dLag
end BCert.Advance.Fast
