import RiseScreen

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Keep the signed upper estimate or replace every later observation
by a test on the preceding row. -/
def bill (p : Field) (r x w : Nat) :=
  total (fun z => bit (sign p r (z+r+1))) x w

def estimate (p : Field) (r x w : Nat) :=
  total (fun z => bit (test p r (z+r+1))) x w

variable {p : Field} {r x : Nat}

theorem signed (l : Laws p) (hr : 3≤r) (hx : r+3≤x) (w : Nat) :
    additions p r x w ≤ bill p r x w := by
  unfold additions bill
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [total,total]
    apply Nat.add_le_add ih
    by_cases y : birth p r (x+w+r+1)
    · have d := (step l hr (by omega) y.1).resolve_left y.2
      simp [bit,y,d]
    simp [bit,y]

theorem earlier (l : Laws p) (hr : 3≤r) (hx : r+5≤x) (w : Nat) :
    additions p r x w ≤ estimate p r x w := by
  unfold additions estimate
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [total,total]
    apply Nat.add_le_add ih
    by_cases y : birth p r (x+w+r+1)
    · simp [bit,y,screen l hr (by omega) y]
    simp [bit,y]

theorem bound (l : Laws p) (hr : 3≤r) (hx : r+5≤x) (w : Nat) :
    mass p r (x+w) + removals p r x w ≤
      mass p r x + min (bill p r x w) (estimate p r x w) := by
  rw [account l hr (by omega)]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.le_min.mpr ⟨signed l hr (by omega) w,earlier l hr hx w⟩)

#print axioms signed
#print axioms earlier
#print axioms bound
end
end BCert.RiseTransfer
