import RouteWeight

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

variable {p : Field} {r x X : Nat} {w : Word}

/-- A sliding cut pays only for starts whose potential paths reach
the selected part of the final word. -/
theorem smaller (l : Laws p) (hr : 3≤r) (hx : r+3≤x)
    (tr : w (dest p r (x+r+1)) ↔ w (x+r+1)) :
    weight p r (x+1) w + bit (w (x+r+1)) * bit (stoppedAt p r (x+r+1)) =
    weight p r x w + bit (w (x+r+1)) * bit (birth p r (x+r+1)) := by
  have a := GapCut.move_sum (fun t => bit (w (t+r+1)) * bit (short p r t)) x (r+1)
  have b := GapCut.move_sum (fun t => bit (w (t+r-1)) * bit (long p r t)) (x+2) (r-1)
  have c := GapCut.move_sum (fun t => bit (w (t+2)) * bit (carry p r t)) (x+r-1) 2
  have e := step_cost l hr (by omega) tr
  rw [show x+r+1-r-1=x by omega,show x+r+1-r+1=x+2 by omega,
      show x+r+1-2=x+r-1 by omega] at e
  unfold weight
  rw [show x+1+2=x+2+1 by omega,show x+1+r-1=x+r-1+1 by omega]
  rw [show x+(r+1)=x+r+1 by omega] at a
  rw [show x+2+(r-1)=x+r+1 by omega,show x+2+r-1=x+r+1 by omega] at b
  rw [show x+r-1+2=x+r+1 by omega] at c
  omega

theorem ledger (l : Laws p) (hr : 3≤r) (hx : r+3≤x)
    (tr : tracks p r x X w) {m : Nat} (len : x+m≤X) :
    weight p r (x+m) w + price (stoppedAt p r) r x m w =
    weight p r x w + price (birth p r) r x m w := by
  unfold price
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [←Nat.add_assoc,total,total]
    have a := smaller l hr (show r+3≤x+m by omega) (tr _ (by omega) (by omega))
    have b := ih (by omega)
    omega

#print axioms smaller
#print axioms ledger
end Track
end
end BCert.RiseTransfer
