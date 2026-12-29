import RiseSigns
import GapSlide

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Slide a single cut by one column. Each kind of position has a
different length of time in the count. -/
def mass (p : Field) (r x : Nat) :=
  total (fun t => bit (short p r t)) x (r+1) +
  total (fun t => bit (long p r t)) (x+2) (r-1) +
  total (fun t => bit (carry p r t)) (x+r-1) 2

def spent (p : Field) (r t : Nat) :=
  bit (short p r (t-r-1)) + bit (long p r (t-r+1)) + bit (carry p r (t-2))

def lost (p : Field) (r t : Nat) :=
  spent p r t - bit (arrives p r t)

def additions (p : Field) (r x w : Nat) :=
  total (fun z => bit (birth p r (z+r+1))) x w

def removals (p : Field) (r x w : Nat) :=
  total (fun z => lost p r (z+r+1)) x w

variable {p : Field} {r x w : Nat}

theorem balance (p : Field) (r t : Nat) :
    bit (arrives p r t) + lost p r t = spent p r t + bit (birth p r t) := by
  have z : (spent p r t = 0) ↔ ¬leaves p r t := by
    simp [spent,leaves,bit,not_or,and_assoc]
  unfold lost birth
  by_cases a : arrives p r t
  · by_cases b : leaves p r t
    · have v : spent p r t ≠ 0 := fun h => z.mp h b
      simp only [bit,a,b,not_true_eq_false,and_false,if_true,if_false]
      omega
    simp [bit,a,b,z.mpr b]
  simp [bit,a]

theorem slide (l : Laws p) (hr : 3≤r) (hx : r+3≤x) :
    mass p r (x+1) + lost p r (x+r+1) =
      mass p r x + bit (birth p r (x+r+1)) := by
  have a := GapCut.move_sum (fun t => bit (short p r t)) x (r+1)
  have b := GapCut.move_sum (fun t => bit (long p r t)) (x+2) (r-1)
  have c := GapCut.move_sum (fun t => bit (carry p r t)) (x+r-1) 2
  have e := balance p r (x+r+1)
  rw [single l hr (by omega),spent,show x+r+1-r-1=x by omega,
    show x+r+1-r+1=x+2 by omega,show x+r+1-2=x+r-1 by omega] at e
  unfold mass
  rw [show x+1+2=x+2+1 by omega,show x+1+r-1=x+r-1+1 by omega]
  rw [show x+(r+1)=x+r+1 by omega] at a
  rw [show x+2+(r-1)=x+r+1 by omega] at b
  rw [show x+r-1+2=x+r+1 by omega] at c
  omega

theorem account (l : Laws p) (hr : 3≤r) (hx : r+3≤x) (w : Nat) :
    mass p r (x+w) + removals p r x w =
      mass p r x + additions p r x w := by
  unfold removals additions
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [←Nat.add_assoc,total,total]
    have a := slide l hr (show r+3≤x+w by omega)
    omega

#print axioms balance
#print axioms slide
#print axioms account
end
end BCert.RiseTransfer
