import FlowTruth
import ForceBalance

namespace BCert.Second.Trace
open BCert.Window BCert.Window.Scan

def low (p : Field) (i t r : Nat) := zeroAt p i (atX i (t+1) r)
def upper (p : Field) (i t r : Nat) := oneAt p i (atX i (t+1) r)

variable {p : Field} {i t r a n N : Nat}

theorem jump (i t r : Nat) : atX i (t+1) r = atX i t r + i := by
  unfold atX
  rw [Nat.mul_succ]
  omega

theorem nextBand (hi : 6≤i) (ht : 2≤t) (even : t%2=0) (hr : 1≤r) (fit : 2*r<i) :
    2*i+4 ≤ atX i (t+1) r ∧ ((atX i (t+1) r+i-1)/i)%2=0 ∧
    ((atX i (t+1) r+i-2)/i)%2=0 := by
  have b := high (i:=i) ht hr
  constructor
  · rw [jump]
    omega
  rw [← jump,gate_eq hr fit]
  have q : (atX i (t+1+1) r-2)/i = t+1+1 := by
    unfold atX
    rw [show i*(t+1+1)+2*r-2=i*(t+1+1)+(2*r-2) by omega, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega),Nat.add_zero]
  rw [q]
  omega

theorem forces (l : Laws p) (hi : 6≤i) (ht : 2≤t) (even : t%2=0)
    (hr : 1≤r) (fit : 2*r<i) :
    Forced (band p i t) (band p i (t+2)) (low p i t) (upper p i t) r := by
  obtain ⟨big,b,c⟩ := nextBand hi ht even hr fit
  have h := limits l hi big b c
  have e : atX i (t+1) r + i - 2 = atX i (t+2) (r-1) := by
    rw [← jump,show t+1+1=t+2 by omega]
    unfold atX
    omega
  rw [e,jump i t r,Nat.add_sub_cancel] at h
  unfold Forced low upper band
  rw [jump i (t+1) r,jump i t r]
  exact h

noncomputable def attacks (p : Field) (i t a n : Nat) :=
  total (fee (low p i t) (upper p i t)) a n

noncomputable def clears (p : Field) (i t a n : Nat) :=
  total (erase (band p i t) (band p i (t+2))) a n

theorem stepCost (l : Laws p) (hi : 6≤i) (ht : 2≤t) (even : t%2=0)
    (ha : 1≤a) (fit : 2*(a+n)<i) :
    changes (band p i (t+2)) a n + Window.diff (band p i (t+2)) (band p i t) (a+n) +
        2*clears p i t a n ≤
    changes (band p i t) a n + Window.diff (band p i (t+2)) (band p i t) a +
        2*attacks p i t a n :=
  force_cost fun _ _ _ => forces l hi ht even (by omega) (by omega)

noncomputable def journey (p : Field) (i t N r : Nat) :=
  total (fun j => Window.diff (band p i (t+2*j+2)) (band p i (t+2*j)) r) 0 N

noncomputable def allSteps (h : Field → Nat → Nat → Nat → Nat → Nat)
    (p : Field) (i t N a n : Nat) := total (fun j => h p i (t+2*j) a n) 0 N

theorem runCost (l : Laws p) (hi : 6≤i) (ht : 2≤t) (even : t%2=0)
    (ha : 1≤a) (fit : 2*(a+n)<i) (N : Nat) :
    changes (band p i (t+2*N)) a n + journey p i t N (a+n) +
        2*allSteps clears p i t N a n ≤
    changes (band p i t) a n + journey p i t N a +
        2*allSteps attacks p i t N a n := by
  induction N with
  | zero => simp [journey,allSteps,total]
  | succ N ih =>
    have step := stepCost (t:=t+2*N) l hi (by omega) (by omega) ha fit
    unfold journey allSteps at ih ⊢
    simp only [total, Nat.zero_add,show t+2*(N+1)=t+2*N+2 by omega]
    omega

#print axioms nextBand
#print axioms forces
#print axioms stepCost
#print axioms runCost
end BCert.Second.Trace
