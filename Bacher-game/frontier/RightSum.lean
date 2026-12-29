import RightLedger

namespace BCert.RightFlow
open Window Window.Directed Window.Runs
open Classical
noncomputable section

/-- n ordinary edges, N edges on which rises may be used. -/
def mass (f : Frame) (n N : Nat) :=
  total (fun e => bit (mark f n e)) 0 N

def gain (o f : Frame) (d : Gate) (n e : Nat) :=
  demand o f d n e - supply o f d n e

def loss (o f : Frame) (d : Gate) (n e : Nat) :=
  supply o f d n e - demand o f d n e

def newCount (o f : Frame) (d : Gate) (n N : Nat) :=
  bit (carry o f d n 0) - bit (mark o n 0) + total (gain o f d n) 0 N

def unused (o f : Frame) (d : Gate) (n N : Nat) :=
  bit (mark o n 0) - bit (carry o f d n 0) + total (loss o f d n) 0 N

def price (o f : Frame) (d : Gate) (n N : Nat) :=
  bit (¬o.q 0 ∧ f.q 0) + total (fun e => bit (signal o f d n e)) 0 N

variable {o f : Frame} {d : Gate} {n N : Nat}

theorem ledger (o f : Frame) (d : Gate) (n N : Nat) :
    mass f n N + bit (carry o f d n N) + unused o f d n N =
    mass o n (N+1) + newCount o f d n N := by
  induction N with
  | zero =>
    simp only [mass,newCount,unused,total,Nat.zero_add,Nat.add_zero]
    omega
  | succ N ih =>
    have step : bit (mark f n N) + bit (carry o f d n (N+1)) + loss o f d n N =
        bit (mark o n (N+1)) + bit (carry o f d n N) + gain o f d n N := by
      unfold loss gain supply demand
      omega
    unfold mass unused newCount at ih ⊢
    simp only [total,Nat.zero_add] at *
    omega

theorem signed (o f : Frame) (d : Gate) (fit : n ≤ N) :
    mass f n N + unused o f d n N = mass o n (N+1) + newCount o f d n N := by
  have l := ledger o f d n N
  have empty : ¬ carry o f d n N := fun h => (Nat.not_lt.mpr fit) h.1
  rwa [show bit (carry o f d n N) = 0 by simp [bit,empty],Nat.add_zero] at l

theorem starts (o f : Frame) (d : Gate) (n : Nat) :
    bit (carry o f d n 0) - bit (mark o n 0) ≤ bit (¬o.q 0 ∧ f.q 0) := by
  by_cases v : carry o f d n 0
  · by_cases h : o.q 0
    · have m : mark o n 0 := .inl ⟨v.1,h,v.2.2.1⟩
      simp [bit,v,m]
    simp [bit,v,h,v.2.1]
  simp [bit,v]

theorem budget (p : Valid o f d n) (N : Nat) :
    newCount o f d n N ≤ price o f d n N := by
  apply Nat.add_le_add (starts o f d n)
  apply total_pt
  intro e _ _
  have eq := cost p e
  unfold gain
  omega

theorem next (p : Valid o f d n) (fit : n ≤ N) :
    mass f n N + unused o f d n N ≤ mass o n (N+1) + price o f d n N := by
  rw [signed o f d fit]
  exact Nat.add_le_add_left (budget p N) _

#print axioms signed
#print axioms budget
#print axioms next
end
end BCert.RightFlow
