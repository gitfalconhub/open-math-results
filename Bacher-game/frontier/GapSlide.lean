import RunStep

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! A pair of consecutive zeros with an adjacent one.
When both neighboring ones occur we use the left one. -/
def left (f : Word) (x : Nat) := f x ∧ ¬f (x+1) ∧ ¬f (x+2)

def right (f : Word) (x : Nat) :=
  ¬f x ∧ ¬f (x+1) ∧ ¬f (x+2) ∧ f (x+3)

def gap (f : Word) (x : Nat) := left f x ∨ right f x

/-- Two possible uses of the same column in the previous row and at the lag. -/
def need (f : Word) (r y : Nat) :=
  right f (y+r-1) ∨ left f (y+r+1)

/-- Markers whose earlier position is below y and whose position is at least y. -/
def across (f : Word) (r y : Nat) :=
  total (fun x => bit (gap f x)) y (r-1) +
    bit (left f (y+r-1)) + bit (left f (y+r))

variable {f : Word} {r x y : Nat}

theorem gap_iff :
    gap f x ↔ ¬f (x+1) ∧ ¬f (x+2) ∧ (f x ∨ f (x+3)) := by
  unfold gap left right
  by_cases h : f x <;> simp [h]

theorem exclusive (hr : 1 ≤ r) (h : right f (y+r-1)) :
    ¬left f (y+r+1) := by
  have v := h.2.2.2
  rw [show y+r-1+3=y+r+1+1 by omega] at v
  exact fun l => l.2.1 v

theorem cost_gap :
    bit (gap f x) = bit (left f x) + bit (right f x) := by
  by_cases h : left f x
  · have k : ¬right f x := fun t => t.1 h.1
    simp [bit,gap,h,k]
  simp [bit,gap,h]

theorem cost_need (hr : 1 ≤ r) :
    bit (need f r y) = bit (right f (y+r-1)) + bit (left f (y+r+1)) := by
  by_cases h : right f (y+r-1)
  · simp [bit,need,h,exclusive hr h]
  simp [bit,need,h]

theorem move_sum (c : Nat → Nat) (a n : Nat) :
    total c (a+1) n + c a = total c a n + c (a+n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,show a+1+n=a+(n+1) by omega]
    omega

theorem slide (f : Word) (y : Nat) (hr : 1 ≤ r) :
    across f r (y+1) + bit (gap f y) =
      across f r y + bit (need f r y) := by
  have s := move_sum (fun x => bit (gap f x)) y (r-1)
  rw [show y+(r-1)=y+r-1 by omega,cost_gap (x:=y+r-1)] at s
  rw [across,across,cost_need hr,show y+1+r-1=y+r by omega,
    show y+1+r=y+r+1 by omega]
  omega

#print axioms exclusive
#print axioms slide
end
end BCert.GapCut
