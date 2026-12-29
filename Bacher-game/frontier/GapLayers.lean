import GapChain

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-- Offsets between consecutive rows are the larger row number. -/
def stair : Nat → Nat
  | 0 => 0
  | r+1 => stair r + (r+1)

def place (t x r : Nat) := x + (stair t - stair r)

abbrev ArrayWord := Nat → Word

def rowStock (f : ArrayWord) (t x r : Nat) := gap (f r) (place t x r)

def rowWant (f : ArrayWord) (t x r : Nat) := need (f r) r (place t x r)

def amount (f : ArrayWord) (t x r : Nat) := across (f r) r (place t x r)

def column (f : ArrayWord) (b t x : Nat) : Chain where
  stock j := rowStock f t x (b+j)
  want j := rowWant f t x (b+j+1)

/-- The lower edge is row b. The counted rows are b+1 through b+n. -/
def mass (f : ArrayWord) (b t x n : Nat) :=
  total (fun j => amount f t x (b+j+1)) 0 n

def outlay (p : Chain) (n : Nat) :=
  bit (p.stock 0) + total (fun j => bit (p.extra j)) 0 n

def saved (p : Chain) (n : Nat) :=
  bit (p.free n) + total (fun j => bit (p.unused j)) 0 n

variable {f : ArrayWord} {r x t : Nat}

theorem stairs (le : r ≤ t) : stair r ≤ stair t := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [stair]; omega

theorem previous (le : r+1 ≤ t) :
    place t x r = place t x (r+1) + (r+1) := by
  have h := stairs le
  rw [stair] at h
  unfold place
  rw [stair]
  omega

@[simp] theorem level : place t x t = x := by simp [place]

theorem change (f : ArrayWord) (t x : Nat) (hr : 1 ≤ r) :
    amount f t (x+1) r + bit (rowStock f t x r) =
      amount f t x r + bit (rowWant f t x r) := by
  have g : place t (x+1) r = place t x r + 1 := by unfold place; omega
  unfold amount rowStock rowWant
  rw [g]
  exact slide _ _ hr

theorem layer (f : ArrayWord) (b t x n : Nat) :
    mass f b t (x+1) n +
      total (fun j => bit ((column f b t x).stock (j+1))) 0 n =
    mass f b t x n +
      total (fun j => bit ((column f b t x).want j)) 0 n := by
  unfold mass
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,Nat.zero_add]
    have h := change f t x (by omega : 1 ≤ b+n+1)
    have g : (column f b t x).stock (n+1) = rowStock f t x (b+n+1) := by
      simp [column,Nat.add_assoc]
    rw [g]
    change amount f t (x+1) (b+n+1) + _ = _ at h
    have a : (column f b t x).want n = rowWant f t x (b+n+1) := rfl
    rw [a]
    omega

theorem balance (f : ArrayWord) (b t x n : Nat) :
    mass f b t (x+1) n + saved (column f b t x) n =
    mass f b t x n + outlay (column f b t x) n := by
  have h := layer f b t x n
  have k := (column f b t x).full n
  unfold saved outlay
  omega

#print axioms previous
#print axioms balance
end
end BCert.GapCut
