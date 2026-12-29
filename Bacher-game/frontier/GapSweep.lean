import GapLayers

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! Cancellation through any finite number of physical columns.
The upper bound discards all unused supplies, independently at each step. -/
def charges (f : ArrayWord) (b t x n w : Nat) :=
  total (fun u => outlay (column f b t u) n) x w

def credits (f : ArrayWord) (b t x n w : Nat) :=
  total (fun u => saved (column f b t u) n) x w

def excess (p : Chain) (n : Nat) := outlay p n - saved p n

def gross (f : ArrayWord) (b t x n w : Nat) :=
  total (fun u => excess (column f b t u) n) x w

theorem accounts (f : ArrayWord) (b t x n w : Nat) :
    mass f b t (x+w) n + credits f b t x n w =
      mass f b t x n + charges f b t x n w := by
  unfold charges credits
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [←Nat.add_assoc,total,total]
    have q := balance f b t (x+w) n
    omega

theorem upper (f : ArrayWord) (b t x n w : Nat) :
    mass f b t (x+w) n ≤ mass f b t x n + gross f b t x n w := by
  unfold gross
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [←Nat.add_assoc,total,excess]
    have q := balance f b t (x+w) n
    omega

theorem last_row (f : ArrayWord) (b t x n : Nat) (ht : t = b+n+1) :
    mass f b t x (n+1) = mass f b t x n + across (f t) t x := by
  unfold mass
  rw [total,Nat.zero_add,←ht,amount,level]

theorem exact_top (f : ArrayWord) (b t x n w : Nat) (ht : t = b+n+1) :
    across (f t) t (x+w) + mass f b t (x+w) n + credits f b t x (n+1) w =
      mass f b t x (n+1) + charges f b t x (n+1) w := by
  have q := accounts f b t x (n+1) w
  rw [last_row f b t (x+w) n ht] at q
  omega

#print axioms accounts
#print axioms upper
#print axioms exact_top
end
end BCert.GapCut
