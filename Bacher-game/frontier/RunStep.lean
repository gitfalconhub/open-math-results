import Routing

namespace BCert.Window.Runs
open Classical
noncomputable section

def bit (p : Prop) : Nat := if p then 1 else 0

def rising (f : Word) (r : Nat) : Nat := bit (¬f r ∧ f (r+1))

/-- Number of runs of ones on the sites from a through a+n. -/
def runCount (f : Word) (a n : Nat) : Nat :=
  bit (f a) + total (rising f) a n

def fee (f g : Word) (r : Nat) : Nat :=
  bit ((¬g r ∧ g (r+1) ∧ ¬f (r+1)) ∨
       (g r ∧ ¬g (r+1) ∧ f r ∧ f (r+1) ∧ f (r+2)))

def credit (f g : Word) (r : Nat) : Nat :=
  bit (f r ∧ f (r+1) ∧ ¬g r)

theorem edge (f g : Word) (r : Nat) :
    rising g r + credit f g (r+1) ≤ rising f r + credit f g r + fee f g r := by
  simp only [rising, credit, fee, bit, show r+1+1=r+2 by rfl]
  by_cases x : f r <;> by_cases y : f (r+1) <;> by_cases z : f (r+2) <;>
    by_cases u : g r <;> by_cases v : g (r+1) <;> simp_all

/-- Retaining the last credit lets the local inequality telescope. -/
theorem withCredit (f g : Word) (a n : Nat) :
    runCount g a n + credit f g (a+n) ≤
      runCount f a n + bit (g a ∧ ¬f a) + total (fee f g) a n := by
  induction n with
  | zero =>
    by_cases x : f a <;> by_cases y : f (a+1) <;> by_cases u : g a <;>
      simp [runCount, total, credit, bit, x, y, u]
  | succ n ih =>
    have one := edge f g (a+n)
    unfold runCount at ih ⊢
    rw [total, total, total, ← Nat.add_assoc a n 1]
    omega

theorem step (f g : Word) (a n : Nat) :
    runCount g a n ≤ runCount f a n + bit (g a ∧ ¬f a) + total (fee f g) a n :=
  Nat.le_trans (Nat.le_add_right _ _) (withCredit f g a n)

private theorem edge_eq (f : Word) (r : Nat) :
    2 * rising f r + bit (f r) = delta f r + bit (f (r+1)) := by
  by_cases u : f r <;> by_cases v : f (r+1) <;> simp [rising, bit, delta, u, v]

theorem count_eq (f : Word) (a n : Nat) :
    2 * runCount f a n = changes f a n + bit (f a) + bit (f (a+n)) := by
  induction n with
  | zero => simp [runCount, changes, total, Nat.two_mul]
  | succ n ih =>
    have one := edge_eq f (a+n)
    unfold changes runCount at ih ⊢
    rw [total, total, ← Nat.add_assoc a n 1]
    omega

#print axioms step
#print axioms count_eq
end
end BCert.Window.Runs
