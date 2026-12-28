import Routing

namespace BCert.Window
open Classical

noncomputable def diff (g f : Word) (r : Nat) : Nat :=
  if g r ↔ f r then 0 else 1

private theorem copy_edge {f g bad : Word} {r : Nat}
    (ok : bad (r+1) ∨ (g (r+1) ↔ g r) ∨ (g (r+1) ↔ f (r+1))) :
    delta g r + diff g f (r+1) ≤
      delta f r + diff g f r + 2 * (if bad (r+1) then 1 else 0) := by
  by_cases x : f r <;> by_cases y : f (r+1) <;>
    by_cases u : g r <;> by_cases v : g (r+1) <;>
    by_cases b : bad (r+1) <;> simp_all [delta, diff]

/-- Copying the preceding output or the current input preserves the
variation bound with endpoint discrepancies. A free replacement costs two. -/
theorem copy_cost {f g bad : Word} {a n : Nat}
    (step : ∀ r, a < r → r ≤ a+n →
      bad r ∨ (g r ↔ g (r-1)) ∨ (g r ↔ f r)) :
    changes g a n + diff g f (a+n) ≤ changes f a n + diff g f a +
      2 * total (fun r => if bad (r+1) then 1 else 0) a n := by
  induction n with
  | zero => simp [changes, total]
  | succ n ih =>
    have prev := ih (fun r lo hi => step r lo (by omega))
    have right := step (a+n+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at right
    have next := copy_edge right
    unfold changes at prev ⊢
    rw [total, total, total, ← Nat.add_assoc a n 1]
    omega

#print axioms copy_cost
end BCert.Window
