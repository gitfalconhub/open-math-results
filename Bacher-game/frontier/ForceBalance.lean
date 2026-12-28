import CopyCost

/-! Variation along a scan with two named sources of forced values. -/
namespace BCert.Window.Scan
open Classical
noncomputable section

def push (f g : Word) (r : Nat) :=
  if (f r ↔ f (r+1)) ∧ (g r ↔ f r) ∧ ¬(g r ↔ g (r+1)) then 1 else 0

def erase (f g : Word) (r : Nat) :=
  if ¬(f r ↔ f (r+1)) ∧ (g r ↔ f (r+1)) ∧ (g r ↔ g (r+1)) then 1 else 0

/-- Cost of a new forced value is paid only at its first site. -/
def turn (low high : Word) (r : Nat) :=
  (low (r+1) ∧ ¬low r) ∨ (high (r+1) ∧ ¬high r)

def fee (low high : Word) (r : Nat) := if turn low high r then 1 else 0

def Forced (f g low high : Word) (r : Nat) :=
  (high r → g r) ∧ (low r → ¬g r) ∧
  (g r → ¬g (r-1) → ¬f r → high r) ∧
  (¬g r → g (r-1) → f r → low r)

variable {f g low high : Word} {r a n : Nat}

theorem exactStep (f g : Word) (r : Nat) :
    delta g r + diff g f (r+1) + 2*erase f g r =
      delta f r + diff g f r + 2*push f g r := by
  by_cases a : f r <;> by_cases b : f (r+1) <;>
    by_cases c : g r <;> by_cases d : g (r+1) <;>
    simp [push,erase,delta,diff,a,b,c,d]

theorem exactCost (f g : Word) (a n : Nat) :
    changes g a n + diff g f (a+n) + 2*total (erase f g) a n =
      changes f a n + diff g f a + 2*total (push f g) a n := by
  induction n with
  | zero => simp [total,changes]
  | succ n ih =>
    have h := exactStep f g (a+n)
    unfold changes at ih ⊢
    rw [total,total,total,total,←Nat.add_assoc a n 1]
    omega

theorem origin (left : Forced f g low high r) (right : Forced f g low high (r+1))
    (x : g (r+1)) (u : ¬g r) (v : ¬f (r+1)) : high (r+1) ∧ ¬high r :=
  ⟨right.2.2.1 x u v,fun h => u (left.1 h)⟩

theorem newTurn (left : Forced f g low high r) (right : Forced f g low high (r+1)) :
    (turn low high r) ∨ (g (r+1) ↔ g r) ∨ (g (r+1) ↔ f (r+1)) := by
  by_cases t : g (r+1) ↔ g r
  · exact .inr (.inl t)
  by_cases q : g (r+1) ↔ f (r+1)
  · exact .inr (.inr q)
  left
  by_cases x : g (r+1)
  · exact .inr (origin left right x (fun y => t (iff_of_true x y))
      (fun y => q (iff_of_true x y)))
  have up : g r := Classical.byContradiction (fun y => t (iff_of_false x y))
  have old : f (r+1) := Classical.byContradiction (fun y => q (iff_of_false x y))
  exact .inl ⟨right.2.2.2 x up old,fun h => left.2.1 h up⟩

theorem push_fee (left : Forced f g low high r) (right : Forced f g low high (r+1)) :
    push f g r ≤ fee low high r := by
  unfold push fee
  split
  · rename_i b
    have t := (newTurn left right).resolve_right (fun e => e.elim
      (fun h => b.2.2 h.symm) (fun h => b.2.2 ((b.2.1.trans b.1).trans h.symm)))
    rw [if_pos t]
    exact Nat.le_refl _
  exact Nat.zero_le _

theorem force_cost (laws : ∀ r, a≤r → r≤a+n → Forced f g low high r) :
    changes g a n + diff g f (a+n) + 2*total (erase f g) a n ≤
      changes f a n + diff g f a + 2*total (fee low high) a n := by
  rw [exactCost]
  have q : total (push f g) a n ≤ total (fee low high) a n := by
    apply total_pt
    intro r lo up
    exact push_fee (laws r lo (by omega)) (laws (r+1) (by omega) up)
  omega

#print axioms exactCost
#print axioms newTurn
#print axioms push_fee
#print axioms force_cost
end
end BCert.Window.Scan
