import RunStep
import NoSplit

/-!
A directed copy lemma. At site r, gains have stopped by u(r).
When the fresh left neighbor is one, losses have stopped by d(r).
Read no earlier than u(r), d(r), and u(r-1)-1. A surviving one
then certifies its right neighbor exactly, so each final drop is
visible at its original location.
-/
namespace BCert.Window.Directed
open Classical Runs
noncomputable section

def retreat (w : Nat → Word) (u T r : Nat) :=
  ∀ t, u ≤ t → t < T → w (t+1) r → w t r

def preserve (w : Nat → Word) (d T r : Nat) :=
  ∀ t, d ≤ t → t < T → w (t+1) (r-1) → w t r → w (t+1) r

def dropAt (v : Word) (r : Nat) := v r ∧ ¬v (r+1)

def drops (v : Word) (a n : Nat) := total (fun j => bit (dropAt v j)) a n

variable {w : Nat → Word} {f z : Word} {u d T r a n s : Nat}

theorem earlier (h : retreat w u T r) (yes : w T r)
    (lo : u≤s) (hi : s≤T) : w s r := by
  have go (j : Nat) (le : j≤T-s) : w (T-j) r := by
    induction j with
    | zero => exact yes
    | succ j ih =>
      have q := ih (by omega)
      rw [show T-j=T-(j+1)+1 by omega] at q
      exact h _ (by omega) (by omega) q
  have y := go (T-s) (by omega)
  rwa [show T-(T-s)=s by omega] at y

theorem neighbor (fall : retreat w u T r) (stay : preserve w d T (r+1))
    (left : w T r) (lo : u ≤ s+1) (low : d ≤ s) (up : s ≤ T)
    (old : w s (r+1)) : w T (r+1) := by
  have step (j : Nat) (bot : s≤j) (top : j≤T) : w j (r+1) := by
    induction bot with
    | refl => exact old
    | @step t st ih =>
      have ge : s≤t := st
      exact stay t (by omega) top (earlier fall left (by omega) top) (ih (by omega))
  exact step T up (Nat.le_refl _)

theorem drop_formula (f : Word) (a n : Nat) :
    changes f a n + bit (f a) = 2*drops f a n + bit (f (a+n)) := by
  have edge (i : Nat) : delta f i + bit (f i) =
      2*bit (dropAt f i) + bit (f (i+1)) := by
    by_cases u : f i <;> by_cases v : f (i+1) <;> simp [delta,bit,dropAt,u,v]
  induction n with
  | zero => simp [changes,drops,total]
  | succ n ih =>
    have one := edge (a+n)
    unfold changes drops at ih ⊢
    rw [total,total,← Nat.add_assoc a n 1]
    omega

theorem included (keep : ∀ i, a≤i → i<a+n → dropAt f i → dropAt z i) :
    drops f a n ≤ drops z a n := by
  apply total_pt
  intro i lo hi
  by_cases q : dropAt f i
  · simp [bit,q,keep i lo hi q]
  simp [bit,q]

theorem variation (keep : ∀ i, a≤i → i<a+n → dropAt f i → dropAt z i)
    (right : f (a+n) → z (a+n)) :
    changes f a n + bit (f a) ≤ changes z a n + bit (z a) := by
  have e : bit (f (a+n)) ≤ bit (z (a+n)) := by
    by_cases b : f (a+n)
    · simp [bit,b,right b]
    simp [bit,b]
  rw [drop_formula,drop_formula]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (included keep)) e

#print axioms earlier
#print axioms neighbor
#print axioms drop_formula
#print axioms included
#print axioms variation
end
end BCert.Window.Directed
