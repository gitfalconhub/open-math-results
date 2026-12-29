import Windows

/-!
An exact edge count with the left boundary included.
Only isolated zeros can take a binary word above the two-thirds line
apart from the two endpoint terms. -/
namespace BCert.Window.Intervals
open Classical
noncomputable section

def previous (v : Word) (a t : Nat) := a<t ∧ v (t-1)

def state (v : Word) (a t : Nat) :=
  if v t then 1 else if previous v a t then 2 else 0

def isolated (v : Word) (a t : Nat) :=
  if previous v a t ∧ ¬v t ∧ v (t+1) then 1 else 0

/-- An 11 edge, or a 00 edge without an immediately preceding one
inside the interval. -/
def flat (v : Word) (a t : Nat) :=
  if (v t ∧ v (t+1)) ∨ (¬previous v a t ∧ ¬v t ∧ ¬v (t+1)) then 1 else 0

def holes (v : Word) (a n : Nat) := total (isolated v a) a n
def flats (v : Word) (a n : Nat) := total (flat v a) a n

theorem identity (v : Word) {a t : Nat} (h : a≤t) :
    3*delta v t + 2*flat v a t + state v a t =
      2 + 2*isolated v a t + state v a (t+1) := by
  have q : previous v a (t+1) ↔ v t := by
    simp [previous,show a<t+1 by omega]
  by_cases b : previous v a t <;> by_cases x : v t <;> by_cases y : v (t+1) <;>
    simp [delta,flat,isolated,state,q,b,x,y]

theorem exact_count (v : Word) (a n : Nat) :
    3*changes v a n + 2*flats v a n + state v a a =
      2*n + 2*holes v a n + state v a (a+n) := by
  induction n with
  | zero => simp [changes,holes,flats,total]
  | succ n ih =>
    have e := identity v (show a≤a+n by omega)
    have w : a+n.succ=a+n+1 := rfl
    unfold changes holes flats at ih ⊢
    rw [total,total,total,w]
    omega

theorem estimate (v : Word) (a n : Nat) :
    3*changes v a n + 2*flats v a n ≤ 2*n + 2*holes v a n + 2 := by
  have s : state v a (a+n) ≤ 2 := by
    unfold state
    split <;> try omega
    split <;> omega
  have := exact_count v a n
  omega

#print axioms identity
#print axioms exact_count
#print axioms estimate
end
end BCert.Window.Intervals
