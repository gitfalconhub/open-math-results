import RiseShift

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Exact maximum when each edge has two independent permissions.
With fixed starting bit, take the first permitted change at every step. -/

def allowed (up down f : Word) (i : Nat) :=
  (¬f i → f (i+1) → up i) ∧ (f i → ¬f (i+1) → down i)

def walk (up down : Word) (first : Prop) : Word
  | 0 => first
  | j+1 => if walk up down first j then ¬down j else up j

def cap (up down : Word) (n : Nat) :=
  max (changes (walk up down False) 0 n) (changes (walk up down True) 0 n)

variable {up down f : Word} {i n : Nat} {first : Prop}

theorem follows (up down : Word) (first : Prop) (i : Nat) :
    allowed up down (walk up down first) i := by
  rw [allowed,walk.eq_2 up down first i]
  by_cases h : walk up down first i <;> simp [h]

private def dist (a b : Prop) := if a ↔ b then 0 else 1

private theorem one (h : allowed up down f i) :
    delta f i + dist (f (i+1)) (walk up down first (i+1)) ≤
      delta (walk up down first) i + dist (f i) (walk up down first i) := by
  rw [delta,delta,walk.eq_2 up down first i]
  unfold allowed at h
  unfold dist
  grind only

theorem best (ok : ∀ i, i<n → allowed up down f i) (e : f 0 ↔ first) :
    changes f 0 n ≤ changes (walk up down first) 0 n := by
  let z := walk up down first
  have h : changes f 0 n + dist (f n) (z n) ≤ changes z 0 n := by
    induction n with
    | zero => simp [walk,z,dist,e,changes,total]
    | succ n ih =>
      have a := ih (fun i hi => ok i (by omega))
      have b := one (first:=first) (ok n (by omega))
      unfold changes at a ⊢
      rw [total,total,Nat.zero_add]
      unfold z at a ⊢
      omega
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem largest (ok : ∀ i, i<n → allowed up down f i) :
    changes f 0 n ≤ cap up down n := by
  by_cases a : f 0
  · exact Nat.le_trans (best ok (show f 0 ↔ True by simp [a])) (Nat.le_max_right _ _)
  exact Nat.le_trans (best ok (show f 0 ↔ False by simp [a])) (Nat.le_max_left _ _)

theorem attainable (up down : Word) (n : Nat) :
    ∃ f, (∀ i, allowed up down f i) ∧ changes f 0 n = cap up down n := by
  by_cases a : changes (walk up down False) 0 n ≤ changes (walk up down True) 0 n
  · exact ⟨_,follows up down True,(Nat.max_eq_right a).symm⟩
  exact ⟨_,follows up down False,(Nat.max_eq_left (by omega)).symm⟩

#print axioms follows
#print axioms best
#print axioms largest
#print axioms attainable
end
end BCert.RiseTransfer
