import Windows

/-!
Maximum variation on an interval with partially specified bits.
Given the first bit, change at every free site. Any advantage from
departing from this rule must be paid for by an earlier missed change.
-/
namespace BCert.Window
open Classical
noncomputable section

/-- Starting at a, use the prescribed bits whenever they are known.
The first free choice at a is supplied by first. Later free sites toggle. -/
def completion (known guess : Word) (a : Nat) (first : Prop) : Word
  | 0 => if known 0 then guess 0 else first
  | r+1 => if known (r+1) then guess (r+1) else
      if r < a then first else ¬completion known guess a first r

variable {known guess y : Word} {a n r : Nat} {first : Prop}

theorem completion_known (h : known r) :
    completion known guess a first r ↔ guess r := by
  cases r <;> simp [completion, h]

private def distance (p q : Prop) : Nat := if p ↔ q then 0 else 1

private theorem completion_step {z : Word}
    (right : (y (r+1) ↔ z (r+1)) ∨ (z (r+1) ↔ ¬z r)) :
    delta y r + distance (y (r+1)) (z (r+1)) ≤
      delta z r + distance (y r) (z r) := by
  by_cases u : y r <;> by_cases v : y (r+1) <;>
    by_cases s : z r <;> by_cases t : z (r+1) <;>
    simp_all [delta, distance]

/-- Optimality for a prescribed starting bit. The starting guess takes
precedence when a itself is known. -/
theorem completion_best
    (ok : ∀ r, a ≤ r → r ≤ a+n → known r → (y r ↔ guess r))
    (start : ¬known a → (y a ↔ first)) :
    changes y a n ≤ changes (completion known guess a first) a n := by
  let z := completion known guess a first
  have init : y a ↔ z a := by
    by_cases h : known a
    · exact (ok a (by omega) (by omega) h).trans (completion_known h).symm
    · apply (start h).trans
      unfold z
      cases a <;> simp [completion, h]
  have all (m : Nat) (le : m ≤ n) :
      changes y a m + distance (y (a+m)) (z (a+m)) ≤ changes z a m := by
    induction m with
    | zero => simp [changes, total, distance, init]
    | succ m ih =>
      have prev := ih (by omega)
      have next : (y (a+m+1) ↔ z (a+m+1)) ∨ (z (a+m+1) ↔ ¬z (a+m)) := by
        by_cases h : known (a+m+1)
        · exact Or.inl ((ok _ (by omega) (by omega) h).trans (completion_known h).symm)
        · right
          unfold z
          rw [completion, if_neg h, if_neg (by omega : ¬a+m < a)]
      have step := completion_step next
      unfold changes at prev ⊢
      rw [total, total, ← Nat.add_assoc a m 1]
      omega
  exact Nat.le_trans (Nat.le_add_right _ _) (all n (Nat.le_refl n))

/-- Both completions use the same first bit when it is prescribed. -/
def ceilingCost (known guess : Word) (a n : Nat) : Nat :=
  max (changes (completion known guess a True) a n)
    (changes (completion known guess a False) a n)

theorem ceiling_ge {known guess y : Word} {a n : Nat}
    (ok : ∀ r, a ≤ r → r ≤ a+n → known r → (y r ↔ guess r)) :
    changes y a n ≤ ceilingCost known guess a n := by
  unfold ceilingCost
  by_cases h : y a
  · exact Nat.le_trans (completion_best (first:=True) ok (fun _ => iff_true_intro h))
      (Nat.le_max_left _ _)
  · exact Nat.le_trans (completion_best (first:=False) ok (fun _ => iff_false_intro h))
      (Nat.le_max_right _ _)

theorem ceiling_attained (known guess : Word) (a n : Nat) :
    ∃ y : Word, (∀ r, a ≤ r → r ≤ a+n → known r → (y r ↔ guess r)) ∧
      changes y a n = ceilingCost known guess a n := by
  unfold ceilingCost
  rcases Nat.le_total (changes (completion known guess a True) a n)
      (changes (completion known guess a False) a n) with h|h
  · exact ⟨completion known guess a False, fun _ _ _ h => completion_known h,
      (Nat.max_eq_right h).symm⟩
  · exact ⟨completion known guess a True, fun _ _ _ h => completion_known h,
      (Nat.max_eq_left h).symm⟩

/-- Each adjacent pair of equal prescribed bits costs one possible change.
Additional losses can occur across several consecutive free sites. -/
theorem ceiling_locked (known guess : Word) (a n : Nat) :
    ceilingCost known guess a n +
      total (fun r => if known r ∧ known (r+1) ∧ (guess r ↔ guess (r+1)) then 1 else 0) a n
      ≤ n := by
  obtain ⟨y, ok, eq⟩ := ceiling_attained known guess a n
  rw [← eq]
  clear eq
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have prev := ih (fun r lo hi => ok r lo (by omega))
    unfold changes at prev ⊢
    rw [total, total]
    split
    · rename_i h
      have same := (ok (a+n) (by omega) (by omega) h.1).trans
        (h.2.2.trans (ok (a+n+1) (by omega) (by omega) h.2.1).symm)
      rw [delta, if_pos same]
      omega
    · rw [delta]
      split <;> omega

#print axioms completion_best
#print axioms ceiling_ge
#print axioms ceiling_attained
#print axioms ceiling_locked
end
end BCert.Window
