import Completion

/-!
Flip the odd-indexed sites, then read only the prescribed sites.
Each change in this subsequence costs exactly one edge of maximum
variation in the original word, even across a gap of free sites.
-/
namespace BCert.Window
open Classical
noncomputable section

def pinPhase (guess : Word) (r : Nat) : Prop := guess r ↔ r%2 = 0

/-- Last prescribed phase among the sites from a through a+n, inclusive. -/
def lastPin (known guess : Word) (a : Nat) : Nat → Option Prop
  | 0 => if known a then some (pinPhase guess a) else none
  | n+1 => if known (a+n+1) then some (pinPhase guess (a+n+1))
      else lastPin known guess a n

def pinFee (prev : Option Prop) (q : Prop) : Nat :=
  match prev with
  | none => 0
  | some p => if p ↔ q then 0 else 1

/-- Changes in the ordered subsequence of prescribed phases.
The first prescribed site incurs no charge. -/
def pinLoss (known guess : Word) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pinLoss known guess a n +
      if known (a+n+1) then pinFee (lastPin known guess a n) (pinPhase guess (a+n+1))
      else 0

variable {known guess : Word} {a n : Nat}

private theorem phase_step (y : Word) (r : Nat) :
    (pinPhase y r ↔ pinPhase y (r+1)) ↔ (y (r+1) ↔ ¬ y r) := by
  unfold pinPhase
  have par : ((r+1)%2 = 0) ↔ ¬ r%2 = 0 := by omega
  rw [par]
  by_cases hr : r%2 = 0 <;> by_cases left : y r <;> by_cases right : y (r+1) <;>
    simp [hr, left, right]

private theorem phase_delta (y : Word) (r : Nat) :
    delta y r + (if pinPhase y r ↔ pinPhase y (r+1) then 0 else 1) = 1 := by
  simp only [phase_step]
  by_cases left : y r <;> by_cases right : y (r+1) <;> simp [delta, left, right]

private theorem toggle_free (first : Prop) (h : ¬ known (a+n+1)) :
    completion known guess a first (a+n+1) ↔ ¬ completion known guess a first (a+n) := by
  rw [completion, if_neg h, if_neg (by omega : ¬a+n < a)]

private theorem free_step (first : Prop) (h : ¬ known (a+n+1)) :
    changes (completion known guess a first) a (n+1) =
      changes (completion known guess a first) a n + 1 := by
  unfold changes
  rw [total]
  have e := toggle_free (guess := guess) first h
  by_cases left : completion known guess a first (a+n) <;> simp [delta, e, left]

/-- After the first prescribed site, both completions have its phase
until the next prescribed site. -/
private theorem phase_last (first : Prop) {q : Prop}
    (h : lastPin known guess a n = some q) :
    pinPhase (completion known guess a first) (a+n) ↔ q := by
  induction n with
  | zero =>
    rw [lastPin] at h
    split at h
    · rename_i hk
      cases h
      simp [pinPhase, completion_known hk]
    contradiction
  | succ n ih =>
    rw [lastPin] at h
    rw [← Nat.add_assoc]
    split at h
    · rename_i hk
      cases h
      simp [pinPhase, completion_known hk]
    rename_i hk
    exact ((phase_step _ _).mpr (toggle_free first hk)).symm.trans (ih h)

/-- Before the first pin, both completions alternate and disagree. -/
private theorem before_pin (h : lastPin known guess a n = none) :
    (∀ first : Prop, changes (completion known guess a first) a n = n) ∧
    (completion known guess a True (a+n) ↔ ¬ completion known guess a False (a+n)) := by
  induction n with
  | zero =>
    rw [lastPin] at h
    split at h
    · contradiction
    rename_i hk
    refine ⟨fun _ => rfl, ?_⟩
    cases a <;> simp [completion, hk]
  | succ n ih =>
    rw [lastPin] at h
    split at h
    · contradiction
    rename_i hk
    obtain ⟨full, opposite⟩ := ih h
    refine ⟨fun first => ?_, ?_⟩
    · rw [free_step first hk, full]
    rw [← Nat.add_assoc, toggle_free True hk, toggle_free False hk, opposite]

private theorem pinned_step (first : Prop) {q : Prop}
    (hp : lastPin known guess a n = some q) (hk : known (a+n+1)) :
    changes (completion known guess a first) a (n+1) +
      pinFee (some q) (pinPhase guess (a+n+1)) =
      changes (completion known guess a first) a n + 1 := by
  have here : pinPhase (completion known guess a first) (a+n+1) ↔
      pinPhase guess (a+n+1) := by
    simp [pinPhase, completion_known hk]
  have fee := phase_delta (completion known guess a first) (a+n)
  simp only [phase_last first hp, here] at fee
  unfold changes
  rw [total, Nat.add_assoc]
  exact congrArg (fun x => total (delta (completion known guess a first)) a n + x) fee

theorem ceiling_pin (known guess : Word) (a n : Nat) :
    ceilingCost known guess a n + pinLoss known guess a n = n := by
  unfold ceilingCost
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pinLoss]
    by_cases hk : known (a+n+1)
    · rw [if_pos hk]
      cases hp : lastPin known guess a n with
      | some q =>
        have ht := pinned_step True hp hk
        have hf := pinned_step False hp hk
        omega
      | none =>
        obtain ⟨full, opposite⟩ := before_pin hp
        rw [full, full] at ih
        have edgeSum :
            delta (completion known guess a True) (a+n) +
              delta (completion known guess a False) (a+n) = 1 := by
          by_cases left : completion known guess a False (a+n) <;>
            by_cases right : guess (a+n+1) <;>
            simp [delta, completion_known hk, opposite, left, right]
        rw [pinFee]
        unfold changes at full ⊢
        rw [total, total, full, full]
        omega
    rw [if_neg hk, free_step True hk, free_step False hk]
    omega

theorem ceiling_eq_sub_pin (known guess : Word) (a n : Nat) :
    ceilingCost known guess a n = n - pinLoss known guess a n := by
  have h := ceiling_pin known guess a n
  omega

end
end BCert.Window

#print axioms BCert.Window.ceiling_pin
#print axioms BCert.Window.ceiling_eq_sub_pin
