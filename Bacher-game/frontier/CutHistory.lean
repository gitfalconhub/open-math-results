import CutRanks
import Completion
import BandSignals

/-!
No rule for the current row is needed before b. Only the preceding
E and Z values at and after b enter the assumptions on an output.
-/
namespace BCert.Second.Filter
open BCert.Window
open Classical
noncomputable section

def clock (p : Field) (i j : Nat) : Ranks :=
  if _h : i < j ∧ 0 < i then
    update (p.E (i-1) j) (openH p i j) j
      (clock p i (j-1)) (clock p i (j-i))
  else unknown
termination_by j
decreasing_by all_goals omega

structure Suffix (p : Field) (i b : Nat) (e h : Word) : Prop where
  even : ∀ j, i < j → b ≤ j →
    (e j ↔ ¬p.E (i-1) j ∧ ¬e (j-1) ∧ ¬e (j-i) ∧ ¬h (j-1))
  mixed : ∀ j, i < j → b ≤ j →
    (h j ↔ openH p i j ∧ ¬h (j-1) ∧ ¬e j)

variable {p : Field} {i b j t : Nat} {e h : Word}

theorem ordinary (l : Laws p) (hi : 2≤i) (b : Nat) :
    Suffix p i b (p.E i) (p.H i) := by
  refine ⟨fun _ hj _ => l.e hi hj,?_⟩
  intro j hj _
  rw [l.h hi hj]
  constructor
  · rintro ⟨g,d,u,v,y⟩
    exact ⟨⟨g,fun z => z.elim d u⟩,v,y⟩
  rintro ⟨⟨g,n⟩,v,y⟩
  exact ⟨g,fun z => n (.inl z),fun z => n (.inr z),v,y⟩

theorem valid_clock (hb : 1≤b) (run : Suffix p i b e h) (j : Nat) :
    Valid b (clock p i j) (e j) (h j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [clock]
    split
    · rename_i a
      exact valid_update hb (ih (j-1) (by omega)) (ih (j-i) (by omega))
        (run.even j a.1) (run.mixed j a.1)
    exact past b hb _ _

/-- Even different earlier histories must agree at any resolved column. -/
theorem synchronizes (hb : 1≤b) (run : Suffix p i b e h)
    {f g : Word} (alt : Suffix p i b f g)
    (known : b ≤ resolved (clock p i j)) : e j ↔ f j :=
  (result (valid_clock hb run j) known).trans (result (valid_clock hb alt j) known).symm

def known (p : Field) (i b t : Nat) : Word :=
  fun r => b ≤ resolved (clock p i (atX i t r))

def guess (p : Field) (i b t : Nat) : Word :=
  fun r => b ≤ yesE (clock p i (atX i t r))

def maximum (p : Field) (i b t a n : Nat) :=
  ceilingCost (known p i b t) (guess p i b t) a n

theorem prediction (hb : 1≤b) (run : Suffix p i b e h)
    (a n t : Nat) :
    changes (fun r => e (atX i t r)) a n ≤ maximum p i b t a n :=
  ceiling_ge (fun _ _ _ yes => result (valid_clock hb run _) yes)

theorem real_bound (l : Laws p) (hi : 2≤i) (hb : 1≤b) (a n t : Nat) :
    changes (band p i t) a n ≤ maximum p i b t a n :=
  prediction hb (ordinary l hi b) a n t

/-- This maximum is sharp for the individual predictions. Attainment
of the maximum by another legal history is not required. -/
theorem exact_cost (p : Field) (i b t a n : Nat) :
    ∃ y : Word, (∀ r, a ≤ r → r ≤ a+n → known p i b t r → (y r ↔ guess p i b t r)) ∧
      changes y a n = maximum p i b t a n :=
  ceiling_attained _ _ _ _

#print axioms ordinary
#print axioms valid_clock
#print axioms synchronizes
#print axioms prediction
#print axioms real_bound
#print axioms exact_cost
end
end BCert.Second.Filter
