import ClassNormalize
import ClassRepair
import GameWindows
import OddGaps

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! All consecutive marks with odd separation, with a shared error
budget. Increasing the maximum gap length never changes the budget. -/
open Window Row12 Row12.Progression Row12.Warm

def fixedWord (L : Set Pos) (b m y : ℕ) :=
  if mark L m y then y%2=0 else Ends.atHeap L (b*m) (b*y)

def gaps (L : Set Pos) (m a n s : ℕ) :=
  ∑ j ∈ range s, (Box.gapSet (mark L m) a n j).card

variable {L : Set Pos} {b m a n : ℕ}

theorem gap_cost (L : Set Pos) (b : ℕ) (fit : a+n < m) (s : ℕ) :
    gaps L m a n s ≤ changes (Ends.atHeap L (b*m)) (b*a) (b*n) +
      2*number (error L b m) m := by
  have v : ∀ y, ¬error L b m y →
      (fixedWord L b m y ↔ Ends.atHeap L (b*m) (b*y)) := by
    intro y h
    unfold fixedWord
    split
    · rename_i k
      exact Iff.symm (byContradiction fun z => h ⟨k,z⟩)
    exact Iff.rfl
  apply Nat.le_trans _ (repair (f:=Ends.atHeap L (b*m)) (b:=b) v fit)
  rw [sameCount]
  exact Box.sumGaps (fun y _ _ h => by simp [fixedWord,h])

def pressure (L : Set Pos) (k b m E : ℕ) :=
  E*number (error L b m) m < m ∧
  ∀ a n, a+n < m → ∀ s,
    E*gaps L m a n s < E*changes (Ends.atHeap L k) (b*a) (b*n) + 2*m

theorem application {E k : ℕ} (row : k=b*m)
    (few : E*number (error L b m) m < m) : pressure L k b m E := by
  refine ⟨few,?_⟩
  intro a n fit s
  have y := Nat.mul_le_mul_left E (gap_cost L b fit s)
  rw [Nat.mul_add,mul_left_comm E 2] at y
  rw [row]
  omega

#print axioms gap_cost
#print axioms application
end
end BCert.Cylinder
