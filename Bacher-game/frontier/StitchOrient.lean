import StitchSigns
import StitchCost
namespace BCert.Stitch
open Second Window RiseTransfer
variable {p : Field} {i a n t m : Nat}

def up (p : Field) (i a t m : Nat) (j : Nat) :=
  ∃ f, Reading p i (a+j) 1 t m f ∧ ¬f (a+j) ∧ f (a+j+1)

def down (p : Field) (i a t m : Nat) (j : Nat) :=
  ∃ f, Reading p i (a+j) 1 t m f ∧ f (a+j) ∧ ¬f (a+j+1)

theorem offset (f : Word) (a n : Nat) :
    changes f a n = changes (fun j => f (a+j)) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold changes at ih ⊢
    rw [total,total,ih,Nat.zero_add]
    rfl

/-- Only inspect which directions are possible. Ignore the cost of
    compatibility between unchanged letters. -/
theorem orientation (l : Laws p) (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (hn : 2*(a+n)<i) (t m : Nat) :
    changes (readout p i (t+m+1)) a n +
      total (missed (up p i a t m) (down p i a t m)) 0 n ≤
      total (active (up p i a t m) (down p i a t m)) 0 n := by
  rw [←signFormula,offset (readout p i (t+m+1)) a n]
  apply Nat.add_le_add_right
  apply largest
  intro j hj
  have r := covered l d hi (by omega : 1≤a+j) (by omega : 2*(a+j+1)<i) t m
  constructor <;> intro x y
  · refine ⟨_,r,x,?_⟩
    rwa [Nat.add_assoc]
  · refine ⟨_,r,x,?_⟩
    rwa [Nat.add_assoc]

#print axioms offset
#print axioms orientation
end BCert.Stitch
