import BitScanRule

/-! Labels expose equality and complementarity, not just forced values.
    A fresh label is allowed only at a new uncombined column or at the cut. -/
namespace BCert.BitScan
open Second
open Classical
noncomputable section

structure Tag where
  root : ℕ
  flip : Bool
  deriving DecidableEq

def zero : Tag := ⟨0,false⟩
def atom (j : ℕ) : Tag := ⟨j+1,false⟩
def opp (x : Tag) : Tag := ⟨x.root,!x.flip⟩

def read (v : ℕ → Prop) (x : Tag) : Prop :=
  let a := x.root≠0 ∧ v (x.root-1)
  if x.flip then ¬a else a

theorem zeroOff (v : ℕ → Prop) : ¬read v zero := by simp [read,zero]

theorem atomEq (v : ℕ → Prop) (j : ℕ) : read v (atom j) ↔ v j := by simp [read,atom]

theorem oppEq (v : ℕ → Prop) (x : Tag) : read v (opp x) ↔ ¬read v x := by
  cases x with
  | mk r b => cases b <;> simp [read,opp]

theorem link {x y : Tag} (v : ℕ → Prop) (r : x.root=y.root) :
    (read v x ↔ read v y) ↔ x.flip=y.flip := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a=c at r
  subst c
  cases b <;> cases d <;> simp [read] <;> tauto

def merge (j : ℕ) (A : Prop) (x y : Tag) : Tag :=
  if ¬A then zero else
  if x.root=0 then (if x.flip then zero else opp y) else
  if y.root=0 then (if y.flip then zero else opp x) else
  if x.root=y.root then (if x.flip=y.flip then opp x else zero) else atom j

theorem mergeEq {v : ℕ → Prop} {j : ℕ} {A : Prop} {x y : Tag}
    (eq : v j ↔ A ∧ ¬read v x ∧ ¬read v y) :
    read v (merge j A x y) ↔ v j := by
  have z := zeroOff v
  unfold merge
  split
  · tauto
  split
  · rename_i h
    split
    · have hx : read v x := by simp [read,h];assumption
      tauto
    rename_i e
    have hx : ¬read v x := by simp [read,h];simpa using e
    rw [oppEq]
    tauto
  split
  · rename_i h
    split
    · have hy : read v y := by simp [read,h];assumption
      tauto
    rename_i e
    have hy : ¬read v y := by simp [read,h];simpa using e
    rw [oppEq]
    tauto
  split
  · rename_i same
    have q := link v same
    split
    · rw [oppEq]
      tauto
    tauto
  exact atomEq v j

#print axioms link
#print axioms mergeEq
end
end BCert.BitScan
