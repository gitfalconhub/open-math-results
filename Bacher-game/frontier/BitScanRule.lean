import StitchGame

/-! Remove the mixed variable in the recurrence above the initial triangle. -/
namespace BCert.BitScan
open Second Stitch
variable {p : Field} {i j : ℕ}

def gate (p : Field) (i j : ℕ) := (j/i)%2=1 ∧ ¬Stitch.Z p i j

def ready (p : Field) (i j : ℕ) :=
  ¬p.E (i-1) j ∧ (gate p i (j-1) → gate p i (j-2))

open Classical in
noncomputable def west (p : Field) (i j : ℕ) :=
  if gate p i (j-1) then j-2 else j-1

theorem gateLaw (l : Laws p) (hi : 2≤ i) (lo : i<j) :
    p.H i j ↔ gate p i j ∧ ¬p.H i (j-1) ∧ ¬p.E i j := by
  rw [l.h hi lo,gate,Stitch.Z]
  tauto

theorem emptyGate (l : Laws p) (hi : 2≤ i) (lo : i<j)
    (g : gate p i j) :
    (¬p.E i j ∧ ¬p.H i j) ↔ p.H i (j-1) := by
  have step := (l.e hi lo).mp
  rw [gateLaw l hi lo]
  tauto

theorem skip (l : Laws p) (d : DLaws p) (hi : 4≤ i) (lo : 2*i+3≤ j)
    (g : gate p i (j-1)) :
    (¬p.E i (j-1) ∧ ¬p.H i (j-1)) ↔ gate p i (j-2) ∧ ¬p.E i (j-2) := by
  rw [emptyGate l (by omega) (by omega) g,show j-1-1=j-2 by omega,
    gateLaw l (by omega) (by omega),show j-2-1=j-3 by omega]
  by_cases second : gate p i (j-2)
  · have silent : ¬p.H i (j-3) := by
      intro m
      have third := ((gateLaw l (by omega) (by omega)).mp m).1
      have w := triple d hi (by omega : 2*i+2≤ j-1)
      rw [show j-1-2=j-3 by omega,show j-1-1=j-2 by omega] at w
      exact g.2 (w third.2 second.2)
    tauto
  tauto

theorem scalar (l : Laws p) (d : DLaws p) (hi : 4≤ i) (lo : 2*i+3≤ j) :
    p.E i j ↔ ready p i j ∧ ¬p.E i (j-i) ∧ ¬p.E i (west p i j) := by
  have e := l.e (by omega : 2≤ i) (by omega : i<j)
  unfold ready west
  by_cases g : gate p i (j-1)
  · rw [if_pos g]
    have h := skip l d hi lo g
    tauto
  rw [if_neg g]
  have off : ¬p.H i (j-1) := fun h => g ((gateLaw l (by omega) (by omega)).mp h).1
  tauto

theorem game {L : Set Pos} (law : IsPSet L) (hi : 4≤ i) (lo : 2*i+3≤ j) :
    Row12.E L i j ↔ ready (Row12.Warm.field L) i j ∧
      ¬ Row12.E L i (j-i) ∧ ¬ Row12.E L i (west (Row12.Warm.field L) i j) :=
  scalar (Row12.Warm.secondLaws law) (Stitch.dLaws law) hi lo

#print axioms gateLaw
#print axioms emptyGate
#print axioms skip
#print axioms scalar
#print axioms game
end BCert.BitScan
