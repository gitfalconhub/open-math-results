import StrideLedger

/-!
A binary sequence read from row i-1. Disagreements between consecutive
values are always allowed. An agreed value imposes a local condition
on the preceding physical row. The selector need not be unique.
-/
namespace BCert.Second
open BCert.Window
open Classical
noncomputable section

def openH (p : Field) (i j : Nat) := (j/i)%2=1 ∧ ¬Z p (i-1) j

def Blocked (p : Field) (i j : Nat) :=
  p.E (i-1) (j+2) ∨ (signal p i (j+2) ∧ ¬openH p i j)

def Quiet (p : Field) (i j : Nat) :=
  ¬p.E (i-1) (j+2) ∧ ¬signal p i (j+2)

def Accept (p : Field) (i : Nat) (w : Word) (j : Nat) :=
  (¬w j → ¬w (j+2) → Quiet p i j) ∧
  (w j → w (j+2) → Blocked p i j)

def selector (p : Field) (i j : Nat) :=
  p.E (i-1) j ∨ (signal p i j ∧ ¬(openH p i (j-2) ∧ p.E (i-1) (j-2)))

variable {p : Field} {i j : Nat} {w : Word}

theorem selector_valid (d : DLaw p) (hi : 4≤i) (hj : 2*i≤j) :
    Accept p i (selector p i) j := by
  unfold Accept selector
  rw [Nat.add_sub_cancel]
  constructor
  · intro left right
    exact ⟨fun h => right (.inl h),
      fun g => right (.inr ⟨g,fun v => left (.inl v.2)⟩)⟩
  intro left right
  rcases right with h|⟨s,forbid⟩
  · exact .inl h
  refine .inr ⟨s,?_⟩
  intro mid
  rcases left with h | ⟨a,_⟩
  · exact forbid ⟨mid,h⟩
  have z := zTriple d (by omega : 3≤i-1) (by omega : 2*(i-1)+2≤j+1)
  rw [show j+1-2=j-1 by omega,Nat.add_sub_cancel] at z
  exact (z.resolve_left a.2).elim mid.2 s.2

theorem blocked_zero (l : Laws p) (hi : 2 ≤ i) (hj : i<j)
    (b : Blocked p i j) : ¬p.E i (j+2) := by
  intro y
  obtain ⟨north,west,_,off⟩ := (l.e hi (by omega)).mp y
  obtain ⟨sig,closedGate⟩ := b.resolve_left north
  have none : ¬p.H i j := by
    intro h
    obtain ⟨g,u,v,_⟩ := (l.h hi hj).mp h
    exact closedGate ⟨g,fun h => h.elim u v⟩
  exact off ((l.h hi (by omega)).mpr
    ⟨sig.1,fun h => sig.2 (.inl h),fun h => sig.2 (.inr h),none,west⟩)

theorem quiet_one (l : Laws p) (hi : 2 ≤ i) (hj : i<j)
    (q : Quiet p i j) (west : p.E i j) (past : ¬lag p i (j+2)) :
    p.E i (j+2) := by
  apply (l.e hi (by omega)).mpr
  refine ⟨q.1,?_,past,?_⟩
  · intro h
    exact ((l.e hi (by omega)).mp h).2.1 west
  intro h
  obtain ⟨g,u,v,_⟩ := (l.h hi (by omega)).mp h
  exact q.2 ⟨g,fun h => h.elim u v⟩

theorem selector_direction (l : Laws p) (hi : 2≤i) (hj : i<j) (h : Accept p i w j)
    (chg : ¬(p.E i j ↔ p.E i (j+2))) (x : lag p i j ↔ lag p i (j+2))
    (s : w j ↔ w (j+2)) : ¬lag p i j ∧ (w j ↔ p.E i j) := by
  have forbid (m : Nat) (hm : i<m) (y : p.E i m) : ¬lag p i m :=
    ((l.e hi hm).mp y).2.2.1
  have off : ¬lag p i j := fun v => chg (iff_of_false
    (fun y => forbid _ hj y v) (fun y => forbid _ (by omega) y (x.mp v)))
  refine ⟨off,?_,?_⟩
  · intro first
    have n := blocked_zero l hi hj (h.2 first (s.mp first))
    exact Classical.byContradiction fun b => chg (iff_of_false b n)
  intro y
  apply Classical.byContradiction
  intro b
  exact chg (iff_of_true y (quiet_one l hi hj (h.1 b (fun v => b (s.mpr v)))
    y (fun v => off (x.mpr v))))

def tag (p : Field) (i : Nat) (w : Word) (j : Nat) :=
  phase (p.E i j) (lag p i j) (w j)

theorem selector_step (l : Laws p) (hi : 2≤i) (hj : i<j) (h : Accept p i w j) :
    jump (p.E i) j + tag p i w j ≤
      jump (lag p i) j + jump w j + tag p i w (j+2) := by
  have v := binary (selector_direction l hi hj h)
  unfold jump tag
  omega

#print axioms selector_valid
#print axioms blocked_zero
#print axioms quiet_one
#print axioms selector_direction
#print axioms selector_step
end
end BCert.Second
