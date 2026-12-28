import GuardMove

/-!
A positive site one ordinary stride to the left controls the
ordinary recursion up to the north and lag blockers. A second
positive site at double the lag removes that last blocker.
-/
namespace BCert.Second.Trace

variable {p : Field} {i j m r t a b : Nat}

theorem left_rule (l : Laws p) (hm : 2≤m) (hj : m+2<j) (left : p.E m (j-2)) :
    p.E m j ↔ ¬shock p m j ∧ ¬p.E m (j-m) := by
  have west : ¬p.E m (j-1) := fun z => ((l.e hm (by omega)).mp z).2.1 left
  have freeH : ¬p.H m (j-1-1) := fun z => ((l.h hm (by omega)).mp z).2.2.2.2 left
  constructor
  · intro x
    obtain ⟨north,_,old,h⟩ := (l.e hm (by omega)).mp x
    exact ⟨fun z => h ((gate l hm (by omega)).mpr
      ⟨z.resolve_left north,freeH,west⟩),old⟩
  · rintro ⟨safe,old⟩
    exact (l.e hm (by omega)).mpr ⟨fun v => safe (.inl v),west,old,
      fun v => safe (.inr ((gate l hm (by omega)).mp v).1)⟩

theorem two_back (l : Laws p) (hm : 2≤m) (hj : 2*m<j)
    (left : p.E m (j-2)) (old : p.E m (j-2*m)) :
    p.E m j ↔ ¬shock p m j := by
  rw [left_rule l hm (by omega) left]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro x
  have off := ((l.e hm (by omega)).mp x).2.2.1
  rw [show j-m-m=j-2*m by omega] at off
  exact off old

/-- A hole to the right of a true site has three unlit supports
when it is not accounted for by an input in the preceding row. -/
theorem empty_sides (l : Laws p) (hm : 2≤m) (hj : 2*m+2≤j)
    (left : p.E m (j-2)) (off : ¬p.E m j) (calm : ¬shock p m j) :
    p.E m (j-m) ∧ ¬p.E m (j-m-1) ∧ ¬p.E m (j-m+1) ∧ ¬p.E m (j-2*m) := by
  have x : p.E m (j-m) := Classical.byContradiction fun z =>
    off ((left_rule l hm (by omega) left).mpr ⟨calm,z⟩)
  have up := (l.e hm (by omega)).mp x
  have far := up.2.2.1
  rw [show j-m-m=j-2*m by omega] at far
  exact ⟨x,up.2.1,fun y => ((l.e hm (by omega)).mp y).2.1 x,far⟩

theorem diagonal (l : Laws p) (hi : 4≤i) (ht : 2≤t) (hr : 1≤r)
    (left : lit p i t (r-1)) (past : lit p i (t-2) (r+1)) :
    lit p i t r ↔ ¬shock p (i-1) (atX i t r-1) := by
  have high := high (i:=i) ht hr
  unfold lit at *
  rw [show atX i t (r-1)-1=atX i t r-1-2 by unfold atX;omega] at left
  rw [show atX i (t-2) (r+1)-1=atX i t r-1-2*(i-1) by
    unfold atX
    rw [Nat.mul_sub,Nat.mul_comm i 2]
    have u := Nat.mul_le_mul_left i ht
    omega] at past
  exact two_back l (by omega) (by omega) left past

/-- Move an entire interval in a single step. Only its new left
endpoint is needed in the current row. -/
theorem row_move (l : Laws p) (hi : 4≤i) (ht : 2≤t)
    (anchor : lit p i t a)
    (input : ∀ r, a<r → r≤b → lit p i (t-2) (r+1))
    (calm : ∀ r, a<r → r≤b → ¬shock p (i-1) (atX i t r-1)) :
    ∀ r, a≤r → r≤b → lit p i t r := by
  intro r h
  induction h with
  | refl => exact fun _ => anchor
  | @step r lo ih =>
    intro le
    exact (diagonal l hi ht (by omega : 1≤r+1) (ih (by omega))
      (input _ (Nat.lt_succ_of_le lo) le)).mpr (calm _ (Nat.lt_succ_of_le lo) le)

#print axioms left_rule
#print axioms two_back
#print axioms empty_sides
#print axioms diagonal
#print axioms row_move
end BCert.Second.Trace
