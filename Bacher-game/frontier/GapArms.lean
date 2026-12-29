import GapSweep

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! The ordinary four-pile recurrence on a rectangular range.
A demand between two absent supplies forces an actual mixed change. -/
def Recurs (f h : ArrayWord) :=
  ∀ r, 2 ≤ r → ∀ u, 2*r < u →
    (f r u ↔ ¬ f (r-1) u ∧ ¬ f r (u-1) ∧ ¬f r (u-r) ∧ ¬h r (u-1))

def mixed (h : ArrayWord) (r u : Nat) :=
  (¬ h r u ∧ h r (u+2)) ∨ (h r (u-1) ∧ ¬ h r (u+1))

variable {f h : ArrayWord} {r x y : Nat}

theorem adjacent (law : Recurs f h) (hr : 2 ≤ r) (hx : 2*r < x) :
    f r (x+1) → ¬f r x := by
  intro k
  exact ((law r hr (x+1) (by omega)).mp k).2.1

theorem on_left (law : Recurs f h) (hr : 3 ≤ r) (hy : 2*r < y)
    (ax : left (f r) (y+r+1)) :
    gap (f r) y ∨ gap (f (r-1)) (y+r) ∨ (¬h r (y+r) ∧ h r (y+r+2)) := by
  have on := (law r (by omega) _ (by omega)).mp ax.1
  rw [show y+r+1-r=y+1 by omega] at on
  by_cases a : f r (y+3)
  · exact .inl (gap_iff.mpr ⟨on.2.2.1,adjacent law (by omega) (by omega) a,.inr a⟩)
  by_cases b : f (r-1) (y+r+3)
  · exact .inr (.inl (gap_iff.mpr ⟨on.1,adjacent law (by omega) (by omega) b,.inr b⟩))
  refine .inr (.inr ⟨on.2.2.2,byContradiction fun bad => ?_⟩)
  apply ax.2.2
  apply (law r (by omega) _ (by omega)).mpr
  rw [show y+r+1+2-r=y+3 by omega]
  exact ⟨b,ax.2.1,a,bad⟩

theorem on_right (law : Recurs f h) (hr : 3 ≤ r) (hy : 2*r < y)
    (ax : right (f r) (y+r-1)) :
    gap (f r) y ∨ gap (f (r-1)) (y+r) ∨ (h r (y+r-1) ∧ ¬h r (y+r+1)) := by
  unfold right at ax
  rw [show y+r-1+3=y+r+2 by omega, show y+r-1+1=y+r by omega] at ax
  have on := (law r (by omega) _ (by omega)).mp ax.2.2.2
  rw [show y+r+2-r=y+2 by omega] at on
  by_cases a : f r y
  · have no : ¬f r (y+1) := fun e => adjacent law (by omega) hy e a
    exact .inl (gap_iff.mpr ⟨no,on.2.2.1,.inl a⟩)
  by_cases b : f (r-1) (y+r)
  · have no : ¬f (r-1) (y+r+1) := fun e => adjacent law (by omega) (by omega) e b
    exact .inr (.inl (gap_iff.mpr ⟨no,on.1,.inl b⟩))
  refine .inr (.inr ⟨byContradiction fun bad => ?_,on.2.2.2⟩)
  apply ax.2.1
  apply (law r (by omega) _ (by omega)).mpr
  rw [Nat.add_sub_cancel]
  exact ⟨b,ax.1,a,bad⟩

theorem parents (law : Recurs f h) (hr : 3 ≤ r) (hy : 2*r < y)
    (w : need (f r) r y) :
    gap (f r) y ∨ gap (f (r-1)) (y+r) ∨ mixed h r (y+r) := by
  rcases w with a|a
  · exact Or.imp_right (Or.imp_right Or.inr) (on_right law hr hy a)
  exact Or.imp_right (Or.imp_right Or.inl) (on_left law hr hy a)

#print axioms on_left
#print axioms on_right
#print axioms parents
end
end BCert.GapCut
