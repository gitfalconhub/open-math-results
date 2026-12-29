import OpenPhase

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! Two residual gaps require a change between them on one
of the two preceding mixed rows. No condition is imposed between
the two gaps on the current mixed row. -/
def strike (f : Word) (x : Nat) := ¬(f x ↔ f (x+2))

def above (p : Field) (r x : Nat) :=
  strike (p.H (r-1)) x ∨ (p.H (r-1) (x+1) ∧ strike (p.H (r-2)) x)

def calm (p : Field) (r x y : Nat) :=
  ∀ z, x ≤ z → z < y →
    (p.H (r-1) z ↔ p.H (r-1) (z+2)) ∧
    (p.H (r-1) (z+1) → (p.H (r-2) z ↔ p.H (r-2) (z+2)))

variable {p : Field} {r x y : Nat}

theorem relay (l : Laws p) (hr : 4 ≤ r) (hx : 2*r < x)
    (a : aligned p r x) (s : gap (p.E r) x) (flat : calm p r x y)
    (n : Nat) (lo : x+2*n < y) :
    aligned p r (x+2*n) ∧ p.E r (x+2*n+3) := by
  induction n with
  | zero =>
    exact ⟨a,(toggle l hr hx a).mpr (gap_iff.mp s).2.1⟩
  | succ n ih =>
    obtain ⟨old,one⟩ := ih (by omega)
    have next : aligned p r (x+2*(n+1)) := by
      rw [show x+2*(n+1)=x+2*n+2 by omega]
      exact ⟨old.2.1,(flat _ (by omega) (by omega : x+2*n+2 < y)).1.mp old.2.1,
        ((flat _ (by omega) (by omega : x+2*n+1 < y)).2 old.2.1).mp old.2.2⟩
    rw [show x+2*n+3=x+2*(n+1)+1 by omega] at one
    exact ⟨next,advance l hr (by omega) next one⟩

theorem obstruction (l : Laws p) (hr : 4 ≤ r) (hx : 2*r<x)
    (a : aligned p r x) (s : gap (p.E r) x) (flat : calm p r x y)
    (lt : x < y) : ¬gap (p.E r) y := by
  intro mark
  have no := gap_iff.mp mark
  let n := (y-x-1)/2
  obtain ⟨_,yes⟩ := relay l hr hx a s flat n (by unfold n; omega)
  rcases (show x+2*n+3=y+1 ∨ x+2*n+3=y+2 by unfold n; omega) with h|h
  · rw [h] at yes
    exact no.1 yes
  rw [h] at yes
  exact no.2.1 yes

theorem between (l : Laws p) (d : DLaw p) (hr : 5 ≤ r) (hx : 2*r < x)
    (g : openAt r x) (s : still p r x) (lt : x < y)
    (f : openAt r y) (t : still p r y) :
    ∃ z, x ≤ z ∧ z < y ∧ above p r z := by
  by_cases close : y=x+1
  · subst y
    exact False.elim (neighboring l d (by omega) hx g s f t)
  apply byContradiction
  intro h
  have flat : calm p r x y := by
    intro z low up
    have miss : ¬above p r z := fun v => h ⟨z,low,up,v⟩
    exact ⟨byContradiction fun v => miss (.inl v),fun a => byContradiction fun v => miss (.inr ⟨a,v⟩)⟩
  have a := flat x (by omega) lt
  have b := flat (x+1) (by omega) (by omega)
  have pair := orient l d hr hx g s a.1 b.1 a.2
  exact obstruction l (by omega) hx pair s.1 flat lt t.1

#print axioms relay
#print axioms obstruction
#print axioms between
end
end BCert.OpenGaps
