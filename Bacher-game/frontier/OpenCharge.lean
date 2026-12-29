import OpenRelay

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! Assign each non-residual gap to a distinct mixed change.
A move to the left requires a rise and a move to the right a fall. -/
def back (p : Field) (r x : Nat) :=
  left (p.E r) x ∧ p.H r (x+1)

def forth (p : Field) (r x : Nat) :=
  right (p.E r) x ∧ p.H r (x+1)

def pulses (v : Word) (x : Nat) := bit (strike v x)
def count (v : Word) (x : Nat) := bit (gap v x)

variable {p : Field} {r x : Nat}

theorem back_rise (l : Laws p) (hr : 2 ≤ r) (hx : r < x)
    (a : back p r x) :
    ¬ p.H r (x-1) ∧ p.H r (x-1+2) := by
  rw [show x-1+2=x+1 by omega]
  exact ⟨((l.e hr hx).mp a.1.1).2.2.2,a.2⟩

theorem forth_fall (l : Laws p) (hr : 2 ≤ r) (hx : r < x)
    (a : forth p r x) :
    p.H r (x+1) ∧ ¬ p.H r (x+1+2) :=
  ⟨a.2,fun v => ((l.h hr (by omega)).mp v).2.2.2.2 a.1.2.2.2⟩

theorem pay (l : Laws p) (hr : 2 ≤ r) (hx : 2*r < x)
    (a : gap (p.E r) x) (quiet : ¬still p r x)
    (u : ¬back p r x) (v : ¬forth p r x) :
    strike (p.H r) x := by
  intro eq
  apply quiet
  have no : ¬p.H r (x+1) := fun h =>
    a.elim (fun z => u ⟨z,h⟩) (fun z => v ⟨z,h⟩)
  refine ⟨a,?_,no,?_⟩
  · intro h
    rcases a with a|a
    · exact ((l.h hr (by omega)).mp h).2.2.2.2 a.1
    exact ((l.e hr (by omega)).mp a.2.2.2).2.2.2 (eq.mp h)
  intro h
  rcases a with a|a
  · exact ((l.h hr (by omega)).mp (eq.mpr h)).2.2.2.2 a.1
  exact ((l.e hr (by omega)).mp a.2.2.2).2.2.2 h

theorem together (l : Laws p) (hr : 2 ≤ r) (hx : 2*r < x) :
    bit (back p r (x+1)) + bit (forth p r (x-1)) ≤ pulses (p.H r) x := by
  by_cases h : back p r (x+1)
  · have k := back_rise l hr (by omega) h
    rw [Nat.add_sub_cancel] at k
    have no : ¬forth p r (x-1) := by
      intro z
      have c := z.2
      rw [Nat.sub_add_cancel (by omega)] at c
      exact k.1 c
    have q : strike (p.H r) x := fun v => k.1 (v.mpr k.2)
    simp [pulses,bit,q,h,no]
  by_cases u : forth p r (x-1)
  · have k := forth_fall l hr (by omega) u
    rw [Nat.sub_add_cancel (by omega)] at k
    have q : strike (p.H r) x := fun v => k.2 (v.mp k.1)
    simp [pulses,bit,q,h,u]
  simp [bit,h,u]

theorem charge (l : Laws p) (hr : 2 ≤ r) (hx : 2*r < x) :
    count (p.E r) x + bit (back p r (x+1)) + bit (forth p r (x-1)) ≤
      bit (still p r x) + pulses (p.H r) x + bit (back p r x) + bit (forth p r x) := by
  by_cases h : gap (p.E r) x
  · have z := gap_iff.mp h
    have a : ¬back p r (x+1) := fun u => z.1 u.1.1
    have b : ¬forth p r (x-1) := by
      intro u
      have c := u.1.2.2.2
      rw [show x-1+3=x+2 by omega] at c
      exact z.2.1 c
    have w : still p r x ∨ strike (p.H r) x ∨ back p r x ∨ forth p r x := by
      by_cases u : still p r x
      · exact .inl u
      by_cases v : back p r x
      · exact .inr (.inr (.inl v))
      by_cases t : forth p r x
      · exact .inr (.inr (.inr t))
      exact .inr (.inl (pay l hr hx h u v t))
    simp only [count,pulses,bit,if_pos h,if_neg a,if_neg b]
    rcases w with e|e|e|e <;> rw [if_pos e] <;> omega
  have d := together l hr hx
  rw [count,bit,if_neg h]
  omega

#print axioms pay
#print axioms together
#print axioms charge
end
end BCert.OpenGaps
