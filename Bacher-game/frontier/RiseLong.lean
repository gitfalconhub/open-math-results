import RiseShift

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! If no incoming position explains a change, a signed change is
forced. Keep the row conditions so a single cost cannot be billed twice. -/

def source (p : Field) (u d : Word) (r t : Nat) :=
  let b := p.E (r-1)
  (front p r t ∧ ¬b (t-3) ∧ u (t-2)) ∨
  (¬front p r t ∧ (
    (b t ∧ ¬b (t-2) ∧ ¬b (t-r-1) ∧ ¬b (t-r+1)) ∨
    (¬b t ∧ b (t-1) ∧ ¬b (t-3)) ∨
    (b (t-2) ∧ front p r (t-2)) ∨
    (¬b t ∧ ¬b (t-1) ∧ d (t-2)) ∨
    (¬b t ∧ ¬b (t-2) ∧ d (t-3))))

def sign (p : Field) (r : Nat) :=
  source p (rise (p.H r)) (fun x => fall (p.H r) (x+2)) r

variable {p : Field} {r t : Nat}

theorem long_step (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (m : long p r t) :
    leaves p r t ∨ sign p r t := by
  rcases m with ⟨top,a,b⟩
  rw [show t-1-2=t-3 by omega] at a
  have va := (l.e (by omega) (by omega)).mp a
  by_cases h : p.H r (t-2)
  · have no := va.2.2.2
    rw [show t-3-1=t-2-2 by omega] at no
    exact .inr (.inl ⟨top,va.1,no,h⟩)
  have u : old p r t := by
    apply byContradiction
    intro c
    apply b
    apply (l.e (by omega) (by omega)).mpr
    rw [show t-1-1=t-2 by omega,show t-1-r=t-r-1 by omega]
    have adj : ¬p.E r (t-2) := by
      intro v
      have z := ((l.e (by omega) (by omega)).mp v).2.1
      rw [show t-2-1=t-3 by omega] at z
      exact z a
    exact ⟨before l hr ht top,adj,c,h⟩
  have off := va.2.2.1
  rw [show t-3-r=t-2-r-1 by omega] at off
  exact .inl (shift_short hr ht u va.1 off)

theorem paired (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (top : ¬front p r t) (b : p.E (r-1) (t-2)) (u : old p r t) :
    leaves p r t ∨ sign p r t := by
  by_cases edge : front p r (t-2)
  · exact .inr (.inr ⟨top,.inr (.inr (.inl ⟨b,edge⟩))⟩)
  by_cases v : old p r (t-2)
  · exact .inl (shift_carry hr ht b edge u v)
  have a := ((l.e (by omega) (by omega)).mp b).2.1
  rw [show t-2-1=t-3 by omega] at a
  exact .inl (shift_short hr ht u a v)

theorem carry_step (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (m : carry p r t) :
    leaves p r t ∨ sign p r t := by
  rcases m with ⟨top,b,u,v⟩
  by_cases a : p.E (r-1) (t-2)
  · exact paired l hr ht top a u
  have x := ((l.e (by omega) (by omega)).mp u).1
  have y := ((l.e (by omega) (by omega)).mp v).1
  rw [show t+2-r-1=t-r+1 by omega] at y
  exact .inr (.inr ⟨top,.inl ⟨b,a,x,y⟩⟩)

#print axioms long_step
#print axioms carry_step
end
end BCert.RiseTransfer
