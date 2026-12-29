import RiseArc
import RiseGate

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! The preceding row fixes the destination of every edge, before we
know whether that edge exists. The two longer moves cannot be
interchanged freely. -/
def dest (p : Field) (r t : Nat) :=
  if front p r t then t+r-1 else if p.E (r-1) t then t+2 else t+r+1

def feasible (p : Field) (r t : Nat) :=
  t<2*r+4 ∨
    if front p r t then possible p r (t-3)
    else if p.E (r-1) t then two p r (t-r-1)
    else possible p r t

variable {p : Field} {r t x : Nat}

theorem direction (l : Laws p) (hr : 3 ≤ r) (ht : r<t) (v : arc p r t x) :
    dest p r t = x := by
  rcases v with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · have b := ((l.e (by omega) ht).mp a.2.2).1
    simp [dest,a.1,b]
  · simp [dest,a.1]
  simp [dest,a.1,a.2.1]

theorem active (l : Laws p) (hr : 3≤r) (h : arrives p r t) : feasible p r t := by
  by_cases a : t<2*r+4
  · exact .inl a
  right
  rcases h with u|u|u
  · have b := ((l.e (by omega) (by omega)).mp u.2.2).1
    rw [if_neg u.1,if_neg b]
    exact may l hr (by omega) u.2.2
  · rw [if_pos u.1]
    have c := u.2.1
    rw [show t-1-2=t-3 by omega] at c
    exact may l hr (by omega) c
  rw [if_neg u.1,if_pos u.2.1]
  have c := u.2.2.2
  unfold old at c
  rw [show t+2-r-1=t-r-1+2 by omega] at c
  exact double l hr (by omega) u.2.2.1 c

theorem after_long (l : Laws p) (hr : 3 ≤ r) (ht : r<t)
    (m : long p r t) (a : arrives p r (t+r-1)) :
    short p r (t+r-1) := by
  have b : ¬ p.E (r-1) (t+r-1) := by
    intro v
    have z := ((l.e (by omega) (by omega)).mp v).2.1
    rw [show t+r-1-1=t+r-2 by omega] at z
    exact z m.1
  have f : ¬ front p r (t+r-1) := by
    intro v
    have z := ((l.e (by omega) (by omega)).mp v).2.2.1
    rw [show t+r-1+r-2-(r-1)=t+r-2 by omega] at z
    exact z m.1
  rcases a with a|a|a
  · exact a
  · exact False.elim (f a.1)
  exact False.elim (b a.2.1)

/-- A carry cannot be followed by a long step. -/
theorem after_carry (l : Laws p) (hr : 3 ≤ r) (ht : r+2≤t)
    (m : carry p r t) : ¬ long p r (t+2) := by
  intro a
  have z := a.2.1
  rw [show t+2-1-2=t-1 by omega] at z
  have u := ((l.e (by omega) (by omega)).mp z).2.2.1
  rw [show t-1-r=t-r-1 by omega] at u
  exact u m.2.2.1

#print axioms direction
#print axioms active
#print axioms after_long
#print axioms after_carry
end
end BCert.RiseTransfer
