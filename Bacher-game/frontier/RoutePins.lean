import RouteStatus

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

/-! Positive and negative evidence from a chosen initial window. The
transport rule and its exclusions work for any subset of known ones. -/
variable {p : Field} {r t : Nat} {pin : Word}

def moveOne (p : Field) (r : Nat) (pin : Word) (z : Nat) :=
  pin z ∨ (2*r+1≤z ∧ ¬p.E (r-1) z ∧ ¬gate p r (z-1) ∧ pin (z-r-1))

def exclude (p : Field) (r : Nat) (pin : Word) (z : Nat) :=
  r+3≤z ∧ (¬possible p r z ∨ moveOne p r pin (z-1) ∨
    moveOne p r pin (z+1) ∨ moveOne p r pin (z-r))

theorem moved (l : Laws p) (hr : 3≤r) (v : ∀ z, pin z → p.E r z)
    (m : moveOne p r pin t) : p.E r t := by
  rcases m with a|⟨ht,b,g,u⟩
  · exact v _ a
  have e := v _ u
  refine (l.e (by omega) (by omega)).mpr ⟨b,?_,?_,?_⟩
  · intro a
    have z := ((l.e (by omega) (by omega)).mp a).2.2.1
    rw [show t-1-r=t-r-1 by omega] at z
    exact z e
  · exact fun a => ((l.e (by omega) (by omega)).mp a).2.1 e
  exact fun a => g (shows_gate l hr (by omega) a)

theorem excluded (l : Laws p) (hr : 3≤r) (v : ∀ z, pin z → p.E r z)
    (d : exclude p r pin t) : ¬p.E r t := by
  intro e
  have a := (l.e (by omega) (show r<t by have := d.1; omega)).mp e
  rcases d with ⟨ht,h|m|m|m⟩
  · exact h (may l hr ht e)
  · exact a.2.1 (moved l hr v m)
  · have u := ((l.e (by omega) (by omega)).mp (moved l hr v m)).2.1
    rw [Nat.add_sub_cancel] at u
    exact u e
  exact a.2.2.1 (moved l hr v m)

structure Evidence where
  yes : Word
  no : Word
  lit : Word
  dark : Word

structure Valid (p : Field) (r : Nat) (q : Evidence) : Prop where
  y : ∀ {t}, q.yes t → p.E r t
  n : ∀ {t}, q.no t → ¬p.E r t
  h : ∀ {t}, q.lit t → p.H r t
  d : ∀ {t}, q.dark t → ¬p.H r t

def initial (p : Field) (r : Nat) (w : Word) : Evidence :=
  let pin := fun t => w t ∧ p.E r t
  ⟨moveOne p r pin,fun t => (w t ∧ ¬p.E r t) ∨ exclude p r pin t,
    fun _ => False,fun t => r<t ∧ ¬gate p r t⟩

theorem begin_valid (l : Laws p) (hr : 3≤r) (w : Word) :
    Valid p r (initial p r w) := by
  let pin := fun t => w t ∧ p.E r t
  have b : ∀ t, pin t → p.E r t := fun _ a => a.2
  refine ⟨fun m => moved l hr b m,?_,fun e => False.elim e,?_⟩
  · intro t n
    exact Or.elim n And.right (excluded l hr b)
  intro t d e
  exact d.2 (shows_gate l hr d.1 e)

#print axioms moved
#print axioms excluded
#print axioms begin_valid
end Track
end
end BCert.RiseTransfer
