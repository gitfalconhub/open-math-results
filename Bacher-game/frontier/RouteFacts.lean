import RoutePins

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

/-! Propagate partial information for a bounded number of steps.
Unknown bits have neither positive nor negative evidence. -/

def expand (p : Field) (r : Nat) (q : Evidence) : Evidence where
  yes t := q.yes t ∨ (r<t ∧ ¬p.E (r-1) t ∧ q.no (t-1) ∧ q.no (t-r) ∧ q.dark (t-1))
  no t := q.no t ∨ (r<t ∧ (p.E (r-1) t ∨ q.yes (t-1) ∨ q.yes (t-r) ∨ q.lit (t-1)))
  lit t := q.lit t ∨ (r<t ∧ gate p r t ∧ q.dark (t-1) ∧ q.no t)
  dark t := q.dark t ∨ (r<t ∧ (¬gate p r t ∨ q.lit (t-1) ∨ q.yes t))

def rounds (p : Field) (r : Nat) (w : Word) : Nat → Evidence
  | 0 => initial p r w
  | d+1 => expand p r (rounds p r w d)

variable {p : Field} {r : Nat}

theorem expand_valid (l : Laws p) (hr : 3≤r) {q : Evidence} (v : Valid p r q) :
    Valid p r (expand p r q) := by
  constructor
  · rintro t (y|⟨ht,b,a,c,d⟩)
    · exact v.y y
    exact (l.e (by omega) ht).mpr ⟨b,v.n a,v.n c,v.d d⟩
  · rintro t (n|⟨ht,g⟩)
    · exact v.n n
    intro e
    obtain ⟨b,a,c,d⟩ := (l.e (by omega) ht).mp e
    rcases g with z|z|z|z
    · exact b z
    · exact a (v.y z)
    · exact c (v.y z)
    exact d (v.h z)
  · rintro t (h|⟨ht,g,d,n⟩)
    · exact v.h h
    exact (l.h (by omega) ht).mpr ⟨g.1,g.2.1,g.2.2,v.d d,v.n n⟩
  rintro t (d|⟨ht,g⟩)
  · exact v.d d
  intro h
  have u := (l.h (by omega) ht).mp h
  rcases g with z|z|z
  · exact z (shows_gate l hr ht h)
  · exact u.2.2.2.1 (v.h z)
  exact u.2.2.2.2 (v.y z)

theorem valid (l : Laws p) (hr : 3≤r) (w : Word) (d : Nat) :
    Valid p r (rounds p r w d) := by
  induction d with
  | zero => exact begin_valid l hr w
  | succ d ih => exact expand_valid l hr ih

#print axioms expand_valid
#print axioms valid
end Track
end
end BCert.RiseTransfer
