import RiseShort

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Two kinds of actual changes can pay, one in the preceding
ordinary row and one in the present mixed row. A given signed change
has at most one possible recipient. -/
def birth (p : Field) (r t : Nat) := arrives p r t ∧ ¬ leaves p r t

def upper (p : Field) (r t z : Nat) :=
  (rise (p.E (r-1)) z ∧
    ((z=t ∧ old p r (t+2)) ∨ (z=t-1 ∧ p.E r t))) ∨
  (fall (p.E (r-1)) z ∧ z=t+r-2)

def mixed (p : Field) (r t z : Nat) :=
  (rise (p.H r) z ∧ z=t-2) ∨
  (fall (p.H r) z ∧ (z=t ∨ z=t-1) ∧ p.E r t)

variable {p : Field} {r t v z : Nat}

theorem pay (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (w : birth p r t) :
    (∃ i, upper p r t i) ∨ (∃ i, mixed p r t i) := by
  have s := (step l hr ht w.1).resolve_left w.2
  have a : ¬front p r t → ¬p.E (r-1) t → p.E r t := by
    intro f b
    rcases w.1 with v|v|v
    · exact v.2.2
    · exact False.elim (f v.1)
    exact False.elim (b v.2.1)
  have b : ¬front p r t → p.E (r-1) t → old p r (t+2) := by
    intro f j
    rcases w.1 with v|v|v
    · exact False.elim (((l.e (by omega) (by omega)).mp v.2.2).1 j)
    · exact False.elim (f v.1)
    exact v.2.2.2
  rcases s with ⟨_,_,h⟩|⟨f,⟨g,q,_⟩|⟨g,j,k⟩|⟨_,j⟩|⟨g,_,h⟩|⟨g,_,h⟩⟩
  · exact .inr ⟨_,.inl ⟨h,rfl⟩⟩
  · exact .inl ⟨t,.inl ⟨⟨q,g⟩,.inl ⟨rfl,b f g⟩⟩⟩
  · refine .inl ⟨t-1,.inl ⟨?_,.inr ⟨rfl,a f g⟩⟩⟩
    rw [rise,show t-1-2=t-3 by omega]
    exact ⟨k,j⟩
  · refine .inl ⟨t+r-2,.inr ⟨?_,rfl⟩⟩
    rw [fall,show t+r-2-2=t-2+r-2 by omega]
    exact ⟨j,f⟩
  · rw [show t-2+2=t by omega] at h
    exact .inr ⟨_,.inr ⟨h,.inl rfl,a f g⟩⟩
  rw [show t-3+2=t-1 by omega] at h
  exact .inr ⟨_,.inr ⟨h,.inr rfl,a f g⟩⟩

theorem upper_unique (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (hv : 2*r+4 ≤ v) (a : upper p r t z) (b : upper p r v z) : t=v := by
  rcases a with ⟨⟨_,k⟩,⟨e,g⟩|⟨e,g⟩⟩|⟨⟨_,k⟩,e⟩ <;>
    rcases b with ⟨⟨_,j⟩,⟨d,h⟩|⟨d,h⟩⟩|⟨⟨_,j⟩,d⟩ <;> try omega
  · have no := ((l.e (by omega) (by omega)).mp h).2.2.1
    rw [show v-r=t+2-r-1 by omega] at no
    exact False.elim (no g)
  · exact False.elim (j k)
  · have no := ((l.e (by omega) (by omega)).mp g).2.2.1
    rw [show t-r=v+2-r-1 by omega] at no
    exact False.elim (no h)
  · exact False.elim (j k)
  · exact False.elim (k j)
  exact False.elim (k j)

theorem mixed_unique (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (hv : 2*r+4 ≤ v) (a : mixed p r t z) (b : mixed p r v z) : t=v := by
  rcases a with ⟨⟨_,k⟩,e⟩|⟨⟨_,k⟩,e|e,g⟩ <;>
    rcases b with ⟨⟨_,j⟩,d⟩|⟨⟨_,j⟩,d|d,h⟩ <;> try omega
  · exact False.elim (j k)
  · exact False.elim (j k)
  · exact False.elim (k j)
  · have no := ((l.e (by omega) (by omega)).mp h).2.1
    rw [show v-1=t by omega] at no
    exact False.elim (no g)
  · exact False.elim (k j)
  have no := ((l.e (by omega) (by omega)).mp g).2.1
  rw [show t-1=v by omega] at no
  exact False.elim (no h)

#print axioms pay
#print axioms upper_unique
#print axioms mixed_unique
end
end BCert.RiseTransfer
