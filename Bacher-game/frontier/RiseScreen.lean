import RiseGate

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! The two possible mixed falls require different patterns above
the row. A fall starting three columns back also closes a later gate. -/
variable {p : Field} {r t : Nat}

theorem needs (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (a : short p r t) (g : ¬p.E (r-1) (t-1))
    (h : ¬p.H r (t-2)) : old p r t := by
  apply byContradiction
  intro c
  apply ((l.e (by omega) (by omega)).mp a.2.2).2.1
  apply (l.e (by omega) (by omega)).mpr
  rw [show t-1-1=t-2 by omega,show t-1-r=t-r-1 by omega]
  exact ⟨g,a.2.1,c,h⟩

theorem first_fall (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (a : short p r t) (g : ¬p.E (r-1) (t-1))
    (h : p.H r (t-2)) : test p r t := by
  refine .inr ⟨a.1,.inr ⟨may l hr (by omega) a.2.2,
    .inr (.inr (.inl ⟨g,shows_gate l hr (by omega) h,?_⟩))⟩⟩
  have h0 := ((l.h (by omega) (by omega)).mp h).2.2.2.1
  by_cases u : p.E (r-1) (t-2)
  · exact .inl u
  by_cases w : p.E r (t-2-1)
  · rw [show t-2-1=t-3 by omega] at w
    exact .inr (.inl (may l hr (by omega) w))
  have v : p.E r (t-2-r) :=
    byContradiction fun z => a.2.1 ((l.e (by omega) (by omega)).mpr ⟨u,w,z,h0⟩)
  rw [show t-2-r=t-r-2 by omega] at v
  exact .inr (.inr (may l hr (by omega) v))

theorem second_fall (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (a : short p r t) (g : ¬p.E (r-1) (t-2))
    (h : p.H r (t-3)) : test p r t := by
  have p0 := (l.e (by omega) (by omega)).mp a.2.2
  have m : ¬p.H r (t-2) := by
    intro z
    have m := ((l.h (by omega) (by omega)).mp z).2.2.2.1
    rw [show t-2-1=t-3 by omega] at m
    exact m h
  have off : ¬gate p r (t-1) := by
    apply no_gate l hr (by omega) p0.2.2.2 p0.2.1
    rw [show t-1-1=t-2 by omega]
    exact m
  refine .inr ⟨a.1,.inr ⟨may l hr (by omega) a.2.2,
    .inr (.inr (.inr ⟨g,shows_gate l hr (by omega) h,off,?_⟩))⟩⟩
  by_cases b : p.E (r-1) (t-1)
  · exact .inl b
  exact .inr (may l hr (by omega) (needs l hr ht a b m))

theorem advanced (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (a : short p r t) (z : ¬leaves p r t)
    (b : p.E (r-1) (t-2)) (g : front p r (t-2)) : test p r t := by
  have no : ¬p.E (r-1) (t-1) := by
    intro v
    have m := ((l.e (by omega) (by omega)).mp v).2.1
    rw [show t-1-1=t-2 by omega] at m
    exact m b
  by_cases h : p.H r (t-2)
  · exact first_fall l hr ht a no h
  have u := needs l hr ht a no h
  have v := ((l.e (by omega) (by omega)).mp b).2.1
  rw [show t-2-1=t-3 by omega] at v
  have d : old p r (t-2) :=
    byContradiction fun q => z (shift_short hr (by omega) u v q)
  unfold old at d u
  rw [show t-2-r-1=t-r-3 by omega] at d
  rw [show t-r-1=t-r-3+2 by omega] at u
  exact .inr ⟨a.1,.inr ⟨may l hr (by omega) a.2.2,
    .inr (.inl ⟨b,g,double l hr (by omega) d u⟩)⟩⟩

theorem early_short (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (a : short p r t) (z : ¬leaves p r t) : test p r t := by
  have s := (short_step l hr (by omega) a).resolve_left z
  rcases s with ⟨f,_⟩|⟨_,⟨b,_⟩|⟨_,b,v⟩|⟨b,g⟩|⟨_,b,h⟩|⟨_,b,h⟩⟩
  · exact False.elim (a.1 f)
  · exact False.elim (((l.e (by omega) (by omega)).mp a.2.2).1 b)
  · exact .inr ⟨a.1,.inr ⟨may l hr (by omega) a.2.2,.inl ⟨b,v⟩⟩⟩
  · exact advanced l hr ht a z b g
  · rw [fall,Nat.add_sub_cancel] at h
    exact first_fall l hr ht a b h.1
  rw [fall,Nat.add_sub_cancel] at h
  exact second_fall l hr ht a b h.1

theorem screen (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (h : birth p r t) : test p r t := by
  rcases h with ⟨a|a|a,u⟩
  · exact early_short l hr ht a u
  · exact early_long l hr ht a u
  exact early_carry l hr ht a u

#print axioms first_fall
#print axioms second_fall
#print axioms advanced
#print axioms screen
end
end BCert.RiseTransfer
