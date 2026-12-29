import RiseLong

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! A short step can also be supplied by a long step, or passed
along a run in the carry term. -/
variable {p : Field} {r t : Nat}

theorem falls (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (m : short p r t) (a : ¬p.E (r-1) (t-2)) (h : p.H r (t-3)) :
    sign p r t := by
  have v := (l.e (by omega) (by omega)).mp m.2.2
  have g : fall (p.H r) (t-3+2) := by
    rw [show t-3+2=t-1 by omega]
    rw [fall,show t-1-2=t-3 by omega]
    exact ⟨h,v.2.2.2⟩
  exact .inr ⟨m.1,.inr (.inr (.inr (.inr ⟨v.1,a,g⟩)))⟩

theorem top_left (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (m : short p r t) (b : p.E (r-1) (t-1)) :
    leaves p r t ∨ sign p r t := by
  have v := (l.e (by omega) (by omega)).mp m.2.2
  by_cases y : p.E (r-1) (t-3)
  · have no := ((l.e (by omega) (by omega)).mp b).2.1
    rw [show t-1-1=t-2 by omega] at no
    by_cases z : p.H r (t-3)
    · exact .inr (falls l hr ht m no z)
    have u : p.E r (t-2-r) := by
      apply byContradiction
      intro c
      apply m.2.1
      apply (l.e (by omega) (by omega)).mpr
      rw [show t-2-1=t-3 by omega]
      exact ⟨no,fun a => ((l.e (by omega) (by omega)).mp a).1 y,c,z⟩
    exact .inl (shift_long hr ht b u v.2.2.1)
  exact .inr (.inr ⟨m.1,.inr (.inl ⟨v.1,b,y⟩)⟩)

theorem short_step (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (m : short p r t) : leaves p r t ∨ sign p r t := by
  by_cases j : p.E (r-1) (t-1)
  · exact top_left l hr ht m j
  have v := (l.e (by omega) (by omega)).mp m.2.2
  by_cases g : p.H r (t-2)
  · have f : fall (p.H r) (t-2+2) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact ⟨g,fun h => ((l.h (by omega) (by omega)).mp h).2.2.2.2 m.2.2⟩
    exact .inr (.inr ⟨m.1,.inr (.inr (.inr (.inl ⟨v.1,j,f⟩)))⟩)
  have u : old p r t := by
    apply byContradiction
    intro c
    apply v.2.1
    apply (l.e (by omega) (by omega)).mpr
    rw [show t-1-1=t-2 by omega,show t-1-r=t-r-1 by omega]
    exact ⟨j,m.2.1,c,g⟩
  by_cases a : p.E (r-1) (t-2)
  · exact paired l hr ht m.1 a u
  by_cases d : p.H r (t-3)
  · exact .inr (falls l hr ht m a d)
  have west : p.E r (t-3) := by
    apply byContradiction
    intro c
    apply m.2.1
    apply (l.e (by omega) (by omega)).mpr
    rw [show t-2-1=t-3 by omega]
    have w := ((l.e (by omega) (by omega)).mp u).2.1
    rw [show t-r-1-1=t-2-r by omega] at w
    exact ⟨a,c,w,d⟩
  have z := (l.e (by omega) (by omega)).mp west
  have lag := z.2.2.1
  rw [show t-3-r=t-2-r-1 by omega] at lag
  exact .inl (shift_short hr ht u z.1 lag)

theorem step (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (m : arrives p r t) : leaves p r t ∨ sign p r t := by
  rcases m with v|v|v
  · exact short_step l hr ht v
  · exact long_step l hr ht v
  exact carry_step l hr ht v

#print axioms top_left
#print axioms short_step
#print axioms step
end
end BCert.RiseTransfer
