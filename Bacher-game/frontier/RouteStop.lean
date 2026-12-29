import RiseReach

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! An incoming route can end only at an earlier-row exception.
The condition is deliberately one-sided. -/
def blocked (p : Field) (r t : Nat) :=
  possible p r (t-4) ∨ gate p r (t-4) ∨
  (p.E (r-1) (t-2) ∧ ¬front p r (t-2) ∧ two p r (t-r-3))

def stopTest (p : Field) (r t : Nat) :=
  let b := p.E (r-1)
  let g := gate p r
  let v := possible p r
  (b (t-1) ∧ g (t-1) ∧ v (t-r-2)) ∨
  (¬b (t-3) ∧ v (t-r-1) ∧
    (if front p r t then blocked p r t
     else b t ∨ g (t-1) ∨ (¬b (t-2) ∧ blocked p r t)))

variable {p : Field} {r t : Nat}

theorem stop_long (l : Laws p) (hr : 3≤r) (ht : 2*r+6≤t)
    (a : long p r (t-r+1)) (z : ¬arrives p r t) : stopTest p r t := by
  rcases a with ⟨b,u,v⟩
  unfold front at b
  rw [show t-r+1+r-2=t-1 by omega] at b
  rw [Nat.add_sub_cancel] at u v
  have f : ¬front p r t := fun m => before l hr (by omega) m b
  have d : ¬p.E r (t-2) := by
    intro e
    have g := ((l.e (by omega) (by omega)).mp e).2.2.1
    rw [show t-2-r=t-r-2 by omega] at g
    exact g u
  refine .inl ⟨b,?_,may l hr (by omega) u⟩
  apply shows_gate l hr (by omega)
  apply byContradiction
  intro n
  apply z
  refine .inl ⟨f,d,(l.e (by omega) (by omega)).mpr ⟨?_,?_,v,n⟩⟩
  · exact fun e => ((l.e (by omega) (by omega)).mp e).2.1 b
  exact fun e => ((l.e (by omega) (by omega)).mp e).1 b

theorem missing_left (l : Laws p) (hr : 3≤r) (ht : 2*r+6≤t)
    (a : short p r (t-r-1) ∨ carry p r (t-2)) :
    ¬p.E (r-1) (t-3) ∧ old p r t ∧ (¬p.E r (t-3) → blocked p r t) := by
  rcases a with ⟨f,z,u⟩|⟨f,b,u,v⟩
  · unfold front at f
    rw [show t-r-1+r-2=t-3 by omega] at f
    rw [show t-r-1-2=t-3-r by omega] at z
    refine ⟨f,u,?_⟩
    intro n
    by_cases e : p.E r (t-4)
    · exact .inl (may l hr (by omega) e)
    right; left
    apply shows_gate l hr (by omega)
    apply byContradiction
    intro h
    apply n
    rw [l.e (by omega) (by omega),show t-3-1=t-4 by omega]
    exact ⟨f,e,z,h⟩
  rw [Nat.sub_add_cancel (by omega)] at v
  have c := ((l.e (by omega) (by omega)).mp b).2.1
  rw [show t-2-1=t-3 by omega] at c
  unfold old at u v
  rw [show t-2-r-1=t-r-3 by omega] at u
  refine ⟨c,v,fun _ => .inr (.inr ⟨b,f,double l hr (by omega) u ?_⟩)⟩
  rw [show t-r-3+2=t-r-1 by omega]
  exact v

#print axioms stop_long
#print axioms missing_left
end
end BCert.RiseTransfer
