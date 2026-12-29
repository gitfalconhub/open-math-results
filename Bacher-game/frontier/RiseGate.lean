import RiseCut

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! A test on earlier rows alone. A possible ordinary one needs
room above it and a reason for its mixed predecessor to be zero. -/

def gate (p : Field) (r z : Nat) :=
  (z/r)%2=1 ∧ ¬p.D (r-1) z ∧ ¬p.H (r-1) z

def possible (p : Field) (r z : Nat) :=
  ¬p.E (r-1) z ∧ (¬gate p r (z-1) ∨ gate p r (z-2))

def two (p : Field) (r z : Nat) :=
  possible p r z ∧ possible p r (z+2) ∧ ¬gate p r (z+1)

def test (p : Field) (r t : Nat) :=
  let b := p.E (r-1)
  let g := gate p r
  let v := possible p r
  (front p r t ∧ v (t-3) ∧ g (t-2)) ∨
  (¬front p r t ∧ (
    (b t ∧ two p r (t-r-1) ∧ (¬b (t-2) ∨ front p r (t-2))) ∨
    (v t ∧ (
      (b (t-1) ∧ ¬b (t-3)) ∨
      (b (t-2) ∧ front p r (t-2) ∧ two p r (t-r-3)) ∨
      (¬b (t-1) ∧ g (t-2) ∧ (b (t-2) ∨ v (t-3) ∨ v (t-r-2))) ∨
      (¬b (t-2) ∧ g (t-3) ∧ ¬g (t-1) ∧ (b (t-1) ∨ v (t-r-1)))))))

variable {p : Field} {r z t : Nat}

theorem shows_gate (l : Laws p) (hr : 3 ≤ r) (hz : r<z)
    (h : p.H r z) : gate p r z := by
  have a := (l.h (by omega) hz).mp h
  exact ⟨a.1,a.2.1,a.2.2.1⟩

theorem no_gate (l : Laws p) (hr : 3 ≤ r) (hz : r<z)
    (h : ¬p.H r z) (a : ¬p.E r z) (b : ¬p.H r (z-1)) : ¬gate p r z :=
  fun g => h ((l.h (by omega) hz).mpr ⟨g.1,g.2.1,g.2.2,b,a⟩)

theorem may (l : Laws p) (hr : 3 ≤ r) (hz : r+3≤z)
    (e : p.E r z) : possible p r z := by
  have a := (l.e (by omega) (by omega)).mp e
  refine ⟨a.1,?_⟩
  by_cases h : p.H r (z-2)
  · exact .inr (shows_gate l hr (by omega) h)
  rw [show z-2=z-1-1 by omega] at h
  exact .inl (no_gate l hr (by omega) a.2.2.2 a.2.1 h)

theorem double (l : Laws p) (hr : 3 ≤ r) (hz : r+3≤z)
    (a : p.E r z) (b : p.E r (z+2)) : two p r z := by
  have g := (l.e (by omega) (by omega)).mp b
  rw [show z+2-1=z+1 by omega] at g
  refine ⟨may l hr hz a,may l hr (by omega) b,
    no_gate l hr (by omega) g.2.2.2 g.2.1 ?_⟩
  rw [Nat.add_sub_cancel]
  exact fun h => ((l.h (by omega) (by omega)).mp h).2.2.2.2 a

theorem early_long (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (a : long p r t) (z : ¬leaves p r t) : test p r t := by
  have g := (long_step l hr (by omega) a).resolve_left z
  rcases g with ⟨h,_,v⟩|⟨h,_⟩
  · have m := a.2.1
    rw [show t-1-2=t-3 by omega] at m
    exact .inl ⟨h,may l hr (by omega) m,shows_gate l hr (by omega) v.2⟩
  exact False.elim (h a.1)

theorem early_carry (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+6≤t)
    (a : carry p r t) (z : ¬leaves p r t) : test p r t := by
  rcases a with ⟨f,b,u,v⟩
  unfold old at v
  rw [show t+2-r-1=t-r-1+2 by omega] at v
  refine .inr ⟨f,.inl ⟨b,double l hr (by omega) u v,?_⟩⟩
  by_cases q : p.E (r-1) (t-2)
  · right
    have prev := ((l.e (by omega) (by omega)).mp q).2.1
    rw [show t-2-1=t-3 by omega] at prev
    have w : old p r (t-2) := byContradiction fun e =>
      z (shift_short hr (by omega) u prev e)
    exact byContradiction fun h => z (shift_carry hr (by omega) q h u w)
  exact .inl q

#print axioms may
#print axioms double
#print axioms early_long
#print axioms early_carry
end
end BCert.RiseTransfer
