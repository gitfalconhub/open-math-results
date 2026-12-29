import GapFilter

/-! A 111 stretch of the projected preceding row cannot let
a zero run end freely. The crossing seam is kept explicit. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}

def closed (p : Field) (i y : Nat) :=
  ¬p.H (i-1) (y+i-2) ∧ ¬p.H (i-1) (y+i-1)
def seam (p : Field) (i y : Nat) :=
  closed p i y ∨ (¬p.H (i-1) y ∧
    (¬p.H (i-1) (y-1) ∨ ¬p.H (i-1) (y+1)))

theorem pair (d : DLaw p) {m t : Nat} (hm : 2 ≤ m) (hi : 2*m<t)
    (z : Z p m (t-1)) (w : Z p m t) (u : ¬p.H m (t-1)) (v : ¬p.H m t) : False :=
  ((d hm hi).mp (w.resolve_right v)).2.1 (z.resolve_right u)

theorem triple (l : Laws p) (d : DLaw p) (b : Band i y) (s : seam p i y)
    (z : Z p (i-1) (y-1)) (w : Z p (i-1) y) (q : Z p (i-1) (y+1)) :
    closed p i y ∧ ¬p.E (i-1) y := by
  have := b.row
  have := b.room
  constructor
  · rcases s with h|⟨n,t|t⟩
    · exact h
    · exact (pair d (by omega) (by omega) z w t n).elim
    exact (pair d (m:=i-1) (t:=y+1) (by omega) (by omega) w q n t).elim
  intro a
  have e := ((l.e (by omega) (by omega)).mp a).2.2.2
  have h : ¬p.H (i-1) y := fun t => ((l.h (by omega) (by omega)).mp t).2.2.2.2 a
  exact pair d (by omega) (by omega) z w e h

/-- The two preceding northern zeros rule out the extra exit. -/
theorem blocked (l : Laws p) (hi : 4 ≤ i) (b : Band i y) (g : closed p i y)
    (c : ¬out p i y) (n : ¬north p i y) (u : ¬north p i (y-2))
    (h : ¬p.E (i-1) y) (e : p.E i (y+1)) : False := by
  have := b.row
  have := b.room
  have a := (l.e (by omega) (by omega)).mp e
  have w : p.E i (y+i-1) := by
    apply Classical.byContradiction
    exact fun x => c ((outRule l b).mpr ⟨n,x,a.2.1⟩)
  have q := ((l.e (by omega) (by omega)).mp w).1
  have t : p.E (i-2) (y+i) := by
    apply Classical.byContradiction
    intro v
    exact n ((northRule l b).mpr ⟨fun r =>
      r.elim v (fun x => x.elim a.1 g.2),q⟩)
  have m := ((l.e (by omega) (by omega)).mp t).2.1
  unfold north at u
  rw [show y-2+i=y+i-2 by omega] at u
  apply q
  rw [l.e (by omega) (by omega),show y+i-1-(i-1)=y by omega]
  exact ⟨m,u,h,g.1⟩

theorem oddExit (l : Laws p) (d : DLaw p) (b : Band i y) (b' : Band i (y+2))
    (hi : 4 ≤ i) (s : seam p i y)
    (c : ¬out p i y) (e : out p i (y+2)) (n : ¬north p i y)
    (u : ¬north p i (y-2)) (z : Z p (i-1) (y-1)) (q : Z p (i-1) (y+1)) :
    old p i (y+2) := by
  by_cases w : Z p (i-1) y
  · obtain ⟨g,h⟩ := triple l d b s z w q
    apply Classical.byContradiction
    intro f
    have a : ¬p.E i (y+1) := blocked l hi b g c n u h
    exact (rightFilter l b b' c e f a).2 q
  exact exit l b b' c e z w q

#print axioms triple
#print axioms blocked
#print axioms oddExit

end BCert.Second.Gap
