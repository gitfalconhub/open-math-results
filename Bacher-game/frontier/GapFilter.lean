import GapTicket

/-! Two ways of escaping when the next old
site is zero and the next phase is active. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}

def west (p : Field) (i y : Nat) :=
  (north p i y ∨ source p i y) ∧ ¬p.E (i-1) (y+1) ∧
    (Z p (i-1) y ∨ ¬Z p (i-1) (y-1))

def mixed (p : Field) (i y : Nat) :=
  p.E (i-1) (y+i+1) ∧ ¬Z p (i-1) (y+1)

def possible (p : Field) (i y : Nat) :=
  ¬north p i (y+2) ∧ (north p i y ∨ ready p i y) ∧
    (ready p i (y+2) → west p i y ∨ mixed p i y)

theorem weaker (h : possible p i y) : ticket p i y := by
  refine ⟨h.1,h.2.1,?_⟩
  rintro ⟨z,w,q⟩
  apply Classical.byContradiction
  intro a
  rcases h.2.2 ⟨a,.inl q⟩ with u|m
  · exact u.2.2.elim w (fun x => x z)
  exact m.2 q

theorem leftFilter (l : Laws p) (b : Band i y) (c : ¬out p i y)
    (e : p.E i (y+1)) : west p i y := by
  have := b.row
  have := b.room
  have h := (l.e (by omega) (by omega)).mp e
  refine ⟨?_,h.1,?_⟩
  · by_cases a : north p i y
    · exact .inl a
    right
    apply Classical.byContradiction
    intro no
    have n := northRule l b
    refine c ((outRule l b).mpr ⟨a,?_,h.2.1⟩)
    intro x
    exact a (n.mpr ⟨no,((l.e (by omega) (by omega)).mp x).1⟩)
  by_cases z : Z p (i-1) y
  · exact .inl z
  exact .inr fun w => east l b w z e

theorem rightFilter (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (c : ¬out p i y) (q : out p i (y+2)) (a : ¬old p i (y+2))
    (off : ¬p.E i (y+1)) : mixed p i y := by
  have := b.row
  have := b.room
  have w := (outRule l b').mp q
  constructor
  · apply Classical.byContradiction
    intro n
    have m := w.2.1
    rw [show y+2+i-1=y+i+1 by omega] at m
    apply m
    rw [l.e (by omega) (by omega),show y+i+1-i=y+1 by omega]
    exact ⟨n,c,off,l.ban (by omega) b.top⟩
  intro g
  have h := unmix l (by omega : 2 ≤ i) (by omega : i<y+1) g
  exact w.2.2 ((l.e (by omega) (by omega)).mpr
    ⟨clearLag l b b' c q off,off,a,h⟩)

theorem filter (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (c : ¬out p i y) (no : ¬held p i y)
    (e : out p i (y+2) ∨ held p i (y+2)) : possible p i y := by
  have w := cause l b b' c no e
  refine ⟨w.1,w.2.1,?_⟩
  intro r
  have q := e.resolve_right (fun t => t.2.2 r)
  by_cases z : p.E i (y+1)
  · exact .inl (leftFilter l b c z)
  exact .inr (rightFilter l b b' c q r.1 z)

#print axioms weaker
#print axioms filter

end BCert.Second.Gap
