import StitchLocal

/-! At most two free bits at the left boundary of a two-block update.
    Neither depends on a choice made farther to the right. -/
namespace BCert.Stitch
open Second
variable {p : Field} {i v y : Nat}

def DLaws (p : Field) :=
  ∀ {i j}, 2 ≤ i → 2*i < j →
    (p.D i j ↔ ¬p.D (i-1) j ∧ ¬p.D i (j-1) ∧ ¬p.H i j)

theorem triple (d : DLaws p) (hi : 4≤i) (hy : 2*i+2≤y)
    (b : ¬Z p i (y-2)) (a : ¬Z p i (y-1)) : Z p i y := by
  apply Classical.byContradiction
  intro c
  have first : p.D (i-1-1) (y-1) := by
    apply Classical.byContradiction
    intro e
    exact a (Or.inl ((d (by omega) (by omega)).mpr
      ⟨e,fun u => b (Or.inl u),fun u => a (Or.inr u)⟩))
  have last : p.D (i-1-1) y := by
    apply Classical.byContradiction
    intro e
    exact c (Or.inl ((d (by omega) (by omega)).mpr
      ⟨e,fun u => a (Or.inl u),fun u => c (Or.inr u)⟩))
  exact ((d (by omega) (by omega)).mp last).2.1 first

/-- When the two preceding Z bits both vanish, the current one
    must be present. Otherwise read the ordinary west bit. -/
def doubleZero (p : Field) (i y : Nat) :=
  ¬Z p i (y-2) ∧ ¬Z p i (y-1)

def pick (p : Field) (i y : Nat) :=
  (doubleZero p i y ∧ p.H i (y-2)) ∨ (¬doubleZero p i y ∧ p.E i (y-1))

def west (p : Field) (i y : Nat) (c sw : Prop) :=
  sw ∧ ¬p.E (i-1) (y-1) ∧ ¬c

def quiet (p : Field) (i y : Nat) (c sw : Prop) :=
  (doubleZero p i y ∧ sw) ∨
  (Z p i (y-1) ∧ ¬west p i y c sw)

def priorH (p : Field) (i y : Nat) (c sw : Prop) :=
  ¬Z p i (y-1) ∧ ¬west p i y c sw

theorem silent (l : Laws p) (hi : 3≤i) (hy : i<y) (u : Z p i y) : ¬p.H i y := by
  intro h
  have z := (l.h (by omega) hy).mp h
  exact u.elim z.2.1 z.2.2.1

theorem mixed (l : Laws p) (hi : 3≤i) (hy : i<y) (o : y/i%2=1) :
    p.H i y ↔ ¬Z p i y ∧ ¬p.H i (y-1) ∧ ¬p.E i y := by
  rw [l.h (by omega) hy]
  unfold Z
  grind

theorem readWest (l : Laws p) (hi : 3≤i) (hy : 2*i+2≤y)
    (h : ¬doubleZero p i y) :
    west p i y (p.E i (y-1-i)) (pick p i y) ↔ p.E i (y-1) := by
  simp only [west,pick,h,not_false_eq_true, false_and, true_and, false_or]
  exact ⟨And.left,fun a =>
    ⟨a,((l.e (by omega) (by omega)).mp a).1,((l.e (by omega) (by omega)).mp a).2.2.1⟩⟩

theorem readQuiet (l : Laws p) (hi : 3≤i) (hy : 2*i+2≤y)
    (o : (y-1)/i%2=1) :
    quiet p i y (p.E i (y-1-i)) (pick p i y) ↔ ¬p.E i (y-1) ∧ ¬p.H i (y-1) := by
  have b := mixed l hi (by omega : i<y-1) o
  rw [show y-1-1=y-2 by omega] at b
  have e : p.E i (y-1) → ¬p.H i (y-2) := fun u =>
    ((l.e (by omega) (by omega)).mp u).2.2.2
  unfold quiet
  by_cases d : doubleZero p i y
  · have z := d.2
    simp only [pick,d,z]
    grind
  · rw [readWest l hi hy d]
    by_cases a : Z p i (y-1)
    · grind
    · have z : Z p i (y-2) := Classical.byContradiction fun n => d ⟨n,a⟩
      have t := silent l hi (by omega) z
      grind

theorem readH (l : Laws p) (d : DLaws p) (hi : 4≤i) (hy : 2*i+2≤y)
    (o : (y-1)/i%2=1) (no : ¬Z p i y) :
    priorH p i y (p.E i (y-1-i)) (pick p i y) ↔ p.H i (y-1) := by
  have h : ¬doubleZero p i y := fun z => no (triple d hi hy z.1 z.2)
  rw [priorH,readWest l (by omega) hy h,mixed l (by omega) (by omega) o,
      show y-1-1=y-2 by omega]
  by_cases a : Z p i (y-1)
  · simp [a]
  · have z : Z p i (y-2) := Classical.byContradiction fun n => h ⟨n,a⟩
    have t := silent l (by omega) (by omega) z
    simp [t]

#print axioms triple
#print axioms readQuiet
#print axioms readH
end BCert.Stitch
