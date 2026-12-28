import SecondRules

namespace BCert.Second

def DLaw (p : Field) : Prop :=
  ∀ {i j : Nat}, 2 ≤ i → 2*i < j →
    (p.D i j ↔ ¬p.D (i-1) j ∧ ¬p.D i (j-1) ∧ ¬p.H i j)

def Z (p : Field) (i j : Nat) : Prop := p.D i j ∨ p.H i j

def Rise (p : Field) (i j : Nat) : Prop := ¬p.E i (j-2) ∧ p.E i j

def Drop (p : Field) (i j : Nat) : Prop := Z p i (j-2) ∧ ¬Z p i j

variable {p : Field} {i m j : Nat}

/-- Two consecutive Z zeros force a D one in the preceding row. -/
theorem northOfPair (d : DLaw p) (hm : 2 ≤ m) (hj : 2*m < j)
    (a : ¬Z p m (j-1)) (b : ¬Z p m j) : p.D (m-1) j := by
  apply Classical.byContradiction
  intro h
  exact b (.inl ((d hm hj).mpr ⟨h, fun x => a (.inl x), fun x => b (.inr x)⟩))

/-- Three Z zeros would force adjacent D ones in the preceding row.
The D rule is needed at the last two columns only in row m. -/
theorem zTriple (d : DLaw p) (hm : 3 ≤ m) (hj : 2*m+2 ≤ j) :
    Z p m (j-2) ∨ Z p m (j-1) ∨ Z p m j := by
  by_cases a : Z p m (j-2)
  · exact .inl a
  by_cases b : Z p m (j-1)
  · exact .inr (.inl b)
  right
  right
  apply Classical.byContradiction
  intro c
  have x := northOfPair (j := j-1) d (by omega) (by omega) a b
  have y := northOfPair d (by omega) (by omega) b c
  exact ((d (by omega) (by omega)).mp y).2.1 x

/-- A birth requires either a stride-two E rise or an open mixed gate
with a Z zero at the right and a Z one in one of the preceding two slots. -/
theorem precursorSharp (l : Laws p) (d : DLaw p) (hi : 6 ≤ i) (hj : 2*i+4 ≤ j)
    (left : p.E i (j-2)) (old : ¬p.E i (j-i)) (off : ¬p.E i j)
    (gate : ((j-1)/i)%2=1 → ((j-3)/i)%2=1) :
    Rise p (i-1) j ∨ ((j-1)/i)%2=1 ∧ ¬Z p (i-1) (j-1) ∧
      (Z p (i-1) (j-3) ∨ Drop p (i-1) (j-3)) := by
  obtain ⟨north, west, _, mixed⟩ := (l.e (by omega) (by omega)).mp left
  by_cases up : p.E (i-1) j
  · exact .inl ⟨north, up⟩
  have middle : ¬p.E i (j-1) := by
    intro h
    exact ((l.e (by omega) (by omega)).mp h).2.1 left
  have h1 : p.H i (j-1) := by
    apply Classical.byContradiction
    intro ne
    exact off ((l.e (by omega) (by omega)).mpr ⟨up, middle, old, ne⟩)
  obtain ⟨g, nd, nh, _, _⟩ := (l.h (by omega) (by omega)).mp h1
  refine .inr ⟨g, fun h => h.elim nd nh, ?_⟩
  by_cases z : Z p (i-1) (j-3)
  · exact .inl z
  have h4 : p.H i (j-4) := by
    apply Classical.byContradiction
    intro ne
    exact mixed ((l.h (by omega) (by omega)).mpr
      ⟨gate g, fun h => z (.inl h), fun h => z (.inr h), ne, west⟩)
  obtain ⟨_, nd4, nh4, _, _⟩ := (l.h (by omega) (by omega)).mp h4
  have z4 : ¬Z p (i-1) (j-4) := fun h => h.elim nd4 nh4
  have tr := zTriple d (by omega : 3 ≤ i-1) (by omega : 2*(i-1)+2 ≤ j-3)
  exact .inr ⟨tr.resolve_right (fun h => h.elim z4 z), z⟩

/-- Each birth has a directed precursor on the preceding physical row. -/
theorem precursor (l : Laws p) (d : DLaw p) (hi : 6 ≤ i) (hj : 2*i+4 ≤ j)
    (left : p.E i (j-2)) (old : ¬p.E i (j-i)) (off : ¬p.E i j)
    (gate : ((j-1)/i)%2=1 → ((j-3)/i)%2=1) :
    Rise p (i-1) j ∨ ((j-1)/i)%2=1 ∧
      (Drop p (i-1) (j-1) ∨ Drop p (i-1) (j-3)) := by
  rcases precursorSharp l d hi hj left old off gate with rise | ⟨g, zero, one | shifted⟩
  · exact .inl rise
  · exact .inr ⟨g, .inl ⟨one, zero⟩⟩
  · exact .inr ⟨g, .inr shifted⟩

#print axioms northOfPair
#print axioms zTriple
#print axioms precursorSharp
#print axioms precursor

end BCert.Second
