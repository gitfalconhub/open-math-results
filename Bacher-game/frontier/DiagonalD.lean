import Row12Rules

/-!
Transport of the odd-odd outcomes through rectangles containing
no mixed entries. The only possible change along a diagonal is a
nearby mixed entry. The row laws are derived in Row12Rules.
-/
namespace BCert.Row12.Travel
variable {L : Set Pos} {i j : ℕ}

/-- A true odd-odd entry propagates diagonally unless a mixed entry
    takes its place. -/
theorem advance (law : IsPSet L) (hi : 3 ≤ i) (hj : 2*i+1 < j)
    (h : D L (i-1) (j-1)) : D L i j ∨ H L i j := by
  by_cases mix : H L i j
  · exact Or.inr mix
  have noUp : ¬D L (i-1) j :=
    fun d => ((stepD law (by omega : 2 ≤ i-1) (by omega : 2*(i-1)<j)).mp d).2.1 h
  have noLeft : ¬D L i (j-1) :=
    fun d => ((stepD law (by omega : 2 ≤ i) (by omega : 2*i<j-1)).mp d).1 h
  exact Or.inl ((stepD law (by omega) (by omega)).mpr ⟨noUp,noLeft,mix⟩)

/-- A newly created odd-odd entry requires a neighboring mixed entry. -/
theorem birth (law : IsPSet L) (hi : 4 ≤ i) (hj : 2*i+2 < j)
    (h : D L i j) (miss : ¬D L (i-1) (j-1)) :
    H L (i-1) j ∨ H L (i-1) (j-1) ∨ H L i (j-1) := by
  by_cases top : H L (i-1) j
  · exact Or.inl top
  by_cases diag : H L (i-1) (j-1)
  · exact Or.inr (Or.inl diag)
  refine Or.inr (Or.inr ?_)
  by_contra left
  have d := (stepD law (by omega) (by omega : 2*i<j)).mp h
  have u : D L (i-2) j := by
    by_contra no
    exact d.1 ((stepD law (by omega) (by omega)).mpr ⟨no,miss,top⟩)
  have ud := ((stepD law (by omega) (by omega : 2*(i-2)<j)).mp u).2.1
  have q : D L (i-1) (j-2) := by
    by_contra no
    exact miss ((stepD law (by omega) (by omega)).mpr ⟨ud,no,diag⟩)
  have u2 : ¬D L i (j-2) :=
    fun a => ((stepD law (by omega : 2 ≤ i) (by omega : 2*i<j-2)).mp a).1 q
  exact d.2.1 ((stepD law (by omega) (by omega)).mpr ⟨miss,u2,left⟩)

theorem diagonal (law : IsPSet L) (hi : 4 ≤ i) (hj : 2*i+2 < j)
    (corner : ¬H L i j) (top : ¬H L (i-1) j)
    (diag : ¬H L (i-1) (j-1)) (left : ¬H L i (j-1)) :
    D L i j ↔ D L (i-1) (j-1) := by
  constructor
  · intro h
    by_contra miss
    exact left (((birth law hi hj h miss).resolve_left top).resolve_left diag)
  intro h
  exact (advance law (by omega) (by omega) h).resolve_right corner

theorem mixed_excludes (law : IsPSet L) (hi : 4 ≤ i) (hj : 2*i<j)
    (m : H L i j) : ¬D L (i-2) (j-1) := by
  intro h
  have q := (stepH law (by omega : 2 ≤ i) hj).mp m
  exact q.2.2.1 ((advance law (by omega : 3 ≤ i-1) (by omega : 2*(i-1)+1 < j)
    h).resolve_left q.2.1)

#print axioms advance
#print axioms birth
#print axioms diagonal
#print axioms mixed_excludes
end BCert.Row12.Travel
