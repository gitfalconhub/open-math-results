import SecondRules
/- The short-lag relations are needed in the true initial triangle.
   Retain the mixed subtraction term in the odd-odd equation. -/
namespace BCert.CrossLag
open Second

structure Box (p : Field) (b m : Nat) : Prop where
  size : b<m
  big : 2≤m
  e : ∀ {i j}, 2≤i → i<j →
    (p.E i j ↔ ¬p.E (i-1) j ∧ ¬p.E i (j-1) ∧ ¬p.E (j-i) i ∧ ¬p.H i (j-1))
  d : ∀ {i j}, 2≤i → i<j →
    (p.D i j ↔ ¬p.D (i-1) j ∧ ¬p.D i (j-1) ∧ ¬p.H i j ∧ ¬p.H (j-i) i)
  h : ∀ {i j}, 2≤i → i<j → j<2*i →
    (p.H i j ↔ ¬p.D (i-1) j ∧ ¬p.H (i-1) j ∧ ¬p.H i (j-1) ∧ ¬p.E i j)
  light : ∀ {i j}, m≤i → i<j → j-i≤b → i%2=1 → j%2=0 → p.E (j-i) i
  dark : ∀ {i j}, m≤i → i<j → j-i≤b → j%2=1 → ¬p.E (j-i) i ∧ ¬p.H (j-i) i
  separate : ∀ {i j}, m≤i → i<j → j-i≤b → p.H (j-i) i → ¬p.E (j-i) i

variable {p : Field} {b m i j : Nat}
theorem Box.vanish (w : Box p b m) (hi : m≤i) (lo : i<j)
    (near : j-i≤b) (oi : i%2=1) (ej : j%2=0) : ¬p.E i j :=
  fun h => ((w.e (Nat.le_trans w.big hi) lo).mp h).2.2.1 (w.light hi lo near oi ej)

theorem Box.shadow (w : Box p b m) (hi : m≤i) (lo : i+1<j)
    (near : j-i≤b) (oi : i%2=1) (oj : j%2=1) (prior : ¬p.E (i-1) j) :
    ¬p.H i j := by
  have := w.size
  have := w.big
  intro h
  obtain ⟨_,_,prev,off⟩ := (w.h (by omega) (by omega) (by omega)).mp h
  exact off ((w.e (by omega) (by omega)).mpr
    ⟨prior,w.vanish hi (by omega) (by omega) oi (by omega),
      (w.dark hi (by omega) near oj).1,prev⟩)

theorem Box.shut (w : Box p b m) (hi : m≤i) (lo : i<j)
    (near : j-i≤b) (lit : p.E i j) : ¬p.H i j := by
  have := w.size
  have := w.big
  exact fun h => ((w.h (by omega) lo (by omega)).mp h).2.2.2 lit

theorem Box.noD (w : Box p b m) (hi : m≤i) (lo : i<j) (near : j-i≤b)
    (north : ¬p.H (i-1) j) (prev : ¬p.H i (j-1)) (off : ¬p.E i j) :
    ¬p.D i j := by
  have := w.size
  have := w.big
  intro a
  obtain ⟨z,_,n,_⟩ := (w.d (by omega) (by omega)).mp a
  exact n ((w.h (by omega) lo (by omega)).mpr ⟨z,north,prev,off⟩)

#print axioms Box.vanish
#print axioms Box.shadow
#print axioms Box.noD
end BCert.CrossLag
