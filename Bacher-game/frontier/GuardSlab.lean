import DiagonalGuard

/-!
On each two-step move, the rightmost site of a lit interval supplies its
left neighbor. The remaining interval then certifies all required even
guards after a common odd pulse.
-/
namespace BCert.Second.Trace

variable {p : Field} {i t a b N : Nat}

/-- Each two-step move costs one site at the right. No assumption on the
intermediate times is needed. -/
theorem guard_slab (l : Laws p) (hi : 4 ≤ i)
    (start : ∀ r, a ≤ r → r ≤ b+N → lit p i t r)
    (anchor : ∀ j, 1 ≤ j → j ≤ N → lit p i (t+2*j) a)
    (calm : ∀ j, 1 ≤ j → j ≤ N → ∀ r, a < r → r ≤ b+N-j →
      ¬shock p (i-1) (atX i (t+2*j) r-1)) :
    ∀ j, j ≤ N → ∀ r, a ≤ r → r ≤ b+N-j → lit p i (t+2*j) r := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using start
  | succ j ih =>
    intro bound
    apply row_move l hi (by omega) (anchor (j+1) (by omega) bound) _
      (calm (j+1) (by omega) bound)
    intro r lo up
    rw [show t+2*(j+1)-2=t+2*j by omega]
    exact ih (by omega) (r+1) (by omega) (by omega)

/-- The original target interval stays lit through every selected sample. -/
theorem slab_lit (l : Laws p) (hi : 4 ≤ i)
    (start : ∀ r, a ≤ r → r ≤ b+N → lit p i t r)
    (anchor : ∀ j, 1 ≤ j → j ≤ N → lit p i (t+2*j) a)
    (calm : ∀ j, 1 ≤ j → j ≤ N → ∀ r, a < r → r ≤ b+N-j →
      ¬shock p (i-1) (atX i (t+2*j) r-1)) :
    ∀ j, j ≤ N → ∀ r, a ≤ r → r ≤ b → lit p i (t+2*j) r := by
  intro j hj r lo up
  exact guard_slab l hi start anchor calm j hj r lo (by omega)

/-- A common spike just before the slab gives the full LastOdd certificate. -/
theorem slab_lastOdd (l : Laws p) (hi : 4 ≤ i) (ht : 4 ≤ t) (ev : t%2=0)
    (start : ∀ r, a ≤ r → r ≤ b+N → lit p i t r)
    (anchor : ∀ j, 1 ≤ j → j ≤ N → lit p i (t+2*j) a)
    (calm : ∀ j, 1 ≤ j → j ≤ N → ∀ r, a < r → r ≤ b+N-j →
      ¬shock p (i-1) (atX i (t+2*j) r-1))
    (pulse : ∀ r, a ≤ r → r ≤ b → spike p i (t-1) r) :
    ∀ r, a ≤ r → r ≤ b → LastOdd p i (t+2*N) r := by
  intro r lo up
  obtain ⟨absent, prev⟩ := pulse r lo up
  refine ⟨t-1, by omega, by omega, by omega, absent, prev, ?_⟩
  intro s hs le even
  have eq : s=t+2*((s-t)/2) := by omega
  rw [eq]
  exact slab_lit l hi start anchor calm ((s-t)/2) (by omega) r lo up

/-- Under the fit conditions, every ordinary answer on the target interval
is one at the final time. The statement also covers N=0. -/
theorem slab_yes (l : Laws p) (hi : 6 ≤ i) (ha : 1 ≤ a) (fit : 2*b < i)
    (ht : 4 ≤ t) (ev : t%2=0)
    (start : ∀ r, a ≤ r → r ≤ b+N → lit p i t r)
    (anchor : ∀ j, 1 ≤ j → j ≤ N → lit p i (t+2*j) a)
    (calm : ∀ j, 1 ≤ j → j ≤ N → ∀ r, a < r → r ≤ b+N-j →
      ¬shock p (i-1) (atX i (t+2*j) r-1))
    (pulse : ∀ r, a ≤ r → r ≤ b → spike p i (t-1) r) :
    ∀ r, a ≤ r → r ≤ b → band p i (t+2*N) r := by
  intro r lo up
  exact lastOdd_yes l hi (by omega) (by omega) (by omega)
    (slab_lastOdd l (by omega) ht ev start anchor calm pulse r lo up)

#print axioms guard_slab
#print axioms slab_lit
#print axioms slab_lastOdd
#print axioms slab_yes

end BCert.Second.Trace

