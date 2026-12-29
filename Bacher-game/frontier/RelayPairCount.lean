import RelayPeriod
namespace BCert.CrossLag
open Row12 Window Window.Runs
noncomputable section
variable {L : Set Pos} {r t a B n : ℕ}

/-- A pair of spaced tests. The two contributions are counted with
    multiplicity even if their offsets are used in other pairs. -/
def twice (r : ℕ) (f : ℕ → ℕ) (s : ℕ) := f s + f (s+r)

theorem each (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) (h : far (rowAt r t a) r) :
    twice r (demand L r t) a ≤ delta (last L r) a + twice r (repair L r t) a := by
  have a1 := atEdge law (by omega : 3 ≤ r) h
  have a2 := atEdge law (by omega : 3 ≤ r)
    (by unfold far rowAt at *;omega : far (rowAt r t (a+r)) r)
  rw [←complementary law hr ha ht,twice,twice]
  omega

/-- Outside the exceptional groups each demand must be paid by an
    actual change on row r. The orientation gives coefficient one. -/
theorem doubleCount (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) (h : far (rowAt r t a) r) (n : ℕ) :
    total (twice r (demand L r t)) a n ≤ changes (last L r) a n +
      total (twice r (repair L r t)) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have z := each law hr (by omega : 1 ≤ a+n) ht
      (by unfold far rowAt at *;omega : far (rowAt r t (a+n)) r)
    unfold changes at ih ⊢
    rw [total,total,total]
    omega

theorem pairedBudget (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) (h : far (rowAt r t a) r) (fit : a+n < r)
    (b : Stitch.Limit (Warm.field L) (2*r) (Early.horizon r) a n B) :
    total (twice r (demand L r t)) a n ≤ B + total (twice r (repair L r t)) a n := by
  exact le_trans (doubleCount law hr ha ht h n)
    (Nat.add_le_add_right (Stitch.game law (by omega) ha fit b) _)

/-- If all six terminal bits match the indicated pattern then a
    corresponding site has an actual pair of successive zeros. -/
theorem six (law : IsPSet L) (hr : 3 ≤ r) {k : ℕ} (h : far k r) (ev : k/r%2=0)
    (s : pattern L k r) (e : ¬last L (k+distance r) (r-1))
    (f : ¬last L (k+distance r+1) r) :
    pause L (k-2) (r+1) ∨ pause L (k-1) r ∨ pause L k (r-1) ∨
    pause L k r ∨ pause L (k+distance r) (r-1) ∨ pause L (k+distance r+1) r := by
  have big := spread h
  obtain ⟨a,b,c,d⟩ := s
  rcases charged law hr h ev a b c d e f with p|p|p|p|p|p
  · exact Or.inl (stopped law (by omega) (by omega) p)
  · exact Or.inr (Or.inl (stopped law (by omega) (by omega) p))
  · exact Or.inr (Or.inr (Or.inl (stopped law (by omega) (by omega) p)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (stopped law (by omega) (by omega) p))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stopped law (by omega) (by omega) p)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (stopped law (by omega) (by omega) p)))))

#print axioms each
#print axioms doubleCount
#print axioms pairedBudget
#print axioms six
end
end BCert.CrossLag
