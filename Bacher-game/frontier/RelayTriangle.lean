import RelayPairCount
namespace BCert.CrossLag
open Row12 Window Window.Runs
noncomputable section
variable {L : Set Pos} {r k t a n B : ℕ}

/-- An observed fall in the first triangle with an aligned one on
    the previous even row and a zero in the indicated odd column. -/
def visible (L : Set Pos) (k r : ℕ) :=
  init L (k-1) r ∧ init L k (r-1) ∧ ¬init L k r ∧
    ¬E L (2*k-4) (2*k+2*(r-1)+1)

def seen (L : Set Pos) (r t s : ℕ) := bit (visible L (rowAt r t s) r)

theorem witness (law : IsPSet L) (hr : 3 ≤ r) (h : far k r)
    (v : visible L k r) :
    ¬E L (2*r) (2*k-2) ∧ E L (2*r) (2*k) := by
  obtain ⟨a,b,c,d⟩ := v
  have big := spread h
  have w := settledBox law (by omega : (2*r+4)%2=0) (by omega) (le_refl _)
  have f : E L (2*k-2) (2*k+2*(r-1)) := by
    unfold init at a
    rw [show 2*(k-1)+2*r=2*k+2*(r-1) by omega,show 2*(k-1)=2*k-2 by omega] at a
    exact a
  have z := rise (i:=2*k) (j:=2*k+2*(r-1)) w h (by omega)
    (by omega) (by omega) (by omega) d f b
  rw [show 2*k+2*(r-1)-2*k+2=2*r by omega,
      show 2*k+2*(r-1)+2=2*k+2*r by omega] at z
  exact ⟨z.1,Classical.byContradiction fun no => c (z.2.2.mpr no)⟩

theorem oneSide (law : IsPSet L) (hr : 3 ≤ r) (h : far (rowAt r t a) r) :
    seen L r t a ≤ rising (Travel.sample L r t) a := by
  by_cases z : visible L (rowAt r t a) r
  · obtain ⟨low,high⟩ := witness law hr h z
    rw [show 2*rowAt r t a-2=Travel.slot r t a by
      unfold rowAt Travel.slot;rw [←Nat.mul_assoc (2*r) 2, Nat.mul_comm (2*r) 2,
        Nat.mul_assoc 2 (2*r)];omega] at low
    rw [show 2*rowAt r t a=Travel.slot r t (a+1) by unfold rowAt Travel.slot;ring] at high
    change ¬Travel.sample L r t a at low
    change Travel.sample L r t (a+1) at high
    simp [seen,bit,rising,z,low,high]
  · simp [seen,bit,z]

theorem visibleCount (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) (h : far (rowAt r t a) r) (n : ℕ) :
    total (twice r (seen L r t)) a n ≤ changes (last L r) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have v := Nat.add_le_add
      (oneSide law (by omega : 3 ≤ r)
        (by unfold far rowAt at *;omega : far (rowAt r t (a+n)) r))
      (oneSide law (by omega : 3 ≤ r)
        (by unfold far rowAt at *;omega : far (rowAt r t (a+n+r)) r))
    rw [complementary law hr (by omega : 1 ≤ a+n) ht] at v
    exact Nat.add_le_add ih v

theorem sandwich (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) (h : far (rowAt r t a) r) (fit : a+n < r)
    (b : Stitch.Limit (Warm.field L) (2*r) (Early.horizon r) a n B) :
    total (twice r (seen L r t)) a n ≤ changes (last L r) a n ∧
      changes (last L r) a n ≤ B :=
  ⟨visibleCount law hr ha ht h n,Stitch.game law (by omega) ha fit b⟩

#print axioms witness
#print axioms oneSide
#print axioms visibleCount
#print axioms sandwich
end
end BCert.CrossLag
