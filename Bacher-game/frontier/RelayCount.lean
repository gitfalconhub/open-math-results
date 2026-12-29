import RelayCharge
import StitchFullGame

namespace BCert.CrossLag
open Row12 Window Window.Runs
noncomputable section
variable {L : Set Pos} {k r a n t B : ℕ}

/-- The four terminal values in the first group, ordered by row. -/
def pattern (L : Set Pos) (k r : ℕ) :=
  ¬last L (k-2) (r+1) ∧ ¬last L (k-1) r ∧ ¬last L k (r-1) ∧ last L k r

def changed (L : Set Pos) (k r : ℕ) :=
  sameBit L (k-2) (r+1) ∨ sameBit L (k-1) r ∨ sameBit L k (r-1) ∨ sameBit L k r

def rowAt (r t s : ℕ) := 2*r*t+s+1

def demand (L : Set Pos) (r t s : ℕ) := bit (pattern L (rowAt r t s) r)
def repair (L : Set Pos) (r t s : ℕ) :=
  bit (pattern L (rowAt r t s) r ∧ changed L (rowAt r t s) r)

theorem recover (law : IsPSet L) (hr : 3 ≤ r) (h : far k r)
    (sign : pattern L k r) (clear : ¬changed L k r) :
    ¬E L (2*r) (2*k-2) ∧ E L (2*r) (2*k) := by
  unfold changed sameBit at clear
  obtain ⟨a,b,c,d⟩ := sign
  have A : init L (k-2) (r+1) := by tauto
  have U : init L (k-1) r := by tauto
  have V : init L k (r-1) := by tauto
  have W : ¬init L k r := by tauto
  obtain ⟨z,_,q⟩ := firstGroup law hr h A U V
  exact ⟨z,Classical.byContradiction fun no => W (q.mpr no)⟩

theorem atEdge (law : IsPSet L) (hr : 3 ≤ r) (h : far (rowAt r t a) r) :
    demand L r t a ≤ rising (Travel.sample L r t) a + repair L r t a := by
  by_cases sign : pattern L (rowAt r t a) r
  · by_cases dis : changed L (rowAt r t a) r
    · simp [demand,repair,bit,sign,dis]
    obtain ⟨l,y⟩ := recover law hr h sign dis
    rw [show 2*rowAt r t a-2=Travel.slot r t a by
      unfold rowAt Travel.slot;rw [←Nat.mul_assoc (2*r) 2, Nat.mul_comm (2*r) 2,
        Nat.mul_assoc 2 (2*r)];omega] at l
    rw [show 2*rowAt r t a=Travel.slot r t (a+1) by unfold rowAt Travel.slot;ring] at y
    change ¬Travel.sample L r t a at l
    change Travel.sample L r t (a+1) at y
    simp [demand,repair,bit,rising,sign,dis,l,y]
  · simp [demand,bit,sign]

theorem cap (law : IsPSet L) (hr : 3 ≤ r) (h : far (rowAt r t a) r) (n : ℕ) :
    let f := Travel.sample L r t
    2 * total (demand L r t) a n + bit (f a) ≤
      changes f a n + bit (f (a+n)) + 2 * total (repair L r t) a n := by
  have q : total (demand L r t) a n ≤
      total (rising (Travel.sample L r t)) a n + total (repair L r t) a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have v := atEdge law hr (by unfold far rowAt at *;omega : far (rowAt r t (a+n)) r)
      rw [total,total,total]
      omega
  have e := count_eq (Travel.sample L r t) a n
  unfold runCount at e
  dsimp only
  omega

theorem budget (law : IsPSet L) (hr : 3 ≤ r) (h : far (rowAt r t a) r)
    (ha : 1 ≤ a) (fit : a+n < r) (b : Stitch.Limit (Warm.field L) (2*r) t a n B) :
    2 * total (demand L r t) a n + bit (Travel.sample L r t a) ≤
      B + bit (Travel.sample L r t (a+n)) + 2 * total (repair L r t) a n := by
  have q := cap law hr h n
  have c := Stitch.game law (by omega) ha fit b
  dsimp only at q
  omega

#print axioms recover
#print axioms atEdge
#print axioms cap
#print axioms budget
end
end BCert.CrossLag
