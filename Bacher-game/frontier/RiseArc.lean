import RiseCut

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Paths through the moving cut. No vertex can have multiple
incoming edges, including across a change of step size. -/

def arc (p : Field) (r u v : Nat) :=
  (short p r u ∧ v=u+r+1) ∨ (long p r u ∧ v=u+r-1) ∨ (carry p r u ∧ v=u+2)

variable {p : Field} {r t x y : Nat}

theorem disjoint (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t) :
    spent p r t = bit (leaves p r t) := by
  have z : t-r+1-1-2=t-r-1-1 := by omega
  have n : short p r (t-r-1) → ¬long p r (t-r+1) := by
    intro a b
    have u := b.2.1
    rw [z] at u
    exact ((l.e (by omega) (by omega)).mp a.2.2).2.1 u
  have m : carry p r (t-2) → ¬long p r (t-r+1) ∧ ¬short p r (t-r-1) := by
    intro c
    have a := c.2.2.2
    have b := c.2.2.1
    rw [Nat.sub_add_cancel (by omega)] at a
    unfold old at a b
    rw [show t-2-r-1=t-r-1-2 by omega] at b
    refine ⟨fun u => ?_, fun v => v.2.1 b⟩
    have e := u.2.1
    rw [z] at e
    exact ((l.e (by omega) (by omega)).mp a).2.1 e
  by_cases a : carry p r (t-2)
  · simp [spent,leaves,bit,a,(m a).1,(m a).2]
  by_cases b : short p r (t-r-1)
  · simp [spent,leaves,bit,a,b,n b]
  simp [spent,leaves,bit,a,b]

theorem terminal_loss (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t) :
    lost p r t = bit (leaves p r t ∧ ¬arrives p r t) := by
  rw [lost,disjoint l hr ht]
  by_cases a : leaves p r t <;> by_cases b : arrives p r t <;>
    simp [bit,a,b]

theorem one_way (l : Laws p) (hr : 3≤r) (ht : r<t)
    (a : arc p r t x) (b : arc p r t y) : x=y := by
  have d : ¬(short p r t ∧ carry p r t) :=
    fun h => ((l.e (by omega) ht).mp h.1.2.2).1 h.2.2.1
  unfold arc at a b
  grind only [short,long,carry]

theorem incoming (l : Laws p) (hr : 3≤r) (ht : 2*r+4≤t)
    (a : arc p r x t) (b : arc p r y t) : x=y := by
  have z := disjoint l hr ht
  have u : ∀ i, arc p r i t →
      (short p r (t-r-1) ∧ i=t-r-1) ∨ (long p r (t-r+1) ∧ i=t-r+1) ∨
        (carry p r (t-2) ∧ i=t-2) := by
    intro i q
    rcases q with ⟨k,h⟩|⟨k,h⟩|⟨k,h⟩
    · obtain rfl : i=t-r-1 := by omega
      exact .inl ⟨k,rfl⟩
    · obtain rfl : i=t-r+1 := by omega
      exact .inr (.inl ⟨k,rfl⟩)
    obtain rfl : i=t-2 := by omega
    exact .inr (.inr ⟨k,rfl⟩)
  have e := u _ a
  have f := u _ b
  unfold spent leaves bit at z
  grind only

#print axioms disjoint
#print axioms terminal_loss
#print axioms one_way
#print axioms incoming
end
end BCert.RiseTransfer
