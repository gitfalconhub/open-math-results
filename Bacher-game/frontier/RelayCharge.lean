import RelayConflict
import QuickProbe

namespace BCert.CrossLag
open Row12 Row12.Interrupt
variable {L : Set Pos} {k r : ℕ}

def last (L : Set Pos) (k r : ℕ) :=
  Travel.sample L k (Early.horizon k) r

def sameBit (L : Set Pos) (k r : ℕ) := last L k r ↔ init L k r

/-- A nonempty interruption of the alternation at a fixed residue. -/
def pause (L : Set Pos) (k r : ℕ) :=
  ∃ t : ℕ, 1 ≤ t ∧ t < 2*Early.horizon k ∧
    ¬E L (2*k) (col (2*k) r t) ∧ ¬E L (2*k) (col (2*k) r (t+1))

theorem stopped (law : IsPSet L) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (h : sameBit L k r) : pause L k r := by
  by_contra no
  have claim : ∀ n : ℕ, 1 ≤ n → n ≤ 2*Early.horizon k →
      (E L (2*k) (col (2*k) r n) ↔ (n%2=1 ↔ init L k r)) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro pos le
      by_cases z : n=0
      · subst n
        simp [col,init]
      have turn : E L (2*k) (col (2*k) r (n+1)) ↔
          ¬E L (2*k) (col (2*k) r n) := by
        refine ⟨fun yes => ((Row12.Interrupt.step law (by omega : 2 ≤ 2*k) hr (by omega : 1 ≤ n)).mp yes).2,?_⟩
        intro prev
        by_contra now
        exact no ⟨n,by omega,le,prev,now⟩
      rw [turn,ih (by omega) (by omega)]
      by_cases a : init L k r <;> simp [a] <;> omega
  have p := claim (2*Early.horizon k) (by unfold Early.horizon;omega) le_rfl
  change last L k r ↔ _ at p
  simp only [Nat.mul_mod_right, Nat.zero_ne_one, false_iff] at p
  unfold sameBit at h
  tauto

/-- The six specified terminal signs require a discrepancy from the
    unbroken alternating prediction at at least one of the six sites. -/
theorem charged (law : IsPSet L) (hr : 3 ≤ r) (h : far k r) (ev : k/r%2=0)
    (a : ¬last L (k-2) (r+1)) (b : ¬last L (k-1) r)
    (c : ¬last L k (r-1)) (d : last L k r)
    (e : ¬last L (k+distance r) (r-1)) (f : ¬last L (k+distance r+1) r) :
    sameBit L (k-2) (r+1) ∨ sameBit L (k-1) r ∨
    sameBit L k (r-1) ∨ sameBit L k r ∨
    sameBit L (k+distance r) (r-1) ∨ sameBit L (k+distance r+1) r := by
  unfold sameBit
  have z := crossed law hr h ev
  tauto

#print axioms stopped
#print axioms charged
end BCert.CrossLag
