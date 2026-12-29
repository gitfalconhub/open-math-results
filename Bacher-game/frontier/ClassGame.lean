import ClassMaster
import UnitRows

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! One label represents the actual heap 4(Ax+C), A,C positive.
Arbitrarily many labels can be used, provided there are finitely many. -/
open Row12 Row12.Progression Row12.UnitRows
open PairWindow (pair)

structure Label where
  slope : ℕ
  offset : ℕ
  rising : 0<slope
  base : 0<offset

def Label.row (l : Label) (x : ℕ) := l.offset+l.slope*x

theorem Label.increases (l : Label) : StrictMono l.row :=
  fun _ _ lt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt l.rising) _

theorem Label.large (l : Label) (x : ℕ) : x<l.row x := by
  have b := l.base
  have u := Nat.le_mul_of_pos_left x l.rising
  unfold row
  omega

variable {ι : Type} {labels : ι → Label} {L : Set Pos}

def game (labels : ι → Label) : Relation ι :=
  fun i x y => Good (members [4*((labels i).row y),4*((labels i).row x),2,1])

theorem family (h : clique (game labels)) : Family := by
  obtain ⟨i,f,m,g⟩ := h
  refine ⟨fun j => 4*((labels i).row (f j)),?_,?_,g⟩
  · intro a b v
    exact Nat.mul_lt_mul_of_pos_left ((labels i).increases (m v)) (by decide)
  intro a
  have u := (labels i).large (f a)
  change 2<4*((labels i).row (f a))
  omega

/-- An ordinary pair and the periodic four-heap test, at the same residue. -/
def hit (L : Set Pos) (k z : ℕ) :=
  0<z ∧ pair k z ∈ L ∧ Probe L 1 k z

theorem Label.shift (l : Label) {a M h t y j : ℕ} (w : ((cellAt M a).child h j).has y)
    (div : t ∣ l.slope*M*h) : l.row y ≡ l.row (a+M*j) [MOD t] := by
  obtain ⟨i,rfl⟩ := w
  obtain ⟨u,v⟩ := div
  rw [show l.row (((cellAt M a).child h j).base + ((cellAt M a).child h j).step*i) =
      l.row (a+M*j)+t*(u*i) by
        simp only [Label.row,cellAt,Cell.child]
        rw [←Nat.mul_assoc t u i,←v]
        ring]
  exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

#print axioms family
#print axioms Label.shift
end
end BCert.Cylinder
