import PairMeans
import Mathlib.Data.Fintype.BigOperators

/-! Mixed tests of a full block of consecutive shifts. -/
namespace BCert.Box
open Finset
noncomputable section

def leadingForm (p d r : ℕ) {L : ℕ} (a : Fin L → ℤ) : ZMod p :=
  ∑ i : Fin L, (a i : ZMod p) *
    ∏ j ∈ (univ : Finset (Fin L)).erase i, ((↑(r+j.val) : ZMod p)^(d+1))

def SafeBlock (p d r L H : ℕ) : Prop :=
  (∀ i : Fin L, ¬ p ∣ (r+i.val)) ∧
  ∀ a : Fin L → ℤ, (∀ i, -(H : ℤ) ≤ a i ∧ a i ≤ (H : ℤ)) →
    (∃ i, a i ≠ 0) → leadingForm p d r a ≠ 0

def character {L : ℕ} (a : Fin L → ℤ) (z : Fin L → ℂ) : ℂ :=
  ∏ i, z i ^ (a i)

def angles (p j d r L : ℕ) [NeZero p] (t : ℕ) (i : Fin L) :=
  angleAt p j d (r+i.val) t

def BlockBounds {L : ℕ} (p d H K : ℕ) (z : ℕ → Fin L → ℂ) :=
  ∀ a : Fin L → ℤ, (∀ i, -(H : ℤ) ≤ a i ∧ a i ≤ (H : ℤ)) →
    (∃ i, a i ≠ 0) →
      ‖pool p d (fun t => character a (z t))‖ ≤ (1:ℝ)/K

end
end BCert.Box
