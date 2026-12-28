import ParityPatterns
import PairMask

/-!
A string of h prescribed ones on consecutive odd positions
requires h missing marks. Only half of the 2h coordinates are
prescribed. Interleaved positions can have arbitrary marks.
-/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section

def rowBlocks (y : ℕ → Prop) (a n h : ℕ) :=
  (Ico a (a+2*n)).filter fun r =>
    r%2=1 ∧ r+2*h ≤ a+2*n ∧ ∀ u, u<h → y (r+2*u)

variable {k a n h : ℕ} {y : ℕ → Prop}

theorem masks (avoid : ∀ x, a ≤ x → x<a+2*n → x%2=1 → y x → ¬EvenInverse k x) :
    rowBlocks y a n h ⊆ (emptyEvens h).biUnion (onParity k a n 1) := by
  intro r hr
  obtain ⟨m,par,ends,pattern⟩ := mem_filter.mp hr
  have lo := (mem_Ico.mp m).1
  let v : Fin (2*h) → Bool := fun i => decide (EvenInverse k (r+i.val))
  have inMask : v ∈ emptyEvens h := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro i ie
    have site : y (r+i.val) := by
      have q := pattern (i.val/2) (by omega)
      rwa [show 2*(i.val/2)=i.val by omega] at q
    have none := avoid (r+i.val) (by omega) (by omega) (by omega) site
    simp [v,none]
  exact mem_biUnion.mpr ⟨v,inMask,mem_filter.mpr
    ⟨mem_filter.mpr ⟨m,ends,fun i => by simp [v]⟩,par⟩⟩

theorem maskCost {C x y n K : ℕ} (pos : 0<C) (hc : x ≤ C)
    (cost : (K*C+1)*(C*C)*y ≤ (C*C+K*C*x)*n) :
    (K*C+1)*y ≤ (K+1)*n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos pos)
  calc
    C*C*((K*C+1)*y) = (K*C+1)*(C*C)*y := by ring
    _ ≤ (C*C+K*C*x)*n := cost
    _ ≤ (C*C+K*C*C)*n := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
    _ = C*C*((K+1)*n) := by ring

#print axioms masks
#print axioms maskCost
end
end BCert.Box
