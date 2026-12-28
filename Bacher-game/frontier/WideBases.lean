import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

namespace BCert.Box

open Polynomial
open scoped Classical

/-- Neither base vanishes modulo p, and the adjacent powers have no small relation. -/
def SafeRange (p d r H : ℕ) : Prop :=
  ¬ (p ∣ r) ∧ ¬ (p ∣ (r+1)) ∧
  ∀ a b : ℤ, -(H : ℤ) ≤ a → a ≤ (H : ℤ) → -(H : ℤ) ≤ b → b ≤ (H : ℤ) →
    (a ≠ 0 ∨ b ≠ 0) →
    (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0

/-- We use a coefficient radius of H+1, so both single-term tests work even at H=0. -/
def wideLimit (d H : ℕ) : ℕ := (2*H+3)*(2*H+3)*(d+1)

private def wideCoeffs (H : ℕ) : Finset ℤ :=
  (Finset.range (2*H+3)).image (fun x : ℕ => (x : ℤ) - (H+1 : ℕ))

private theorem wideMem {H : ℕ} {a : ℤ} (lo : -((H+1 : ℕ) : ℤ) ≤ a) (hi : a ≤ (H+1 : ℕ)) :
    a ∈ wideCoeffs H := by
  refine Finset.mem_image.mpr ⟨(a + (H+1 : ℕ)).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega

private theorem wideNonzero {p H : ℕ} (gt : H+1 < p) {a : ℤ}
    (lo : -((H+1 : ℕ) : ℤ) ≤ a) (hi : a ≤ (H+1 : ℕ)) (ne : a ≠ 0) : (a : ZMod p) ≠ 0 := by
  intro h
  exact ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h) (by omega))

private noncomputable def widePoly (p d : ℕ) (ab : ℤ × ℤ) : Polynomial (ZMod p) :=
  C (ab.1 : ZMod p) * (X + C 1)^(d+1) + C (ab.2 : ZMod p) * X^(d+1)

private theorem widePoly_ne {p d H : ℕ} (gt : H+1 < p) {a b : ℤ}
    (al : -((H+1 : ℕ) : ℤ) ≤ a) (ah : a ≤ (H+1 : ℕ))
    (bl : -((H+1 : ℕ) : ℤ) ≤ b) (bh : b ≤ (H+1 : ℕ)) (nz : a ≠ 0 ∨ b ≠ 0) : widePoly p d (a,b) ≠ 0 := by
  intro hz
  by_cases ha : a = 0
  · have h := congrArg (Polynomial.eval (1 : ZMod p)) hz
    apply wideNonzero gt bl bh (nz.resolve_left (not_not.mpr ha))
    simpa [widePoly, ha] using h
  · have h := congrArg (Polynomial.eval (0 : ZMod p)) hz
    apply wideNonzero gt al ah ha
    simpa [widePoly] using h

private theorem widePoly_degree (p d : ℕ) [Fact p.Prime] (ab : ℤ × ℤ) :
    (widePoly p d ab).natDegree ≤ d+1 := by
  unfold widePoly
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_pow, natDegree_X_add_C, mul_one, zero_add]
  · apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X_pow, zero_add]

/-- The (0,0) test contributes no roots under the polynomial library convention.
The two one-term tests already detect the divisibility exceptions. -/
private noncomputable def wideSet (p d H : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (wideCoeffs H ×ˢ wideCoeffs H).biUnion (fun ab => (widePoly p d ab).roots.toFinset)

private theorem wideSet_card (p d H : ℕ) [Fact p.Prime] :
    (wideSet p d H).card ≤ wideLimit d H := by
  unfold wideSet
  have hc : (wideCoeffs H).card ≤ 2*H+3 := by
    exact Finset.card_image_le.trans (Finset.card_range _).le
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_card_nsmul _ _ (d+1) ?_).trans
  · rw [Finset.card_product, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hc)
  · intro ab _
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (widePoly_degree p d ab))

private theorem wideOutside {p d r H : ℕ} [Fact p.Prime] (gt : H+1 < p)
    (hn : (r : ZMod p) ∉ wideSet p d H) : SafeRange p d r H := by
  have h : ∀ a b : ℤ, -((H+1 : ℕ) : ℤ) ≤ a → a ≤ (H+1 : ℕ) →
      -((H+1 : ℕ) : ℤ) ≤ b → b ≤ (H+1 : ℕ) → (a ≠ 0 ∨ b ≠ 0) →
      (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0 := by
    intro a b al ah bl bh nz he
    apply hn
    refine Finset.mem_biUnion.mpr ⟨(a,b),
      Finset.mem_product.mpr ⟨wideMem al ah, wideMem bl bh⟩, ?_⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (widePoly_ne gt al ah bl bh nz)).mpr
    change Polynomial.eval (r : ZMod p) (widePoly p d (a,b)) = 0
    simpa [widePoly] using he
  refine ⟨?_, ?_, ?_⟩
  · intro dv
    have q := (ZMod.natCast_eq_zero_iff r p).mpr dv
    exact (h 0 1 (by omega) (by omega) (by omega) (by omega) (by decide)) (by simp [q])
  · intro dv
    have q := (ZMod.natCast_eq_zero_iff (r+1) p).mpr dv
    rw [Nat.cast_succ] at q
    exact (h 1 0 (by omega) (by omega) (by omega) (by omega) (by decide)) (by simp [q])
  · intro a b al ah bl bh nz
    exact h a b (by omega) (by omega) (by omega) (by omega) nz

/-- In a full translated period the count of exceptional adjacent pairs grows at most
linearly in the power, uniformly in the translation and the prime. -/
theorem wideBases {p H : ℕ} (hp : p.Prime) (gt : H+1 < p) (d a : ℕ) :
    ((Finset.range p).filter fun x => ¬ SafeRange p d (a+x) H).card ≤ wideLimit d H := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply le_trans (b := (wideSet p d H).card)
  · apply Finset.card_le_card_of_injOn (fun x : ℕ => ((a+x : ℕ) : ZMod p))
    · intro x hx
      by_contra hn
      exact (Finset.mem_filter.mp hx).2 (wideOutside gt hn)
    · intro x hx y hy h
      have lx := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have ly := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      simp only [Nat.cast_add] at h
      have he := (ZMod.natCast_eq_natCast_iff' x y p).mp (add_left_cancel h)
      rwa [Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly] at he
  · exact wideSet_card p d H

#print axioms wideBases

end BCert.Box

