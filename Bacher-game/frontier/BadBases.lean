import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

namespace BCert.Box

open Polynomial
open scoped Classical

/-- Neither base vanishes modulo p, and the adjacent powers have no small relation. -/
def SafePair (p d r : ℕ) : Prop :=
  ¬ (p ∣ r) ∧ ¬ (p ∣ (r+1)) ∧
  ∀ a b : ℤ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 → (a ≠ 0 ∨ b ≠ 0) →
    (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0

private def coefficients : Finset ℤ := {-2, -1, 0, 1, 2}

private theorem coefficientMem {a : ℤ} (lo : -2 ≤ a) (hi : a ≤ 2) : a ∈ coefficients := by
  simp only [coefficients, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem smallNonzero {p : ℕ} (gt : 5 < p) {a : ℤ} (lo : -2 ≤ a) (hi : a ≤ 2)
    (ne : a ≠ 0) : (a : ZMod p) ≠ 0 := by
  intro h
  exact ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h) (by omega))

private noncomputable def testPoly (p d : ℕ) (ab : ℤ × ℤ) : Polynomial (ZMod p) :=
  C (ab.1 : ZMod p) * (X + C 1)^(d+1) + C (ab.2 : ZMod p) * X^(d+1)

private theorem testPoly_ne {p d : ℕ} (gt : 5 < p) {a b : ℤ} (al : -2 ≤ a) (ah : a ≤ 2)
    (bl : -2 ≤ b) (bh : b ≤ 2) (nz : a ≠ 0 ∨ b ≠ 0) : testPoly p d (a,b) ≠ 0 := by
  intro hz
  by_cases ha : a = 0
  · have h := congrArg (Polynomial.eval (1 : ZMod p)) hz
    apply smallNonzero gt bl bh (nz.resolve_left (not_not.mpr ha))
    simpa [testPoly, ha] using h
  · have h := congrArg (Polynomial.eval (0 : ZMod p)) hz
    apply smallNonzero gt al ah ha
    simpa [testPoly] using h

private theorem testPoly_degree (p d : ℕ) [Fact p.Prime] (ab : ℤ × ℤ) :
    (testPoly p d ab).natDegree ≤ d+1 := by
  unfold testPoly
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_pow, natDegree_X_add_C, mul_one, zero_add]
  · apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X_pow, zero_add]

/-- The (0,0) test contributes no roots under the polynomial library convention.
The two one-term tests already detect the divisibility exceptions. -/
private noncomputable def badSet (p d : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (coefficients ×ˢ coefficients).biUnion (fun ab => (testPoly p d ab).roots.toFinset)

private theorem badSet_card (p d : ℕ) [Fact p.Prime] :
    (badSet p d).card ≤ 25*(d+1) := by
  unfold badSet
  have hc : coefficients.card = 5 := by decide
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_card_nsmul _ _ (d+1) ?_).trans
  · rw [Finset.card_product, hc, smul_eq_mul]
  · intro ab _
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (testPoly_degree p d ab))

private theorem outside {p d r : ℕ} [Fact p.Prime] (gt : 5 < p)
    (hn : (r : ZMod p) ∉ badSet p d) : SafePair p d r := by
  have h : ∀ a b : ℤ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 → (a ≠ 0 ∨ b ≠ 0) →
      (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0 := by
    intro a b al ah bl bh nz he
    apply hn
    refine Finset.mem_biUnion.mpr ⟨(a,b),
      Finset.mem_product.mpr ⟨coefficientMem al ah, coefficientMem bl bh⟩, ?_⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (testPoly_ne gt al ah bl bh nz)).mpr
    change Polynomial.eval (r : ZMod p) (testPoly p d (a,b)) = 0
    simpa [testPoly] using he
  refine ⟨?_, ?_, h⟩
  · intro dv
    have q := (ZMod.natCast_eq_zero_iff r p).mpr dv
    exact (h 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp [q])
  · intro dv
    have q := (ZMod.natCast_eq_zero_iff (r+1) p).mpr dv
    rw [Nat.cast_succ] at q
    exact (h 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp [q])

/-- In a full translated period the count of exceptional adjacent pairs grows at most
linearly in the power, uniformly in the translation and the prime. -/
theorem badBases {p : ℕ} (hp : p.Prime) (gt : 5 < p) (d a : ℕ) :
    ((Finset.range p).filter fun x => ¬ SafePair p d (a+x)).card ≤ 27*(d+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply le_trans (b := (badSet p d).card)
  · apply Finset.card_le_card_of_injOn (fun x : ℕ => ((a+x : ℕ) : ZMod p))
    · intro x hx
      by_contra hn
      exact (Finset.mem_filter.mp hx).2 (outside gt hn)
    · intro x hx y hy h
      have lx := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have ly := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      simp only [Nat.cast_add] at h
      have he := (ZMod.natCast_eq_natCast_iff' x y p).mp (add_left_cancel h)
      rwa [Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly] at he
  · exact (badSet_card p d).trans (Nat.mul_le_mul_right _ (by decide))

#print axioms badBases

end BCert.Box
