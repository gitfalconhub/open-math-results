import BlockForm
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

/-!
# Exceptional bases for consecutive shifts

This extends the translated-period argument of WideBases to the leading form in
BlockForm. The extra L residues pay for the vanishing shifts separately, including
the singleton case in which the product in the leading form is empty.
-/

namespace BCert.Box

open Polynomial Finset
open scoped Classical

/-- Bound per full translated period, independent of the prime. -/
def blockLimit (d L H : ℕ) : ℕ := L + (2*H+1)^L * (L*(d+1))

private noncomputable def vectors (L H : ℕ) : Finset (Fin L → ℤ) :=
  (univ : Finset (Fin L → Fin (2*H+1))).image
    (fun v i => ((v i).val : ℤ) - (H : ℤ))

private theorem vectors_mem {L H : ℕ} {a : Fin L → ℤ}
    (bd : ∀ i, -(H : ℤ) ≤ a i ∧ a i ≤ (H : ℤ)) : a ∈ vectors L H := by
  let v : Fin L → Fin (2*H+1) :=
    fun i => ⟨(a i + (H : ℤ)).toNat, by have := bd i; omega⟩
  refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
  funext i
  change (((a i + (H : ℤ)).toNat : ℕ) : ℤ) - (H : ℤ) = a i
  have := bd i
  omega

private theorem vectors_card (L H : ℕ) : (vectors L H).card ≤ (2*H+1)^L := by
  unfold vectors
  apply card_image_le.trans
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private noncomputable def shiftPoly (p d : ℕ) {L : ℕ} (a : Fin L → ℤ) :
    Polynomial (ZMod p) :=
  ∑ i : Fin L, C (a i : ZMod p) *
    ∏ u ∈ (univ : Finset (Fin L)).erase i, (X + C (u.val : ZMod p))^(d+1)

private theorem shiftPoly_eval {p L : ℕ} (d : ℕ) (a : Fin L → ℤ) (x : ZMod p) :
    eval x (shiftPoly p d a) =
      ∑ i : Fin L, (a i : ZMod p) *
        ∏ u ∈ (univ : Finset (Fin L)).erase i, (x + (u.val : ZMod p))^(d+1) := by
  simp only [shiftPoly, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X]

private theorem shiftPoly_degree (p d : ℕ) [Fact p.Prime] {L : ℕ} (a : Fin L → ℤ) :
    (shiftPoly p d a).natDegree ≤ L*(d+1) := by
  unfold shiftPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_card_nsmul _ _ (d+1) ?_).trans
  · rw [smul_eq_mul]
    apply Nat.mul_le_mul_right
    exact card_erase_le.trans (by rw [card_univ, Fintype.card_fin])
  · intro u _
    rw [natDegree_pow, natDegree_X_add_C, mul_one]

private theorem shift_ne {p L : ℕ} (small : L ≤ p) {i u : Fin L} (ne : u ≠ i) :
    -(i.val : ZMod p) + (u.val : ZMod p) ≠ 0 := by
  intro h
  have eq := (ZMod.natCast_eq_natCast_iff' i.val u.val p).mp (neg_add_eq_zero.mp h)
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le small), Nat.mod_eq_of_lt (u.isLt.trans_le small)] at eq
  exact ne (Fin.ext eq.symm)

/-- At the negative of an index with nonzero coefficient, only its own term survives. -/
private theorem shiftPoly_ne {p L H : ℕ} [Fact p.Prime] (small : L ≤ p) (gt : H < p)
    (d : ℕ) {a : Fin L → ℤ} (bd : ∀ i, -(H : ℤ) ≤ a i ∧ a i ≤ (H : ℤ))
    (nz : ∃ i, a i ≠ 0) : shiftPoly p d a ≠ 0 := by
  obtain ⟨i, hi⟩ := nz
  have ai : (a i : ZMod p) ≠ 0 := by
    intro h
    have := bd i
    exact hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp h) (by omega))
  intro h
  have hx := congrArg (eval (-(i.val : ZMod p))) h
  rw [shiftPoly_eval, eval_zero, sum_eq_single_of_mem i (mem_univ i)] at hx
  · apply (mul_ne_zero ai ?_) hx
    apply prod_ne_zero_iff.mpr
    intro u hu
    exact pow_ne_zero _ (shift_ne small (mem_erase.mp hu).1)
  · intro j _ ne
    have mem : i ∈ (univ : Finset (Fin L)).erase j :=
      mem_erase_of_ne_of_mem ne.symm (mem_univ _)
    apply mul_eq_zero_of_right
    exact prod_eq_zero mem (by simp)

private noncomputable def exceptional (p d L H : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (univ : Finset (Fin L)).image (fun i => -(i.val : ZMod p)) ∪
    (vectors L H).biUnion (fun a => (shiftPoly p d a).roots.toFinset)

private theorem exceptional_card (p d L H : ℕ) [Fact p.Prime] :
    (exceptional p d L H).card ≤ blockLimit d L H := by
  unfold exceptional blockLimit
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply card_image_le.trans
    rw [card_univ, Fintype.card_fin]
  · apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (L*(d+1)) ?_).trans
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (vectors_card L H)
    · intro a _
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (shiftPoly_degree p d a))

private theorem blockOutside {p d L H r : ℕ} [Fact p.Prime] (small : L ≤ p) (gt : H < p)
    (hn : (r : ZMod p) ∉ exceptional p d L H) : SafeBlock p d r L H := by
  constructor
  · intro i dv
    have eq := (ZMod.natCast_eq_zero_iff (r+i.val) p).mpr dv
    rw [Nat.cast_add] at eq
    exact hn (mem_union.mpr (.inl (mem_image.mpr
      ⟨i, mem_univ i, (eq_neg_of_add_eq_zero_left eq).symm⟩)))
  · intro a bd nz he
    apply hn
    apply mem_union.mpr
    right
    refine mem_biUnion.mpr ⟨a, vectors_mem bd, ?_⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (shiftPoly_ne small gt d bd nz)).mpr
    change eval (r : ZMod p) (shiftPoly p d a) = 0
    rw [shiftPoly_eval]
    simpa only [leadingForm, Nat.cast_add] using he

/-- Exceptional starting indices in any complete period of shifts modulo p. -/
theorem blockRoots {p L H : ℕ} (hp : p.Prime) (small : L ≤ p) (gt : H < p) (d a : ℕ) :
    ((Finset.range p).filter fun x => ¬ SafeBlock p d (a+x) L H).card ≤ blockLimit d L H := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply le_trans (b := (exceptional p d L H).card)
  · apply Finset.card_le_card_of_injOn (fun x : ℕ => ((a+x : ℕ) : ZMod p))
    · intro x hx
      by_contra hn
      exact (Finset.mem_filter.mp hx).2 (blockOutside small gt hn)
    · intro x hx y hy h
      have lx := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have ly := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      simp only [Nat.cast_add] at h
      have he := (ZMod.natCast_eq_natCast_iff' x y p).mp (add_left_cancel h)
      rwa [Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly] at he
  · exact exceptional_card p d L H

#print axioms blockRoots

end BCert.Box

