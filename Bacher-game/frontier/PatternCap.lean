import ParityPatterns
import Mathlib.Data.Fintype.BigOperators

/-!
A bound for any family of inverse parity patterns. One threshold covers
all families because the choice of threshold only uses the individual
patterns. The complementary patterns occupy disjoint sets of starts.
-/
namespace BCert.Box
open Finset
open scoped Classical

variable {L : ℕ}

theorem parityDisjoint (k a n c : ℕ) {v w : Fin L → Bool} (ne : v ≠ w) :
    Disjoint (onParity k a n c v) (onParity k a n c w) := by
  rw [disjoint_left]
  intro r hr hs
  apply ne
  funext i
  have x := (mem_filter.mp (mem_filter.mp hr).1).2.2 i
  have y := (mem_filter.mp (mem_filter.mp hs).1).2.2 i
  have bits := x.symm.trans y
  revert bits
  cases v i <;> cases w i <;> decide

private theorem patternSum (k a n c : ℕ) (S : Finset (Fin L → Bool)) :
    (S.biUnion (onParity k a n c)).card = ∑ v ∈ S, (onParity k a n c v).card := by
  apply card_biUnion
  intro v _ w _ ne
  exact parityDisjoint k a n c ne

private theorem patternBudget (k a n c : ℕ) :
    (∑ v : Fin L → Bool, (onParity k a n c v).card) ≤ n := by
  rw [← patternSum]
  refine le_trans (card_le_card ?_) (halfBound a n c)
  intro r hr
  obtain ⟨v, _, hit⟩ := mem_biUnion.mp hr
  obtain ⟨site, par⟩ := mem_filter.mp hit
  exact mem_filter.mpr ⟨(mem_filter.mp site).1, par⟩

private theorem complementBound (A k a n c : ℕ) (S : Finset (Fin L → Bool))
    (lower : ∀ v : Fin L → Bool, A*n ≤ (A+1)*2^L*(onParity k a n c v).card) :
    (A+1)*2^L*(S.biUnion (onParity k a n c)).card ≤ (2^L + A*S.card)*n := by
  let C := univ \ S
  let f := fun v : Fin L → Bool => (onParity k a n c v).card
  have count : C.card + S.card = 2^L := by
    unfold C
    rw [card_sdiff_add_card_eq_card (subset_univ S), card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  have used : (∑ v ∈ C, f v) + (∑ v ∈ S, f v) ≤ n := by
    unfold C
    rw [sum_sdiff (subset_univ S)]
    exact patternBudget k a n c
  have excluded : C.card * (A*n) ≤ (A+1)*2^L*(∑ v ∈ C, f v) := by
    calc
      _ = ∑ _v ∈ C, A*n := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ C, (A+1)*2^L*f v := sum_le_sum (fun v _ => lower v)
      _ = _ := (mul_sum _ _ _).symm
  have capacity := Nat.mul_le_mul_left ((A+1)*2^L) used
  have split := congrArg (fun m => m*(A*n)) count
  rw [patternSum]
  change (A+1)*2^L*(∑ v ∈ S, f v) ≤ (2^L + A*S.card)*n
  ring_nf at capacity excluded split ⊢
  omega

theorem patternCap (A d L : ℕ) (hd : 0<d) (hl : 2≤L) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p → 0<j → p^(j+2) ≤ 2*n →
      ∀ a c : ℕ, c<2 → ∀ S : Finset (Fin L → Bool),
      (A+1)*2^L*(S.biUnion (onParity (p^(j*d+1)) a n c)).card ≤ (2^L + A*S.card)*n := by
  let b := fun v : Fin L → Bool => Classical.choose (parityPatterns A d hd v hl)
  refine ⟨univ.sup b, ?_⟩
  intro p j n hp odd gt hj wide a c hc S
  apply complementBound
  intro v
  have small : b v ≤ univ.sup b := le_sup (mem_univ v)
  exact Classical.choose_spec (parityPatterns A d hd v hl) hp odd
    (lt_of_le_of_lt small gt) hj wide a c hc

#print axioms parityDisjoint
#print axioms patternCap
end BCert.Box
