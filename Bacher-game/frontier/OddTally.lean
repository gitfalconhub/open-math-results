import PatternCap
import MaskClaims

/-!
A possible indicator can never occur at a marked odd site.
Count h successes at every second position, without restrictions
on the intervening sites. An interval of 2n sites has n odd sites.
-/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section

theorem fewStrings (d h K : ℕ) (hd : 0<d) (hh : 0<h) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ 2*n → ∀ a : ℕ, ∀ y : ℕ → Prop,
      (∀ r, a≤r → r<a+2*n → r%2=1 → y r → ¬EvenInverse (p^(j*d+1)) r) →
      (K*2^h+1)*(rowBlocks y a n h).card ≤ (K+1)*n := by
  obtain ⟨B,count⟩ := patternCap (K*2^h) d (2*h) hd (by omega)
  refine ⟨B,?_⟩
  intro p j n hp odd gt hj wide a y avoid
  have up := count hp odd gt hj wide a 1 (by decide) (emptyEvens h)
  have lower := card_le_card (masks (h:=h) avoid)
  have eq : (2:ℕ)^(2*h)=2^h*2^h := by rw [two_mul,pow_add]
  rw [eq] at up
  apply maskCost (by positivity : 0<(2:ℕ)^h) (maskCount h)
  exact Nat.le_trans (Nat.mul_le_mul_left _ lower) up

#print axioms fewStrings
end
end BCert.Box
