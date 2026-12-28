import MaskClaims
import OddPressure

namespace BCert.Box
open Finset
open scoped Classical

/-- If a block of y is missing from z, one of its h odd sites is bad.
The site and its offset determine the start of the block. -/
theorem blockCharge {y z bad : ℕ → Prop} {a n h : ℕ}
    (step : ∀ r, a≤r → r<a+2*n → r%2=1 → y r → z r ∨ bad r) :
    (rowBlocks y a n h).card ≤ (rowBlocks z a n h).card + h*(selected bad a n 1).card := by
  let starts := (range h ×ˢ selected bad a n 1).image (fun p => p.2 - 2*p.1)
  have cover : rowBlocks y a n h ⊆ rowBlocks z a n h ∪ starts := by
    intro r hr
    obtain ⟨win, par, ends, sites⟩ := mem_filter.mp hr
    have lo := (mem_Ico.mp win).1
    apply mem_union.mpr
    by_cases hit : r ∈ starts
    · exact Or.inr hit
    left
    refine mem_filter.mpr ⟨win, par, ends, ?_⟩
    intro u hu
    have lower : a ≤ r+2*u := by omega
    have upper : r+2*u < a+2*n := by omega
    have odd : (r+2*u)%2=1 := by omega
    rcases step _ lower upper odd (sites u hu) with ok|fault
    · exact ok
    have chosen : r+2*u ∈ selected bad a n 1 :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨lower, upper⟩, odd, fault⟩
    exact False.elim (hit (mem_image.mpr ⟨(u, r+2*u),
      mem_product.mpr ⟨mem_range.mpr hu, chosen⟩, Nat.add_sub_cancel r (2*u)⟩))
  have size : starts.card ≤ h*(selected bad a n 1).card := by
    refine le_trans card_image_le ?_
    rw [card_product, card_range]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left size _))

#print axioms blockCharge
end BCert.Box
