import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace BCert.Box
open Finset
open scoped Classical

/-- In each consecutive pair of sites at most one has a given parity. -/
theorem halfBound (a n c : ℕ) :
    ((Ico a (a+2*n)).filter fun r => r%2=c).card ≤ n := by
  calc
    _ ≤ (range n).card := by
      apply card_le_card_of_injOn (fun x => (x-a)/2)
      · intro x hx
        obtain ⟨lo, hi⟩ := mem_Ico.mp (mem_filter.mp hx).1
        exact mem_range.mpr (show (x-a)/2 < n by omega)
      · intro x hx y hy eq
        obtain ⟨wx, px⟩ := mem_filter.mp hx
        obtain ⟨wy, py⟩ := mem_filter.mp hy
        have lx := (mem_Ico.mp wx).1
        have ly := (mem_Ico.mp wy).1
        change (x-a)/2 = (y-a)/2 at eq
        omega
    _ = n := card_range n

/-- The opposite parity can contribute at most n of the retained sites. -/
theorem safeHalf {a n A c : ℕ} (hc : c<2) {s : Finset ℕ}
    (inR : ∀ r ∈ s, a ≤ r ∧ r<a+2*n)
    (full : (4*A+3)*(2*n) ≤ (4*A+4)*s.card) :
    (2*A+1)*n ≤ (2*A+2)*(s.filter fun r => r%2=c).card := by
  have other : (s.filter fun r => ¬r%2=c).card ≤ n := by
    refine le_trans (card_le_card ?_) (halfBound a n (1-c))
    intro r hr
    obtain ⟨mem, diff⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_Ico.mpr (inR r mem), by omega⟩
  have part := card_filter_add_card_filter_not (s:=s) (fun r => r%2=c)
  have size : s.card ≤ (s.filter fun r => r%2=c).card + n := by omega
  have mass := full.trans (Nat.mul_le_mul_left (4*A+4) size)
  ring_nf at mass ⊢
  omega

#print axioms halfBound
#print axioms safeHalf
end BCert.Box
