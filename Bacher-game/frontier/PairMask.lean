import Mathlib.Data.Fintype.BigOperators

namespace BCert.Box

open Finset
open scoped Classical

noncomputable def emptyEvens (h : ℕ) : Finset (Fin (2*h) → Bool) :=
  univ.filter fun v => ∀ i : Fin (2*h), i.val%2=0 → v i = false

/-- Once the even coordinates are fixed, the odd coordinates determine the mask. -/
theorem maskCount (h : ℕ) : (emptyEvens h).card ≤ 2^h := by
  let odd : Fin h → Fin (2*h) := fun j => ⟨2*j.val+1, by omega⟩
  apply le_trans (b := (univ : Finset (Fin h → Bool)).card)
  · apply card_le_card_of_injOn (fun v j => v (odd j))
    · exact fun _ _ => mem_univ _
    · intro v hv w hw eq
      funext i
      by_cases even : i.val%2=0
      · exact ((mem_filter.mp hv).2 i even).trans ((mem_filter.mp hw).2 i even).symm
      · let j : Fin h := ⟨i.val/2, by omega⟩
        have ij : odd j = i := Fin.ext (show 2*(i.val/2)+1 = i.val by omega)
        have agree : v (odd j) = w (odd j) := congrFun eq j
        rwa [ij] at agree
  · rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

#print axioms maskCount

end BCert.Box

