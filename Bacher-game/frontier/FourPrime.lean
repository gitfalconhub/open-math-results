import FourQuery
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace BCert.Four

/-- There are arbitrarily large prime choices for the third member.
    Each choice extends the same pair separately. -/
theorem prime_thirds (N : ℕ) :
    ∃ x > N, x.Prime ∧ x%2=1 ∧ Good (members [x,4,273]) := by
  obtain ⟨x,lt,p,res⟩ := Nat.forall_exists_prime_gt_and_modEq (N+13649)
    (by decide : 2184 ≠ 0) (by decide : Nat.Coprime 13649 2184)
  obtain ⟨k,eq⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 13649 ≤ x)).mp res.symm
  refine ⟨x,by omega,p,by omega,?_⟩
  rw [eq]
  have perm : members [13649+2184*k,4,273] = members [13649+2184*k,273,4] := by
    ext v
    simp [members,or_comm]
  rw [perm]
  exact progression k

/-- 273 is the least odd partner of 4 admitting unboundedly many
    individual odd additions under all the subset tests. -/
theorem least_partner :
    IsLeast {b : ℕ | b%2=1 ∧ ∀ N : ℕ, ∃ x > N, x%2=1 ∧ Good (members [x,4,b])} 273 := by
  constructor
  · refine ⟨by decide,fun N => ?_⟩
    obtain ⟨x,lt,_,odd,g⟩ := prime_thirds N
    exact ⟨x,lt,odd,g⟩
  · intro b h
    obtain ⟨odd,thirds⟩ := h
    obtain ⟨x,lt,ox,g⟩ := thirds 12273
    exact le_of_not_gt fun smallB => small smallB odd lt.le ox g

#print axioms prime_thirds
#print axioms least_partner
end BCert.Four
