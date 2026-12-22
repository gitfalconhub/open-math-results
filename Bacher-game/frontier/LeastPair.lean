import LeastChoices
import LeastPairPeriod

/- The example (7,12) and its eventual obstruction were given by
   yuka30240 on Left to Solve, note 2764487. Here the minimum, uniqueness,
   early columns and all-scale assertions are checked in the game itself. -/
namespace BCert.LeastPair
open PairWindow (pair)
variable {a b k m : ℕ}

theorem no_multiple (hi : 1 < m) : ¬Good (members [m*12,12,7]) := by
  obtain ⟨L,law⟩ := exists_game
  intro good
  obtain ⟨_,p,_,t⟩ := (Tests.three law (by decide : 7<12) (by omega : 12 < m*12)).mp good
  rw [PairWindow.swap,PairWindow.scaled_pair law (by decide : 0<12)
    (by omega : 0 < m)] at p
  obtain ⟨j,e⟩ := Nat.dvd_of_mod_eq_zero p
  rw [show m*12=24*j by omega] at t
  exact no24 law (by omega) t

theorem avoid {S : Set ℕ} (good : Good S) (hk : 0 < k)
    (h7 : k*7 ∈ S) (h12 : k*12 ∈ S) (hi : 1 < m) : k*(m*12) ∉ S := by
  intro w
  have s := Tests.subset_three good h7 h12 w
  exact no_multiple hi ((Tests.scale_three hk (by decide : 7<12)
    (by omega : 12 < m*12)).mp s)

theorem nonmultiples (hk : 0 < k) :
    Good (members [k*26,k*12,k*7]) ∧ Good (members [k*40,k*12,k*7]) := by
  exact ⟨(Tests.scale_three hk (by decide) (by decide)).mpr good26,
    (Tests.scale_three hk (by decide) (by decide)).mpr good40⟩

/-- Every other good pair in this range admits a multiplier from 2 to 8. -/
theorem bounded (hk : 0 < k) (pa : 0<a) (lt : a<b) (bd : b≤12)
    (ok : Good (members [k*b,k*a])) (out : a≠7 ∨ b≠12) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ 8 ∧ Good (members [k*(m*b),k*b,k*a]) := by
  obtain ⟨L,law⟩ := exists_game
  have y := (Tests.two law lt).mp ((Tests.scale_two hk lt).mp ok)
  obtain ⟨m,lo,hi,yes⟩ := escape law pa lt bd y out
  have gt : b < m*b := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < m by omega) (show 0<b by omega)
  exact ⟨m,lo,hi,(Tests.scale_three hk lt gt).mpr yes⟩

theorem unique (hk : 0 < k) (pa : 0<a) (lt : a<b) (bd : b≤12) :
    (Good (members [k*b,k*a]) ∧
      ∀ m : ℕ, 1 < m → ¬Good (members [k*(m*b),k*b,k*a])) ↔ a=7 ∧ b=12 := by
  constructor
  · rintro ⟨ok,blocked⟩
    by_contra bad
    obtain ⟨m,lo,_,yes⟩ := bounded hk pa lt bd ok (by omega)
    exact blocked m lo yes
  rintro ⟨rfl,rfl⟩
  obtain ⟨L,law⟩ := exists_game
  have pair_ok := ((Tests.three law (by decide : 7<12) (by decide : 12<26)).mp good26).1
  refine ⟨(Tests.scale_two hk (by decide)).mpr
    ((Tests.two law (by decide : 7<12)).mpr pair_ok),?_⟩
  intro m hi yes
  exact no_multiple hi ((Tests.scale_three hk (by decide : 7<12)
    (by omega : 12 < m*12)).mp yes)

#print axioms no_multiple
#print axioms avoid
#print axioms nonmultiples
#print axioms bounded
#print axioms unique
end BCert.LeastPair
