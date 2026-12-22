import Row12Moves
import Row12F

/-! The three coupled recurrences in the 1,2 four-heap strip.
Related classifications appear in Ho2ru's notes 2625693 and 2625764.
The decomposition follows the project's four-piles.md. -/
namespace BCert.Row12
open Multiset
variable {L : Set Pos} {i j : ℕ}

/-- A smaller odd heap beside a larger even heap gives an F option. -/
theorem mixedBan (law : IsPSet L) (hi : 0 < i) (hj : i<j) :
    ¬P L (2*i+1) (2*j) := by
  apply banF law
  rw [swapF,mixed law (by omega) (by omega) (by omega),Nat.div_eq_of_lt (by omega)]

theorem oddQuot (law : IsPSet L) (hi : 0 < i) :
    ¬F L (2*i) (2*j+1) ↔ (j/i)%2=1 := by
  rw [mixed law (by omega) (by omega) (by omega),← Nat.div_div_eq_div_mul,
    show (2*j+1)/2=j by omega]
  omega

theorem evenBan (law : IsPSet L) (hi : 0 < i) (ev : (j/i)%2=0) : ¬H L i j := by
  apply banF law
  by_contra nf
  have := (oddQuot law hi).mp nf
  omega

theorem stepE (law : IsPSet L) (hi : 2 ≤ i) (hj : 2*i<j) :
    E L i j ↔ ¬E L (i-1) j ∧ ¬E L i (j-1) ∧ ¬E L i (j-i) ∧ ¬H L i (j-1) := by
  unfold E H
  rw [fullRule law (by omega) (by omega),
      show 2*i-2=2*(i-1) by omega,show 2*i-1=2*(i-1)+1 by omega,
      show 2*j-2*i=2*(j-i) by omega,show 2*j-2=2*(j-1) by omega,
      show 2*j-1=2*(j-1)+1 by omega]
  constructor
  · rintro ⟨A,_,_,B,C,D⟩
    exact ⟨A,C,B,D⟩
  · rintro ⟨A,B,C,D⟩
    exact ⟨A,mixedBan law (by omega) (by omega),same law (by omega) (by omega) (by omega),C,B,D⟩

theorem stepD (law : IsPSet L) (hi : 2 ≤ i) (hj : 2*i<j) :
    D L i j ↔ ¬D L (i-1) j ∧ ¬D L i (j-1) ∧ ¬H L i j := by
  unfold D H
  rw [fullRule law (by omega) (by omega),
      show 2*i+1-2=2*(i-1)+1 by omega,show 2*i+1-1=2*i by omega,
      show 2*j+1-(2*i+1)=2*(j-i) by omega,show 2*j+1-2=2*(j-1)+1 by omega,
      show 2*j+1-1=2*j by omega]
  constructor
  · rintro ⟨A,B,_,_,C,_⟩
    exact ⟨A,C,B⟩
  · rintro ⟨A,B,C⟩
    exact ⟨A,C,same law (by omega) (by omega) (by omega),
      mixedBan law (by omega) (by omega),B,mixedBan law (by omega) (by omega)⟩

theorem stepH (law : IsPSet L) (hi : 2 ≤ i) (hj : 2*i<j) :
    H L i j ↔ (j/i)%2=1 ∧ ¬D L (i-1) j ∧ ¬H L (i-1) j ∧ ¬H L i (j-1) ∧ ¬E L i j := by
  unfold H D E
  rw [fullRule law (by omega) (by omega),oddQuot law (by omega),
      show 2*i-2=2*(i-1) by omega,show 2*i-1=2*(i-1)+1 by omega,
      show 2*j+1-2*i=2*(j-i)+1 by omega,show 2*j+1-2=2*(j-1)+1 by omega,
      show 2*j+1-1=2*j by omega]
  constructor
  · rintro ⟨A,B,C,_,D,G⟩
    exact ⟨C,B,A,D,G⟩
  · rintro ⟨C,B,A,D,G⟩
    have q := Nat.add_div_right (j-i) (show 0 < i by omega)
    rw [Nat.sub_add_cancel (by omega)] at q
    exact ⟨A,B,C,evenBan law (by omega) (by omega),D,G⟩

#print axioms mixedBan
#print axioms evenBan
#print axioms stepE
#print axioms stepD
#print axioms stepH
end BCert.Row12
