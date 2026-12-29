import Row12Rules

/-! Extend the recurrences to the region next to the equal heaps.
We use the notation and derivation of Row12Rules (see the sources there).
In D, the option at H (j-i) i need not vanish in this region. -/
namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

theorem flipP (L : Set Pos) (x y : ℕ) : P L x y ↔ P L y x := by
  unfold P
  rw [cons_swap y x]

theorem edgeE (law : IsPSet L) (hi : 2 ≤ i) (hj : i < j) :
    E L i j ↔ ¬E L (i-1) j ∧ ¬E L i (j-1) ∧ ¬E L (j-i) i ∧ ¬H L i (j-1) := by
  unfold E H
  rw [fullRule law (by omega) (by omega),
      show 2*i-2=2*(i-1) by omega,show 2*i-1=2*(i-1)+1 by omega,
      show 2*j-2*i=2*(j-i) by omega,flipP L (2*i) (2*(j-i)),show 2*j-2=2*(j-1) by omega,
      show 2*j-1=2*(j-1)+1 by omega]
  constructor
  · rintro ⟨A,_,_,B,C,D⟩
    exact ⟨A,C,B,D⟩
  · rintro ⟨A,B,C,D⟩
    exact ⟨A,mixedBan law (by omega) (by omega),same law (by omega) (by omega) (by omega),C,B,D⟩

theorem edgeD (law : IsPSet L) (hi : 2 ≤ i) (hj : i < j) :
    D L i j ↔ ¬D L (i-1) j ∧ ¬D L i (j-1) ∧ ¬H L i j ∧ ¬H L (j-i) i := by
  unfold D H
  rw [fullRule law (by omega) (by omega),
      show 2*i+1-2=2*(i-1)+1 by omega,show 2*i+1-1=2*i by omega,
      show 2*j+1-(2*i+1)=2*(j-i) by omega,flipP L (2*i+1) (2*(j-i)),show 2*j+1-2=2*(j-1)+1 by omega,
      show 2*j+1-1=2*j by omega]
  constructor
  · rintro ⟨A,B,_,X,C,_⟩
    exact ⟨A,C,B,X⟩
  · rintro ⟨A,B,C,X⟩
    exact ⟨A,C,same law (by omega) (by omega) (by omega),
      X,B,mixedBan law (by omega) (by omega)⟩

theorem edgeH (law : IsPSet L) (hi : 2 ≤ i) (hj : i ≤ j) :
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

theorem beforeH (law : IsPSet L) (hi : 0 < i) (hj : j < i) : ¬H L i j :=
  evenBan law hi (by rw [Nat.div_eq_of_lt hj])

theorem bandH (law : IsPSet L) (hi : 2 ≤ i) (hj : i ≤ j) (hu : j < 2*i) :
    H L i j ↔ ¬D L (i-1) j ∧ ¬H L (i-1) j ∧ ¬H L i (j-1) ∧ ¬E L i j := by
  have e : j/i = 1 := (Nat.div_eq_of_lt_le (by omega : 1*i ≤ j)
    (by omega : j < (1+1)*i))
  rw [edgeH law hi hj,e,and_iff_right (by decide)]

#print axioms flipP
#print axioms edgeE
#print axioms edgeD
#print axioms edgeH
#print axioms beforeH
#print axioms bandH

end BCert.Row12.Triangle
