import ClassNumber

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A large normalized prime power gives the numerical rate on
all intervals of any prescribed minimum relative length. -/
open Window Row12 Row12.Progression Row12.Warm Box

def rate (L : Set Pos) (b m H T : ℕ) :=
  ∀ r n, 1≤r → r+n < m → m≤T*n →
    H*n ≤ (3*H+1)*changes (Ends.atHeap L (b*m)) (b*r) (b*n)

variable {L : Set Pos} {H T : ℕ}

theorem numeric (law : IsPSet L) (goal : 0<H) (size : 0<T) :
    ∃ C, ∀ p j b, Nat.Prime p → C<p → 0<j →
      let m := p^(j*3+1)
      accuracy H T * number (error L b m) m < m → rate L b m H T := by
  obtain ⟨C,large⟩ := thirdLower (2*H) 3 (by decide)
  refine ⟨C+T+2,?_⟩
  intro p j b hp high pos m few r n pr fit length
  have odd := hp.odd_of_ne_two (by omega)
  have om : m%2=1 := Nat.odd_iff.mp odd.pow
  let g := fixedWord L b m
  have force : ∀ y, r≤y → y≤r+n → EvenInverse m y → (g y ↔ y%2=0) := by
    rintro y a c ⟨u,w,ev,v,t,q⟩
    have h := Ends.certified law om (by omega : 0<y) (by omega) u ev v t q
    have z : mark L m y := ⟨h.1,h.2.2.2⟩
    simp [g,fixedWord,z]
  have wide : p^(j+2) ≤ n :=
    long_enough size (by omega) pos length
  have h : 2*H*n ≤ (3*(2*H)+1)*changes g r n := by
    rw [sameCount]
    exact large hp (Nat.odd_iff.mp odd) (by omega) pos wide r g force
  have c : ∀ y, ¬error L b m y → (g y ↔ Ends.atHeap L (b*m) (b*y)) := by
    intro y e
    unfold g fixedWord
    split
    · rename_i w
      exact Iff.symm (byContradiction fun z => e ⟨w,z⟩)
    exact Iff.rfl
  have less := repair (f:=Ends.atHeap L (b*m)) (b:=b) c fit
  apply lose_two goal _ few length
  rw [show 6*H+1=3*(2*H)+1 by omega]
  exact h.trans (Nat.mul_le_mul_left _ less)

#print axioms numeric
end
end BCert.Cylinder
