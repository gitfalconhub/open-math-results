import AllSeeds
namespace BCert.Row12
open Multiset

/-- Two 1s plus x and y. -/
def F (L : Set Pos) (x y : ℕ) : Prop := y ::ₘ x ::ₘ 1 ::ₘ 1 ::ₘ 0 ∈ L

/-- The original four-pile position with 1, 2, x and y. -/
def P (L : Set Pos) (x y : ℕ) : Prop := y ::ₘ x ::ₘ 2 ::ₘ 1 ::ₘ 0 ∈ L

def E (L : Set Pos) (i j : ℕ) := P L (2*i) (2*j)
def D (L : Set Pos) (i j : ℕ) := P L (2*i+1) (2*j+1)
def H (L : Set Pos) (i j : ℕ) := P L (2*i) (2*j+1)

def T (i : ℕ) := (if i%2=1 then (i+1)^2 else i^2)+i+1

def Phase (L : Set Pos) (i j : ℕ) : Prop :=
  if i%2=1 then
    (E L i j ↔ j%2=1) ∧ (D L i j ↔ j%2=1) ∧ ¬H L i j
  else if j%2=1 then
    ¬E L i j ∧ ¬D L i j ∧ ¬H L i j
  else
    (E L i j ↔ ¬E L i (j-i)) ∧
    (H L i j ↔ (j/i)%2=1 ∧ ¬E L i j) ∧
    (D L i j ↔ ¬H L i j)

end BCert.Row12
