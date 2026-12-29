import HeapOctet

namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

open BCert.Window

theorem eight (law : IsPSet L) (hx : 8 ≤ x) (m : x%8=0) :
    changes (sameHeap L) x 8 = 4 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := differences law hx m
  simp only [changes,total,Nat.add_zero,a,b,c,d,e,f]
  omega

private theorem partial_eight (law : IsPSet L) (hx : 8 ≤ x) (m : x%8=0) (n : ℕ) (sm : n < 8) :
    n ≤ 2*changes (sameHeap L) x n+1 ∧ 2*changes (sameHeap L) x n ≤ n+2 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := differences law hx m
  have marks : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases marks with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [changes,total,Nat.add_zero,a,b,c,d,e,f] <;> omega

theorem exact_blocks (law : IsPSet L) (hx : 8 ≤ x) (m : x%8=0) (n : ℕ) :
    changes (sameHeap L) x (8*n) = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := eight law (by omega : 8 ≤ x+8*n) (by omega)
    unfold changes at ih g ⊢
    rw [splitCost (by omega : 8*n ≤ 8*(n+1)),show 8*(n+1)-8*n=8 by omega,ih,g]
    omega

private theorem prefix_estimate (law : IsPSet L) (n : ℕ) :
    n ≤ 2*changes (sameHeap L) 8 n+1 ∧ 2*changes (sameHeap L) 8 n ≤ n+2 := by
  have g := exact_blocks law (by decide : 8 ≤ 8) (by decide) (n/8)
  have q := partial_eight law (by omega : 8 ≤ 8+8*(n/8)) (by omega) (n-8*(n/8)) (by omega)
  unfold changes at g q ⊢
  rw [splitCost (by omega : 8*(n/8) ≤ n),g]
  omega

/-- For any consecutive n edges of the equal-heap sequence starting
at x ≥ 8, twice the number of changes differs from n by at most three. -/
theorem equal_variation (law : IsPSet L) (hx : 8 ≤ x) (n : ℕ) :
    n ≤ 2*changes (sameHeap L) x n+3 ∧ 2*changes (sameHeap L) x n ≤ n+3 := by
  have a := prefix_estimate law (x-8)
  have b := prefix_estimate law (x-8+n)
  unfold changes at a b ⊢
  rw [splitCost (by omega : x-8 ≤ x-8+n),show 8+(x-8)=x by omega,
    show x-8+n-(x-8)=n by omega] at b
  omega

#print axioms eight
#print axioms exact_blocks
#print axioms equal_variation

end BCert.Row12.Triangle
