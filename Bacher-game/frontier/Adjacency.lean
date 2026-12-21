import FourQuery
import Reflect

namespace BCert.Four
open PairWindow (pair)

/-- LDJAI noted that consecutive pairs in an arithmetic progression alternate
    in outcome (Left to Solve, 934175). Here we determine the phase. -/
theorem consecutive {L : Set Pos} (law : IsPSet L) (k : ℕ) :
    pair (13649+2184*k) (13649+2184*(k+1)) ∈ L ↔ k%2=1 := by
  induction k with
  | zero =>
    have drop {x y : ℕ} (px : 0<x) (py : 0<y) (a : ℕ) :=
      PairWindow.shift_pair law py px a
    have a : pair 13649 2184 ∈ L ↔ pair 545 2184 ∈ L := drop (by decide : 0<545) (by decide) 3
    have b : pair 2184 545 ∈ L ↔ pair 4 545 ∈ L := drop (by decide : 0<4) (by decide) 2
    have c : pair 545 4 ∈ L ↔ pair 1 4 ∈ L := drop (by decide : 0<1) (by decide) 68
    have d : pair 4 1 ∈ L ↔ pair 2 1 ∈ L := drop (by decide : 0<2) (by decide) 1
    have e : pair 2 1 ∈ L := (PairWindow.subtract law 1 1 (by decide) (by decide)).mpr
      (PairWindow.diag law _ (by decide))
    change pair 13649 (2184+13649) ∈ L ↔ 0%2=1
    rw [PairWindow.swap,PairWindow.subtract law 2184 13649 (by decide) (by decide),
      PairWindow.swap,a,PairWindow.swap,b,PairWindow.swap,c,PairWindow.swap,d]
    exact iff_of_false (fun q => q e) (by decide)
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at ih
    rw [Nat.mul_succ 2184 (k+1),←Nat.add_assoc,Nat.mul_succ 2184 k,←Nat.add_assoc,
      PairWindow.gap law (13649+2184*k) 2184 (by omega) (by decide),ih]
    omega

#print axioms consecutive
end BCert.Four
