import OddThree
import Rigidity
import Strategy

/- A low obstruction to strict alternation in the row (a,a+1).
   The auxiliary (2,3) assertion below is one direction at all positive inputs,
   including the tied initial position. -/
namespace BCert.OddRow
open Multiset
open EvenRay (triple options)
variable {L : Set Pos} {a n : ℕ}

theorem unit_odd (law : IsPSet L) (oa : a%2=1) (pn : 0<n) :
    triple L a 1 n ↔ n%2=1 := by
  unfold triple
  rw [cons_swap n 1,cons_swap n a,BacherTriple.triple_outcome law (by omega : 0<a) pn]
  simp [oa]

theorem unit_two (law : IsPSet L) (pn : 0<n) :
    triple L 2 1 n ↔ n%4=0 := Two.base law pn

open Strategy in
private theorem small : Strategy.Loses [3,3,2] := by
  have u : Loses [1] := leaf _ rfl
  have v : Loses [2,1] := node1 _ 0 u rfl
  have w : Loses [1,1,1] := node3 _ 0 u u u rfl
  have z : Loses [3,1,1] := node3 _ 0 w w v rfl
  exact node3 _ 42 v z z rfl

theorem hit23 (law : IsPSet L) (m : n%4=3) : triple L 2 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=3
    · subst n; exact small L law
    have old := ih (n-4) (by omega) (by omega)
    rw [options law (by decide : 0<2) (by decide : 2<3) (by omega : 3<n),
      unit_two law (by omega)]
    refine ⟨by omega,?_,?_⟩
    · rw [show n-2=n-4+2 by omega]
      exact excludeA law (by decide) (by omega) old
    intro bad
    exact ((options law (by decide : 0<2) (by decide : 2<3)
      (by omega : 3<n-3)).mp bad).1 ((unit_two law (by omega)).mpr (by omega))

theorem neighbor_two (law : IsPSet L) (big : 5≤a) (m : a%4=1) :
    triple L a (a+1) 2 := by
  unfold triple
  rw [cons_swap 2 (a+1),cons_swap 2 a]
  change triple L 2 a (a+1)
  rw [options law (by decide : 0<2) (by omega : 2<a) (by omega)]
  refine ⟨?_,?_,?_⟩
  · have z : triple L 2 (a-2) 3 := by
      unfold triple
      rw [cons_swap 3 (a-2)]
      exact hit23 law (by omega)
    rw [show a+1=3+(a-2) by omega]
    exact excludeD law (by omega) (by decide) z
  · have z : triple L 2 (a-1) 1 := by
      unfold triple
      rw [cons_swap 1 (a-1)]
      exact (unit_two law (by omega)).mpr (by omega)
    unfold triple
    rw [show a+1-2=a-1 by omega,cons_swap (a-1) a]
    have bad := excludeD law (by omega : 0<a-1) (by decide) z
    rw [show 1+(a-1)=a by omega] at bad
    exact bad
  · unfold triple
    rw [show a+1-a=1 by omega,cons_swap 1 a]
    exact fun h => absurd ((unit_two law (by omega : 0<a)).mp h) (by omega)

#print axioms hit23
#print axioms neighbor_two
end BCert.OddRow
